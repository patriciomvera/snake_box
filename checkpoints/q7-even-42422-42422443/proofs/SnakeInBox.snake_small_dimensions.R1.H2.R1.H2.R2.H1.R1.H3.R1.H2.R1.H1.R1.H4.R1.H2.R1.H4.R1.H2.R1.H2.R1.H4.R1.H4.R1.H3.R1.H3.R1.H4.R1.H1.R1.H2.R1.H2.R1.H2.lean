import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s29055 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408159) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 126454441230366) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 846759199962005526) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 8191093040436098662420) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1253521) (lf 3260753) (lf 1253521) (lf 1253521)) (node (lf 90673421238057828838834188) (lf 8412553066105004310580) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 1022439172210409508) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389500973) (lf 972867685371379738) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027071633) (lf 3277185) (lf 14027071633) (lf 14027071633)) (node (lf 103915996881045) (lf 9371972915721065496640) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564352197) (lf 1022431477373730878) (lf 14564352197) (lf 14564352197)) (node (lf 8121131109) (lf 882808885621522488) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832279693) (lf 1144026464464650316) (lf 14832279693) (lf 14832279693)) (node (lf 1564735) (lf 1130493675819008012) (lf 1564735) (lf 1564735)) (node (lf 122610379350227) (lf 8191210129628363997196) (lf 122610379350227) (lf 122610379350227)) (lf 1139548161054703804))) (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 102266124582956) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 124806381305882) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 990874387567820822) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624270987) (lf 3195229) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 8486529193584326639668) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784527) (lf 1044959919260631078) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735087) (lf 999920069864292378) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220755) (lf 963864887317676076) (lf 1220755) (lf 1220755)) (node (lf 135251876954262) (lf 9298140911126400680014) (lf 135251876954262) (lf 135251876954262)) (node (lf 1098999269854576788) (lf 1044959921408114758) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8523817079) (lf 7231979464182001549372) (lf 8523817079) (lf 8523817079))) (node (node (lf 52229017165847) (lf 15301927012) (lf 52229017165847) (lf 52229017165847)) (node (lf 12819325087) (lf 1022398488803180558) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 8117243010447808053262) (lf 16980353243) (lf 16980353243)) (lf 8523817025))) (node (node (node (lf 1105927) (lf 3522869) (lf 1105927) (lf 1105927)) (node (lf 2751782949) (lf 125355869110316) (lf 2751782949) (lf 2751782949)) (node (lf 14564270277) (lf 1022408385615937568) (lf 14564270277) (lf 14564270277)) (node (lf 136904835899561) (lf 8117360108436166410262) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43433863667727) (lf 3359083) (lf 43433863667727) (lf 43433863667727)) (node (lf 11215908654132547092496) (lf 117660227125306) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8781650092566125297862) (lf 138001326243896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1071986469257216176) (lf 1044923081459957792) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1253401) (lf 138547525812270) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 9372081014206750490710) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610110881943) (lf 7674485122781442850828) (lf 122610110881943) (lf 122610110881943)) (node (lf 2039929) (lf 8191327250706466537534) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572064459407374) (lf 1035953267681312868) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575905) (lf 1022425976594284558) (lf 4362575905) (lf 4362575905)) (node (lf 122610245099727) (lf 7231844330904412749838) (lf 122610245099727) (lf 122610245099727)) (lf 3227913))) (node (node (node (lf 204817) (lf 3227973) (lf 204817) (lf 204817)) (node (lf 1400875) (lf 13690830894) (lf 1400875) (lf 1400875)) (node (lf 13893197963) (lf 1130525562998865952) (lf 13893197963) (lf 13893197963)) (node (lf 1941707) (lf 8117423158830949711894) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 3219847) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 8043708263219759530048) (lf 12148170899) (lf 12148170899)) (node (lf 14027448465) (lf 891816086956720188) (lf 14027448465) (lf 14027448465)) (node (lf 2056437) (lf 936838887815708708) (lf 2056437) (lf 2056437))) (node (node (lf 14563942553) (lf 927847085414924352) (lf 14563942553) (lf 14563942553)) (node (lf 68723570810925) (lf 139654889193596) (lf 68723570810925) (lf 68723570810925)) (node (lf 16711885015) (lf 8560009903114404757516) (lf 16711885015) (lf 16711885015)) (lf 1040507)) (node (node (lf 1318945) (lf 8412526032412612132894) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 124804502323220) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 8191210130727875624974) (lf 827491) (lf 827491)) (lf 3178773)))) (node (node (node (node (lf 548871) (lf 3244321) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 8486529181489698734110) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1022424877619511318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229092) (lf 7674701299961603538964) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1646745) (lf 3178841) (lf 1646745) (lf 1646745)) (node (lf 95119232770189) (lf 112162266251316) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 124805710282790) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941709) (lf 114354578456602) (lf 1941709) (lf 1941709))) (node (node (lf 1812111379) (lf 86870478667806) (lf 1812111379) (lf 1812111379)) (node (lf 1098977826827436180) (lf 117661435084876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832836805) (lf 1022425980218163268) (lf 14832836805) (lf 14832836805)) (node (lf 7852564533) (lf 999902477677985848) (lf 7852564533) (lf 7852564533))) (node (node (lf 120957017686156) (lf 1135020364855738446) (lf 120957017686156) (lf 120957017686156)) (node (lf 35738356146207) (lf 137998104985612) (lf 35738356146207) (lf 35738356146207)) (node (lf 1126021967399051474) (lf 8191291194421656813580) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 2089087))) (node (node (node (lf 1335443) (lf 3457325) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 9371810775139363586092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047028807) (lf 124807320944666) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498665) (lf 7010483406417541988374) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9887797105876965343236) (lf 3514795) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637904994319) (lf 9372080995515052818484) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465358) (lf 1022421580829409328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958095) (lf 7674584212968361459744) (lf 1958095) (lf 1958095))) (node (node (lf 1482901) (lf 1144008872278605868) (lf 1482901) (lf 1482901)) (node (lf 66524279119913) (lf 138552290541646) (lf 66524279119913) (lf 66524279119913)) (node (lf 65427317923927) (lf 1130525566220091472) (lf 65427317923927) (lf 65427317923927)) (node (lf 8523800663) (lf 7969876248729490063420) (lf 8523800663) (lf 8523800663))) (node (node (lf 17044242358287) (lf 16644087928) (lf 17044242358287) (lf 17044242358287)) (node (lf 1144019871287689374) (lf 1130491476929937422) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1826911) (lf 846754799297970190) (lf 1826911) (lf 1826911)) (lf 3162371))) (node (node (node (lf 581639) (lf 3277113) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 9371972904725949218860) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 846764697520144416) (lf 15638143177) (lf 15638143177)) (node (lf 893027) (lf 972859988790149142) (lf 893027) (lf 893027))) (node (node (lf 81605370723245044590043142) (lf 3539307) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12953460909) (lf 126456320278586) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092566125265038) (lf 124807857881144) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974965) (lf 8191201133424225517600) (lf 974965) (lf 974965))) (node (node (lf 5972893719) (lf 12080685108) (lf 5972893719) (lf 5972893719)) (node (lf 1126003273486450858) (lf 139652607492186) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 122609976533143) (lf 7674512144379207122956) (lf 122609976533143) (lf 122609976533143)) (node (lf 8120901689) (lf 8560181070686570725444) (lf 8120901689) (lf 8120901689))) (node (node (lf 105014166282383) (lf 1135033558995271782) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362477601) (lf 990869989991612430) (lf 4362477601) (lf 4362477601)) (node (lf 122610245034143) (lf 8191075022739054264334) (lf 122610245034143) (lf 122610245034143)) (lf 3178765))) (node (node (node (lf 598041) (lf 3162439) (lf 598041) (lf 598041)) (node (lf 11611234467) (lf 15301640238) (lf 11611234467) (lf 11611234467)) (node (lf 51132458688581) (lf 124805576065060) (lf 51132458688581) (lf 51132458688581)) (node (lf 1958091) (lf 8117459187627968741398) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 3441021) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 117660629778496) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 972880880249536572) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 8191246171619522560036) (lf 2056439) (lf 2056439))) (node (node (lf 50031738740763) (lf 1026926277083037760) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091067) (lf 9372081021903331885156) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 8191093036038052151308) (lf 16711884953) (lf 16711884953)) (lf 2089211)) (node (node (lf 1297071879269629976) (lf 105563719991326) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 8338874188302428700867) (lf 1022424877485293588) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 5903633724897170210836) (lf 1876195) (lf 1876195)) (lf 3293461)))) (node (node (node (node (lf 286739) (lf 3178789) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 1144008871808188460) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023060679) (lf 1022438071759241238) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798918) (lf 8191345242015231868948) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1006739467) (lf 3293529) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 9298086853637220974644) (lf 103915728511117) (lf 103915728511117)) (node (lf 8117504253868195217548) (lf 1130507971215212582) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676909) (lf 972881979022753818) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 981871589245796382) (lf 14161207443) (lf 14161207443)) (node (lf 12819259543) (lf 138552156323916) (lf 12819259543) (lf 12819259543)) (node (lf 16443449493) (lf 1022439174357893188) (lf 16443449493) (lf 16443449493)) (node (lf 16712114357) (lf 999903577189630008) (lf 16712114357) (lf 16712114357))) (node (node (lf 990895282853150860) (lf 1035945571099918422) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 69823216705583) (lf 1022424876948422668) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810525) (lf 675618011176157198) (lf 1810525) (lf 1810525)) (lf 140203773386943))) (node (node (node (lf 106501) (lf 3522863) (lf 106501) (lf 106501)) (node (lf 10846892702916925472774) (lf 9371864818334892130348) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5973352521) (lf 124808529051674) (lf 5973352521) (lf 5973352521)) (node (lf 128108608659625) (lf 8117288050842128351254) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11610988683) (lf 3506533) (lf 11610988683) (lf 11610988683)) (node (lf 91277957943850287122169870) (lf 9298023806540972556346) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858300559) (lf 1022431476434206768) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040927441) (lf 8117360113933724549152) (lf 16040927441) (lf 16040927441))) (node (node (lf 10256777027746147745798) (lf 105562176487470) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11511308769138242289688) (lf 9372081009808703979598) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 52232641372183) (lf 999920070199853148) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 8117540273311982485564) (lf 16712130775) (lf 16712130775))) (node (node (lf 52228882915343) (lf 16912523388) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738356228129) (lf 1022413881966198798) (lf 35738356228129) (lf 35738356228129)) (node (lf 69825364451407) (lf 936826793187557390) (lf 69825364451407) (lf 69825364451407)) (lf 3293443))) (node (node (node (lf 1630343) (lf 3440955) (lf 1630343) (lf 1630343)) (node (lf 7046832169) (lf 12080021550) (lf 7046832169) (lf 7046832169)) (node (lf 5302214723) (lf 1130507970812559392) (lf 5302214723) (lf 5302214723)) (node (lf 909355) (lf 7305757412386998288406) (lf 909355) (lf 909355))) (node (node (lf 711647915559436422) (lf 3391859) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 864788446778294416) (lf 8486529196882861523002) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12396576851988690042896) (lf 124809334456376) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007735) (lf 7674728328156437577760) (lf 1007735) (lf 1007735))) (node (node (lf 3825475609) (lf 927843786880041018) (lf 3825475609) (lf 3825475609)) (node (lf 35738222026797) (lf 136354743648356) (lf 35738222026797) (lf 35738222026797)) (node (lf 9076770979996205891734) (lf 8117243009348296425484) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121531563521933528) (lf 8560226107782356140102) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 122606218043535) (lf 1144050653720461432) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557105825) (lf 1044959917650018318) (lf 106115557105825) (lf 106115557105825)) (node (lf 140202699579551) (lf 6936768483318561112078) (lf 140202699579551) (lf 140202699579551)) (lf 3293453))) (node (node (node (lf 1187975) (lf 3342663) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 1035953265466703918) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 1130507971080994852) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 87964688580634) (lf 2056395) (lf 2056395))) (node (node (lf 9731956877) (lf 3359103) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286629) (lf 9298140903429819285568) (lf 33538930286629) (lf 33538930286629)) (node (lf 1794259) (lf 1022438074309378108) (lf 1794259) (lf 1794259)) (node (lf 2056419) (lf 999895880608186416) (lf 2056419) (lf 2056419))) (node (node (lf 10404369013426501148682) (lf 1144019867394883648) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12953559213) (lf 138001326563388) (lf 12953559213) (lf 12953559213)) (node (lf 51133398278171) (lf 882782497342423052) (lf 51133398278171) (lf 51133398278171)) (lf 8389566573)) (node (node (lf 10805829777) (lf 9298086841542593069086) (lf 10805829777) (lf 10805829777)) (node (lf 11953940559313576148996) (lf 1022439171136667668) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876069) (lf 990873288056193044) (lf 1876069) (lf 1876069)) (lf 3227927)))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 98967589650476) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 124805307432986) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805324288199) (lf 855766396733440022) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9597722763) (lf 3440987) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 126455917625396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 1022435873809694758) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 990900775847247898) (lf 8523735143) (lf 8523735143))) (node (node (lf 1243006692703223812) (lf 810742499852582956) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16577257623) (lf 9150548944137946316878) (lf 16577257623) (lf 16577257623)) (node (lf 990910679371776148) (lf 1022435875957178438) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007269) (lf 990906273405468728) (lf 2007269) (lf 2007269))) (node (node (lf 34636831121435) (lf 14630838362) (lf 34636831121435) (lf 34636831121435)) (node (lf 106115691405471) (lf 1022438071088152588) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832853197) (lf 7010438366023221690382) (lf 14832853197) (lf 14832853197)) (lf 1148555359906676926))) (node (node (node (lf 1155205) (lf 3309873) (lf 1155205) (lf 1155205)) (node (lf 15503532199) (lf 9371873825534146887724) (lf 15503532199) (lf 15503532199)) (node (lf 14027399367) (lf 138003608223770) (lf 14027399367) (lf 14027399367)) (node (lf 16712016101) (lf 7969732112650693017622) (lf 16712016101) (lf 16712016101))) (node (node (lf 13758505101) (lf 3457383) (lf 13758505101) (lf 13758505101)) (node (lf 26941189365777) (lf 8043708259921224646714) (lf 26941189365777) (lf 26941189365777)) (node (lf 122609573945487) (lf 1130525564072607792) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906513073) (lf 936836688792453152) (lf 15906513073) (lf 15906513073))) (node (node (lf 10671546515) (lf 1089582) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550665770) (lf 125358687682646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610110882003) (lf 5903597691702104670220) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089207) (lf 8117450202418946539582) (lf 2089207) (lf 2089207))) (node (node (lf 52231030431767) (lf 17046741118) (lf 52231030431767) (lf 52231030431767)) (node (lf 35738222010401) (lf 1022420479036063758) (lf 35738222010401) (lf 35738222010401)) (node (lf 52232641437727) (lf 6051252710184853962766) (lf 52232641437727) (lf 52232641437727)) (lf 3547567))) (node (node (node (lf 139269) (lf 3350935) (lf 139269) (lf 139269)) (node (lf 15637749927) (lf 1144016568389681198) (lf 15637749927) (lf 15637749927)) (node (lf 14698520779) (lf 1130517866417356832) (lf 14698520779) (lf 14698520779)) (node (lf 109412288176133264657432618) (lf 8191201127926667378710) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 927828394254614662) (lf 3539315) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3959840787) (lf 112163071557696) (lf 3959840787) (lf 3959840787)) (node (lf 1513254010118275088) (lf 855787289937690684) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 811059) (lf 7969930276531855818784) (lf 811059) (lf 811059))) (node (node (lf 10805780631) (lf 1144016568860000314) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860077) (lf 138553901154406) (lf 68723570860077) (lf 68723570860077)) (node (lf 1549287205854838808) (lf 720652909951582220) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 136905708339416)) (node (node (lf 999887088878010510) (lf 864777994169073694) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 106115624206496) (lf 1130491477332590612) (lf 106115624206496) (lf 106115624206496)) (node (lf 1144036915530088606) (lf 7969840194643703595022) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3244303))) (node (node (node (lf 1187973) (lf 3490127) (lf 1187973) (lf 1187973)) (node (lf 33538393350157) (lf 1144052852273938478) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114947084) (lf 1022431475628900388) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501029) (lf 936836688792256538) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715085) (lf 3473791) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 136352327729216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1044959920737026108) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 8117450194722365145136) (lf 1859763) (lf 1859763))) (node (node (lf 12684894349) (lf 13691314252) (lf 12684894349) (lf 12684894349)) (node (lf 139100905971885) (lf 124803965206540) (lf 139100905971885) (lf 139100905971885)) (node (lf 104576584825608357357961242) (lf 999876089398886412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8389500989)) (node (node (lf 12953329809) (lf 9371909846634584522782) (lf 12953329809) (lf 12953329809)) (node (lf 13758963909) (lf 1130491477466808342) (lf 13758963909) (lf 13758963909)) (node (lf 107598678076773038304280612) (lf 7969714097152671875092) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162395))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 136350046027806) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 1022420479572934678) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474179749) (lf 8560027921910960783380) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1384593) (lf 3342673) (lf 1384593) (lf 1384593)) (node (lf 97318390292645) (lf 9371783757939645825076) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 1044959919126413348) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 990882084149297178) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027202705) (lf 3309953) (lf 14027202705) (lf 14027202705)) (node (lf 846776247694688404) (lf 9298194946625347829824) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564352149) (lf 1130517868430622782) (lf 14564352149) (lf 14564352149)) (node (lf 8121131061) (lf 936852081955274808) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832607381) (lf 1144026464598868044) (lf 14832607381) (lf 14832607381)) (node (lf 35738356244527) (lf 1022408384273760268) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610379350219) (lf 7674728317161321299980) (lf 122610379350219) (lf 122610379350219)) (lf 1139548161054572732))) (node (node (node (lf 1204363) (lf 3326247) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 9371783753541599313964) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 15234170906) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 999881586956779542) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 909820592747806859) (lf 3342685) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 26941189349391) (lf 9371972909123995729972) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104534087) (lf 124806381371440) (lf 52232104534087) (lf 52232104534087)) (node (lf 7449731119) (lf 1044956066809085978) (lf 7449731119) (lf 7449731119))) (node (node (lf 12147925139) (lf 11543814188) (lf 12147925139) (lf 12147925139)) (node (lf 135252682260630) (lf 9371927887421373104206) (lf 135252682260630) (lf 135252682260630)) (node (lf 1761367) (lf 1022435876628267088) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 7969849227131725791292) (lf 8121147495) (lf 8121147495))) (node (node (lf 34636831121423) (lf 15436128358) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114325179) (lf 1022399588314824718) (lf 17114325179) (lf 17114325179)) (node (lf 1810637) (lf 8191029986742780477454) (lf 1810637) (lf 1810637)) (lf 8389599297))) (node (node (node (lf 122887) (lf 3178809) (lf 122887) (lf 122887)) (node (lf 3288670247) (lf 136350985551916) (lf 3288670247) (lf 3288670247)) (node (lf 15638012101) (lf 1022413883174158368) (lf 15638012101) (lf 15638012101)) (node (lf 16712016073) (lf 846759197344727062) (lf 16712016073) (lf 16712016073))) (node (node (lf 81604190059559036492267526) (lf 3391851) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 106114751766697) (lf 119859250413626) (lf 106114751766697) (lf 106114751766697)) (node (lf 8191291231262545068174) (lf 124807320944696) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130857723101360) (lf 7231970441589584003104) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1677910037) (lf 139646903238702) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029098) (lf 125358956118106) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135804250415303) (lf 7969633027961332547596) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147497) (lf 8191345265104976052286) (lf 8121147497) (lf 8121147497))) (node (node (lf 88521357582479) (lf 1135032459349426276) (lf 88521357582479) (lf 88521357582479)) (node (lf 35737953509409) (lf 1022431474152505358) (lf 35737953509409) (lf 35737953509409)) (node (lf 140202699612375) (lf 7674566188674247294990) (lf 140202699612375) (lf 140202699612375)) (lf 3260681))) (node (node (node (lf 335889) (lf 3260741) (lf 335889) (lf 335889)) (node (lf 3154485291) (lf 1135019264605519918) (lf 3154485291) (lf 3154485291)) (node (lf 14698504387) (lf 1044959918857977888) (lf 14698504387) (lf 14698504387)) (node (lf 1941675) (lf 8191210135125922136086) (lf 1941675) (lf 1941675))) (node (node (lf 5435957263) (lf 3375485) (lf 5435957263) (lf 5435957263)) (node (lf 1532083) (lf 113262583201856) (lf 1532083) (lf 1532083)) (node (lf 14027432137) (lf 1022425979681292348) (lf 14027432137) (lf 14027432137)) (node (lf 2007267) (lf 8191201135623248773156) (lf 2007267) (lf 2007267))) (node (node (lf 972865490711134356) (lf 963875882433953856) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12953559227) (lf 9150621013826612281444) (lf 12953559227) (lf 12953559227)) (node (lf 14564384921) (lf 7010501415318493364236) (lf 14564384921) (lf 14564384921)) (lf 1007707)) (node (node (lf 35736342749201) (lf 7084387480700872769566) (lf 35736342749201) (lf 35736342749201)) (node (lf 13624713411) (lf 846758100450377748) (lf 13624713411) (lf 13624713411)) (node (lf 843875) (lf 8560145012202737745934) (lf 843875) (lf 843875)) (lf 3195157)))) (node (node (node (node (lf 155659) (lf 3277089) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 9298194927933650157598) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1022425977131155478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 8117423157731438084116) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1646761) (lf 3211609) (lf 1646761) (lf 1646761)) (node (lf 103915728511141) (lf 9298077846437966217268) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793800333) (lf 137999849816102) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941677) (lf 120952453529626) (lf 1941677) (lf 1941677))) (node (node (lf 1812127763) (lf 810734803405406238) (lf 1812127763) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 125358016593996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832836757) (lf 1022431477776384068) (lf 14832836757) (lf 14832836757)) (node (lf 16980582645) (lf 1044938474622779448) (lf 16980582645) (lf 16980582645))) (node (node (lf 120958896832660) (lf 1144027563976278094) (lf 120958896832660) (lf 120958896832660)) (node (lf 69823350956079) (lf 846753702403866636) (lf 69823350956079) (lf 69823350956079)) (node (lf 1126021967399051466) (lf 8560226075896518934540) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 8523604031))) (node (node (node (lf 1597603) (lf 3522861) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 112161729380396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416069) (lf 138001460477978) (lf 5436416069) (lf 5436416069)) (node (lf 108807751456828358694338600) (lf 7231844335302459260950) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060943) (lf 7896071256936496496698) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644899552838074382) (lf 1130507971886301232) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718439) (lf 7969732118148251156512) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 98965106622510) (lf 1237015) (lf 1237015)) (node (lf 66524279119897) (lf 139651802185806) (lf 66524279119897) (lf 66524279119897)) (node (lf 52232775720983) (lf 1044959922079203408) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 8191246184813662093372) (lf 7986798679) (lf 7986798679))) (node (node (lf 34636696870935) (lf 16643981319) (lf 34636696870935) (lf 34636696870935)) (node (lf 1581121) (lf 1022407284896333838) (lf 1581121) (lf 1581121)) (node (lf 52232909938767) (lf 855761998686928910) (lf 52232909938767) (lf 52232909938767)) (lf 3195139))) (node (node (node (lf 1171591) (lf 3309881) (lf 1171591) (lf 1171591)) (node (lf 3825541157) (lf 9371981911925203976236) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 1022420480244023328) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 990874387568066582) (lf 893003) (lf 893003))) (node (node (lf 81605370723245044522893318) (lf 3285391) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879686289) (lf 136351925076026) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092016033906830) (lf 124808529051704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958563) (lf 8560136014899087638560) (lf 958563) (lf 958563))) (node (node (lf 2214797333) (lf 12080701492) (lf 2214797333) (lf 2214797333)) (node (lf 1126004372998078634) (lf 8486529214475047567450) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076798002144061571270) (lf 8191020978444014092300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66527500640313) (lf 8191291225207982391364) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 122606352326799) (lf 1144040758115811430) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115691421873) (lf 1022438071222370318) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202699612319) (lf 6493992582353198022670) (lf 140202699612319) (lf 140202699612319)) (lf 3195149))) (node (node (node (lf 598057) (lf 3211591) (lf 598057) (lf 598057)) (node (lf 12550774955) (lf 16643981358) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 846766896543399972) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958059) (lf 8117504223624242528278) (lf 1958059) (lf 1958059))) (node (node (lf 3288604689) (lf 3473789) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 9298122889031309770816) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1022435875286089788) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 8191291207615796346916) (lf 2023651) (lf 2023651))) (node (node (lf 50031738707979) (lf 1026926277217255488) (lf 50031738707979) (lf 50031738707979)) (node (lf 106115557138605) (lf 9372063008604333998182) (lf 106115557138605) (lf 106115557138605)) (node (lf 1117012018962432152) (lf 7231916387398939181068) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2056411)) (node (node (lf 1297071879269629968) (lf 9371810767442782191646) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1613893) (lf 1022425976996937748) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 675621311724306452) (lf 1892579) (lf 1892579)) (lf 3326229)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 6862999537914772619308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 1022439171270885398) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798886) (lf 720658405899059222) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812045835) (lf 3342681) (lf 1812045835) (lf 1812045835)) (node (lf 103915460010125) (lf 117659824472116) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 1022424878693253158) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484301) (lf 990896377800671258) (lf 16980484301) (lf 16980484301))) (node (node (lf 945853788350218387) (lf 10604306462) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12013854871) (lf 139651667968076) (lf 12013854871) (lf 12013854871)) (node (lf 14832672917) (lf 1130525565414785092) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 936856480001851448) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 1135024762902249558) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 1022425976460066828) (lf 69823216705567) (lf 69823216705567)) (node (lf 68725718605901) (lf 5903633721598635327502) (lf 68725718605901) (lf 68725718605901)) (lf 1148555360443678942))) (node (node (node (lf 172037) (lf 3211569) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 8412643133699505373228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094345) (lf 138002668584986) (lf 7047094345) (lf 7047094345)) (node (lf 16712016103) (lf 8191075027137100775446) (lf 16712016103) (lf 16712016103))) (node (node (lf 13758472331) (lf 3539301) (lf 13758472331) (lf 13758472331)) (node (lf 91277957943849737030778894) (lf 9371810782835944980538) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 122609573945543) (lf 1022435874480783408) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040730801) (lf 8191147090228696973344) (lf 16040730801) (lf 16040730801))) (node (node (lf 10671562903) (lf 112159246352430) (lf 10671562903) (lf 10671562903)) (node (lf 94300641436780481642561560) (lf 119861129461846) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 103367511432038939215151174) (lf 1022439175968505948) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2040055) (lf 8191327249606954909756) (lf 2040055) (lf 2040055))) (node (node (lf 52231030431771) (lf 16912449543) (lf 52231030431771) (lf 52231030431771)) (node (lf 4362592313) (lf 124804099670030) (lf 4362592313) (lf 4362592313)) (node (lf 52232909873183) (lf 972855590743392270) (lf 52232909873183) (lf 52232909873183)) (lf 3326211))) (node (node (node (lf 139271) (lf 3473723) (lf 139271) (lf 139271)) (node (lf 7046897705) (lf 864793387331960878) (lf 7046897705) (lf 7046897705)) (node (lf 6107553867) (lf 1022424878290599968) (lf 6107553867) (lf 6107553867)) (node (lf 811083) (lf 7674692293861860409366) (lf 811083) (lf 811083))) (node (node (lf 7600770206283894702214) (lf 3424627) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 9371972912422530613306) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 124809468690488) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974947) (lf 8560172043696106668064) (lf 974947) (lf 974947))) (node (node (lf 5972959257) (lf 12483338298) (lf 5972959257) (lf 5972959257)) (node (lf 68723839311931) (lf 138553766936676) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076798002144061472918) (lf 936825693675929612) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905708437736) (lf 8191345275000580702288) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 122608365592727) (lf 1144052852743716988) (lf 122608365592727) (lf 122608365592727)) (node (lf 106115624304816) (lf 1022399588717477908) (lf 106115624304816) (lf 106115624304816)) (node (lf 140202699514015) (lf 855761998687174670) (lf 140202699514015) (lf 140202699514015)) (lf 3326221))) (node (node (node (lf 1253511) (lf 3375437) (lf 1253511) (lf 1253511)) (node (lf 1417261) (lf 1135032458745249838) (lf 1417261) (lf 1417261)) (node (lf 51132727140365) (lf 1022424878559035428) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056363) (lf 846764694902669338) (lf 2056363) (lf 2056363))) (node (node (lf 10805715087) (lf 3383707) (lf 10805715087) (lf 10805715087)) (node (lf 33538930286613) (lf 9371927879724791709760) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728707) (lf 999902478013808700) (lf 1728707) (lf 1728707)) (node (lf 2056403) (lf 8117423173124600873008) (lf 2056403) (lf 2056403))) (node (node (lf 10805747853) (lf 1144019867529101376) (lf 10805747853) (lf 10805747853)) (node (lf 139101174472877) (lf 1022395190134030348) (lf 139101174472877) (lf 139101174472877)) (node (lf 51133398212635) (lf 936825693676175372) (lf 51133398212635) (lf 51133398212635)) (lf 8389566557)) (node (node (lf 12953329823) (lf 9371873817837565493278) (lf 12953329823) (lf 12953329823)) (node (lf 11953940561512599404548) (lf 1044959918052671508) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 59930430971973) (lf 720657307998093332) (lf 59930430971973) (lf 59930430971973)) (lf 3277079)))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1138823) (lf 1138823)) (node (lf 125905692565667) (lf 9371756731943835041836) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466154191170060422) (lf 137999446966298) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 882787994900316182) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476770955) (lf 3473755) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 136351522422836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1022438072832983078) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 999907975236206618) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182836929063844724740) (lf 810742494416699399) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 104465551376534) (lf 9298122896727891165262) (lf 104465551376534) (lf 104465551376534)) (node (lf 1098999269854691476) (lf 1022438074980466758) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443547829) (lf 999913472794427448) (lf 16443547829) (lf 16443547829))) (node (node (lf 52229017165851) (lf 1144034161046044762) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575583) (lf 1022439170599796748) (lf 12953575583) (lf 12953575583)) (node (lf 16980353243) (lf 7231799294908138962958) (lf 16980353243) (lf 16980353243)) (lf 9408965512754617893054))) (node (node (node (lf 1220741) (lf 3375413) (lf 1220741) (lf 1220741)) (node (lf 15503515811) (lf 117659287601196) (lf 15503515811) (lf 15503515811)) (node (lf 14564270279) (lf 127558583386138) (lf 14564270279) (lf 14564270279)) (node (lf 15638241481) (lf 8191093041535610290198) (lf 15638241481) (lf 15638241481))) (node (node (lf 13758734477) (lf 3211625) (lf 13758734477) (lf 13758734477)) (node (lf 35737416622121) (lf 113262180548666) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609439662223) (lf 1044959919931719728) (lf 122609439662223) (lf 122609439662223)) (node (lf 15638077617) (lf 972865486348288032) (lf 15638077617) (lf 15638077617))) (node (node (lf 14429642899) (lf 1105966) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 136353804124246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748119) (lf 6051171644292049518604) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 8117459209618201296958) (lf 16577781975) (lf 16577781975))) (node (node (lf 52231030431759) (lf 17046683655) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362575929) (lf 1130507969604599822) (lf 4362575929) (lf 4362575929)) (node (lf 69825364418591) (lf 720654009463209998) (lf 69825364418591) (lf 69825364418591)) (lf 3383707))) (node (node (node (lf 204805) (lf 3547567) (lf 204805) (lf 204805)) (node (lf 11879653541) (lf 12885426222) (lf 11879653541) (lf 11879653541)) (node (lf 13758980235) (lf 1022435873407041568) (lf 13758980235) (lf 13758980235)) (node (lf 1958125) (lf 8560136009401529499670) (lf 1958125) (lf 1958125))) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 1482931) (lf 9298077853035035983936) (lf 1482931) (lf 1482931)) (node (lf 14027448525) (lf 1022421581634715708) (lf 14027448525) (lf 14027448525)) (node (lf 679987) (lf 8560226086891635212320) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 1144016568994218042) (lf 14563877015) (lf 14563877015)) (node (lf 35738221977645) (lf 139653412798566) (lf 35738221977645) (lf 35738221977645)) (node (lf 12691900403601495359512) (lf 7674566187574735667212) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 136905574121688)) (node (node (lf 999903581619609750) (lf 10603577374) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115489988768) (lf 1022407285298987028) (lf 106115489988768) (lf 106115489988768)) (node (lf 1144036915530023070) (lf 7305766415188206534670) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3260687))) (node (node (node (lf 1253509) (lf 3178833) (lf 1253509) (lf 1253509)) (node (lf 33538124849165) (lf 7084387492795500675124) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082885) (lf 1130517866685792292) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 972865486348091418) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 3506559) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337364) (lf 138551351017536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698569923) (lf 1022424880303865918) (lf 14698569923) (lf 14698569923)) (node (lf 1728691) (lf 8117504237917893689392) (lf 1728691) (lf 1728691))) (node (node (lf 14832377997) (lf 1026932874152804428) (lf 14832377997) (lf 14832377997)) (node (lf 16980091061) (lf 1022405085738827788) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357895706) (lf 1044912086343680012) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8389369917)) (node (node (lf 864779649745617040) (lf 119857371365406) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15369576645) (lf 1022407285433204758) (lf 15369576645) (lf 15369576645)) (node (lf 107598678076771388835266596) (lf 8117288049742616723476) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195163))))) (node (node (node (node (node (lf 90119) (lf 3178785) (lf 90119) (lf 90119)) (node (lf 12013838499) (lf 138549069316126) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 1130506870629826582) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307497435301) (lf 972858889278521364) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1646737) (lf 3424599) (lf 1646737) (lf 1646737)) (node (lf 103915728511147) (lf 105565196386356) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323589) (lf 1022413883576811558) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941733) (lf 990888681219162138) (lf 1941733) (lf 1941733))) (node (node (lf 1204243) (lf 105562042269703) (lf 1204243) (lf 1204243)) (node (lf 1098981675319574692) (lf 9371981922920320254016) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14832787653) (lf 1130525565012131902) (lf 14832787653) (lf 14832787653)) (node (lf 8389566565) (lf 972880879511109688) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832607373) (lf 981897977524863054) (lf 14832607373) (lf 14832607373)) (node (lf 35738356244511) (lf 1022413881831981068) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066955) (lf 8191237151226128269324) (lf 122610245066955) (lf 122610245066955)) (lf 1139548160517701820))) (node (node (node (lf 1335435) (lf 3375405) (lf 1335435) (lf 1335435)) (node (lf 6641602578041397330052) (lf 7527136367765052981292) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436416071) (lf 103360737280026) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 720658407509721110) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 9371981916323250487348) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232104501263) (lf 846773493613166640) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958119) (lf 738678303577374752) (lf 1958119) (lf 1958119))) (node (node (lf 12147957909) (lf 11543830572) (lf 12147957909) (lf 12147957909)) (node (lf 1107989973884518550) (lf 125358150811726) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 52232775721043) (lf 1022438075651555408) (lf 52232775721043) (lf 52232775721043)) (node (lf 8121147479) (lf 8117423179721670639676) (lf 8121147479) (lf 8121147479))) (node (node (lf 52229017165839) (lf 15436144742) (lf 52229017165839) (lf 52229017165839)) (node (lf 140200551866527) (lf 124804099424270) (lf 140200551866527) (lf 140200551866527)) (node (lf 2072797) (lf 720654007852548110) (lf 2072797) (lf 2072797)) (lf 211114689232960))) (node (node (node (lf 188423) (lf 3211577) (lf 188423) (lf 188423)) (node (lf 3825541159) (lf 138550008840236) (lf 3825541159) (lf 3825541159)) (node (lf 14564335817) (lf 124805307629600) (lf 14564335817) (lf 14564335817)) (node (lf 16712016041) (lf 855766396733685782) (lf 16712016041) (lf 16712016041))) (node (node (lf 81605370651179753903570950) (lf 3457387) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879686313) (lf 9298140900131284402234) (lf 11879686313) (lf 11879686313)) (node (lf 8781587041621250719886) (lf 138001460478008) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 130857454665904) (lf 7969840204539308245024) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 2214797335) (lf 139647037456430) (lf 2214797335) (lf 2214797335)) (node (lf 1126004373065261234) (lf 136354072559706) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 119311441649815) (lf 5903624713299868942348) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121032793) (lf 8560280146579838173246) (lf 8121032793) (lf 8121032793))) (node (node (lf 105014166282391) (lf 1144039658604183652) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362543153) (lf 1130517865209397262) (lf 4362543153) (lf 4362543153)) (node (lf 122610245099679) (lf 7969714093854136991758) (lf 122610245099679) (lf 122610245099679)) (lf 3293449))) (node (node (node (lf 598033) (lf 3293509) (lf 598033) (lf 598033)) (node (lf 3959791659) (lf 14362001454) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 1022408385884373028) (lf 14698504331) (lf 14698504331)) (node (lf 1958115) (lf 8560145016600784257046) (lf 1958115) (lf 1958115))) (node (node (lf 2214731789) (lf 3391869) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 9298086860234290741312) (lf 1466531) (lf 1466531)) (node (lf 14027432081) (lf 936852083230507068) (lf 14027432081) (lf 14027432081)) (node (lf 2007251) (lf 7231979450987862016036) (lf 2007251) (lf 2007251))) (node (node (lf 50029859659795) (lf 12885991488) (lf 50029859659795) (lf 50029859659795)) (node (lf 12685107381) (lf 9298194966416557129828) (lf 12685107381) (lf 12685107381)) (node (lf 136903762043033) (lf 7231862344203410636812) (lf 136903762043033) (lf 136903762043033)) (lf 1007675)) (node (node (lf 10625612834976808763408) (lf 102265185058846) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13624729795) (lf 1022420479438716948) (lf 13624729795) (lf 13624729795)) (node (lf 811075) (lf 8191246159524894654478) (lf 811075) (lf 811075)) (lf 3227925)))) (node (node (node (node (lf 286731) (lf 3293473) (lf 286731) (lf 286731)) (node (lf 29140078370853) (lf 11543101484) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821735768159698950) (lf 1022431474689376278) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 8191210134026410508308) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793767374980) (lf 3227993) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 8043708256622689763380) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 846767996055027750) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484325) (lf 990895278289027098) (lf 16980484325) (lf 16980484325))) (node (node (lf 10134659219) (lf 864777998933950494) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319459988) (lf 126457528238156) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16443449541) (lf 1022435875822960708) (lf 16443449541) (lf 16443449541)) (node (lf 16712114405) (lf 936853181466918968) (lf 16712114405) (lf 16712114405))) (node (node (lf 120958896832652) (lf 1144027564110495822) (lf 120958896832652) (lf 120958896832652)) (node (lf 69823350956063) (lf 1022420478901846028) (lf 69823350956063) (lf 69823350956063)) (node (lf 1126020867820241098) (lf 8560262104693537964044) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 115457101795695841518534718))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 9150503889449974857772) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973286981) (lf 124807723647002) (lf 5973286981) (lf 5973286981)) (node (lf 13282196222757233557544) (lf 7674566193072293806102) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 9887797121270128132100) (lf 3424613) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34637770711055) (lf 8043645209526441345082) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 1022424879364341808) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 8117306070738196004896) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256524826167014998022) (lf 102263507337262) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11511056563710483300376) (lf 9298185947122674466894) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 48934106488855) (lf 1022439175700070488) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114800375) (lf 7969930291925018607676) (lf 17114800375) (lf 17114800375))) (node (node (lf 52228882915351) (lf 16644104312) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738356260897) (lf 1022408384407977998) (lf 35738356260897) (lf 35738356260897)) (node (lf 69825364451415) (lf 882783596853805070) (lf 69825364451415) (lf 69825364451415)) (lf 3227907))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (node (lf 7046766629) (lf 9372062976718496792620) (lf 7046766629) (lf 7046766629)) (node (lf 5302231115) (lf 1130506871300915232) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 7010609507207108591638) (lf 892971) (lf 892971))) (node (node (lf 113810124972175) (lf 3482023) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953460905) (lf 138550948364346) (lf 12953460905) (lf 12953460905)) (node (lf 1712209) (lf 138002668585016) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 7969849211738563002400) (lf 958547) (lf 958547))) (node (node (lf 3825410069) (lf 1144013270325116980) (lf 3825410069) (lf 3825410069)) (node (lf 1548349) (lf 9372081016405773746266) (lf 1548349) (lf 1548349)) (node (lf 8191327264458147414166) (lf 6936651388628737638412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775456473) (lf 8560226106682844512324) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 122608365609119) (lf 1144040758250029158) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115691421857) (lf 1022439170734014478) (lf 106115691421857) (lf 106115691421857)) (node (lf 140202699579599) (lf 6936714440123032567822) (lf 140202699579599) (lf 140202699579599)) (lf 3244301))) (node (node (node (lf 79791760605869320014184452) (lf 3260743) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 16912449582) (lf 11611234443) (lf 11611234443)) (node (lf 51132458688525) (lf 1022420480512458788) (lf 51132458688525) (lf 51132458688525)) (node (lf 1859787) (lf 8191327228716233981974) (lf 1859787) (lf 1859787))) (node (node (lf 5436088337) (lf 3506557) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 9371909865326282195008) (lf 1482805) (lf 1482805)) (node (lf 6107586579) (lf 1130522266342981692) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 8191327236412815376420) (lf 2023635) (lf 2023635))) (node (node (lf 10404368998033136959498) (lf 1116998269630611520) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953559221) (lf 9372081023002843512934) (lf 12953559221) (lf 12953559221)) (node (lf 1794139) (lf 7674638245168773726220) (lf 1794139) (lf 1794139)) (lf 2056379)) (node (node (lf 10625612834976808763408) (lf 112160789856286) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11953832472922519257092) (lf 1022431474555158548) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859779) (lf 6936651393026784149524) (lf 1859779) (lf 1859779)) (lf 3162391)))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 7084360466799689891884) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 1130525562327777302) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563297027211302) (lf 82467130392598) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812062219) (lf 3359067) (lf 1812062219) (lf 1812062219)) (node (lf 130303739076749) (lf 119858847760436) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 1022425978204897318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484269) (lf 999903577189629978) (lf 16980484269) (lf 16980484269))) (node (node (lf 1220629) (lf 1035914784774340638) (lf 1220629) (lf 1220629)) (node (lf 12819161239) (lf 9298185946023162839116) (lf 12819161239) (lf 12819161239)) (node (lf 16443285653) (lf 1044959921273897028) (lf 16443285653) (lf 16443285653)) (node (lf 2072821) (lf 990899676335603768) (lf 2072821) (lf 2072821))) (node (node (lf 18144022454295) (lf 1144031962022789206) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216607263) (lf 1022431474018287628) (lf 69823216607263) (lf 69823216607263)) (node (lf 191321265094732) (lf 675618013189423118) (lf 191321265094732) (lf 191321265094732)) (lf 1148555360443678910))) (node (node (node (lf 303109) (lf 3244337) (lf 303109) (lf 303109)) (node (lf 10847144904496058220550) (lf 8486430109994477797420) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047159881) (lf 124809334456346) (lf 7047159881) (lf 7047159881)) (node (lf 15638257865) (lf 6936714444521079078934) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552835723) (lf 3408231) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450033) (lf 112162668904506) (lf 1450033) (lf 1450033)) (node (lf 131405666967751) (lf 1022438073504071728) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906709713) (lf 846764694902865952) (lf 15906709713) (lf 15906709713))) (node (node (lf 118208171548823) (lf 113258757996590) (lf 118208171548823) (lf 118208171548823)) (node (lf 1531963) (lf 9298140915524447191126) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151126) (lf 1044959922884509788) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 8560262131081817030716) (lf 17114783975) (lf 17114783975))) (node (node (lf 34636696838159) (lf 16912539772) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362592289) (lf 137998239203342) (lf 4362592289) (lf 4362592289)) (node (lf 69825364451359) (lf 990869989521309710) (lf 69825364451359) (lf 69825364451359)) (lf 3416479))) (node (node (node (lf 204807) (lf 3506491) (lf 204807) (lf 204807)) (node (lf 11342766245) (lf 12482723886) (lf 11342766245) (lf 11342766245)) (node (lf 13893214411) (lf 1022425977802244128) (lf 13893214411) (lf 13893214411)) (node (lf 811051) (lf 7969840199041750106134) (lf 811051) (lf 811051))) (node (node (lf 927820697673220230) (lf 3473779) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3959857203) (lf 9372062984415078187066) (lf 3959857203) (lf 3959857203)) (node (lf 1513254010252525584) (lf 138003608223800) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 974899) (lf 7969885240535582031904) (lf 974899) (lf 974899))) (node (node (lf 5973155865) (lf 12483354682) (lf 5973155865) (lf 5973155865)) (node (lf 33539064504365) (lf 139653278580836) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076798001593970114710) (lf 990868890009681932) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708437720) (lf 8191345279398627213400) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 122608365592719) (lf 94568603549726) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115624304800) (lf 124804502077460) (lf 106115624304800) (lf 106115624304800)) (node (lf 1144036915530088654) (lf 936826793187803150) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3162383))) (node (node (node (lf 1384583) (lf 3440975) (lf 1384583) (lf 1384583)) (node (lf 33538393350181) (lf 1135033558256893998) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458639373) (lf 1130511269615927332) (lf 51132458639373) (lf 51132458639373)) (node (lf 1663147) (lf 855771894291628058) (lf 1663147) (lf 1663147))) (node (node (lf 11879456911) (lf 3408255) (lf 11879456911) (lf 11879456911)) (node (lf 31339638464533) (lf 125357211287616) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 1022439173821022268) (lf 1728659) (lf 1728659)) (node (lf 2056371) (lf 8191210149419573297200) (lf 2056371) (lf 2056371))) (node (node (lf 12684894357) (lf 927853682484691020) (lf 12684894357) (lf 12684894357)) (node (lf 16980123837) (lf 1022398488668962828) (lf 16980123837) (lf 16980123837)) (node (lf 52232909840411) (lf 972854491232010252) (lf 52232909840411) (lf 52232909840411)) (lf 8389566525)) (node (node (lf 106113677910169) (lf 117658348077086) (lf 106113677910169) (lf 106113677910169)) (node (lf 13758931139) (lf 124804636295190) (lf 13758931139) (lf 13758931139)) (node (lf 57731139018789) (lf 7010483405318030360596) (lf 57731139018789) (lf 57731139018789)) (lf 3293463)))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 7084387488397454164012) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093574) (lf 124805575901210) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 891795194289274902) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624254603) (lf 3490139) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 138550545711156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523139655) (lf 1022439172344627238) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927727) (lf 990906273405468698) (lf 7449927727) (lf 7449927727))) (node (node (lf 1243022086067363844) (lf 837764097616855084) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 135252682358950) (lf 9371909873022863589454) (lf 135252682358950) (lf 135252682358950)) (node (lf 1098997070428668052) (lf 1022439174492110918) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2007221) (lf 1044949469739221048) (lf 2007221) (lf 2007221))) (node (node (lf 18144022421519) (lf 1144034161180262490) (lf 18144022421519) (lf 18144022421519)) (node (lf 17114341567) (lf 1130525561656688652) (lf 17114341567) (lf 17114341567)) (node (lf 1810651) (lf 7305586271203111387150) (lf 1810651) (lf 1810651)) (lf 8523849849))) (node (node (node (lf 1351813) (lf 3424565) (lf 1351813) (lf 1351813)) (node (lf 1035920284480454790) (lf 119858310889516) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012103) (lf 1022407286104293408) (lf 15638012103) (lf 15638012103)) (node (lf 15638241449) (lf 6936723451720333836310) (lf 15638241449) (lf 15638241449))) (node (node (lf 7527046280383705464964) (lf 3309929) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91880723694654925561987088) (lf 8412643141396086767674) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 131405532684431) (lf 103360737280056) (lf 131405532684431) (lf 131405532684431)) (node (lf 130857723298000) (lf 990879885126205472) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14429708439) (lf 126452897726510) (lf 14429708439) (lf 14429708439)) (node (lf 94905178124558541550600218) (lf 138552827412566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610110881991) (lf 6493893502061884063756) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023655) (lf 8191246185913173721150) (lf 2023655) (lf 2023655))) (node (node (lf 86441664369572614550798350) (lf 17046757502) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 35738221944865) (lf 882783598934523918) (lf 35738221944865) (lf 35738221944865)) (node (lf 69825364353055) (lf 6936696425724523053070) (lf 69825364353055) (lf 69825364353055)) (lf 3178761))) (node (node (node (lf 335877) (lf 3178821) (lf 335877) (lf 335877)) (node (lf 15637749925) (lf 1135012667535654958) (lf 15637749925) (lf 15637749925)) (node (lf 13893198019) (lf 1022438072430329888) (lf 13893198019) (lf 13893198019)) (node (lf 1941731) (lf 7231979443291280621590) (lf 1941731) (lf 1941731))) (node (node (lf 1140973581) (lf 3449251) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 9371864829330008408128) (lf 12550840499) (lf 12550840499)) (node (lf 114912858316945) (lf 882808887701962812) (lf 114912858316945) (lf 114912858316945)) (node (lf 111830139851395718072385586) (lf 8191345248612301635616) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780629) (lf 918839886025949248) (lf 10805780629) (lf 10805780629)) (node (lf 68723839311925) (lf 138555109113976) (lf 68723839311925) (lf 68723839311925)) (node (lf 1549304248486395928) (lf 7969714092754625363980) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 2056315)) (node (node (lf 999903581619609742) (lf 1144001175226794014) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1597507) (lf 1022408384810631188) (lf 1597507) (lf 1597507)) (node (lf 1144036915261587614) (lf 7674701296663068655630) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3293455))) (node (node (node (lf 1384581) (lf 3211601) (lf 1384581) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 7600896326860307644468) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301387) (lf 1022435873675477028) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315693613) (lf 990879885126008858) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 3539327) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025196665124454420) (lf 139650862661696) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569875) (lf 1022425979815510078) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056518695862450) (lf 8191345257408394657840) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832607393) (lf 1035940073541779532) (lf 14832607393) (lf 14832607393)) (node (lf 16980091053) (lf 1130491476795719692) (lf 16980091053) (lf 16980091053)) (node (lf 104576584816600607743361050) (lf 7231979437793722482700) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 114852565098911132447113276)) (node (node (lf 1335331) (lf 9371927861033094037534) (lf 1335331) (lf 1335331)) (node (lf 15369609413) (lf 1022408384944848918) (lf 15369609413) (lf 15369609413)) (node (lf 130307766132933) (lf 738671706507608084) (lf 130307766132933) (lf 130307766132933)) (lf 3244315))))) (node (node (node (node (node (lf 155655) (lf 3211553) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 139648580960286) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 1130507970141470742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229124) (lf 1044916484390191124) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1384601) (lf 3473751) (lf 1384601) (lf 1384601)) (node (lf 97318390292621) (lf 9371810779537410097204) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 1130500274633703462) (lf 114912724033677) (lf 114912724033677)) (node (lf 2072813) (lf 104457765847066) (lf 2072813) (lf 2072813))) (node (node (lf 1543675923) (lf 112159112134663) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675319574676) (lf 9372081002112122585152) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14161584277) (lf 1044959920871243838) (lf 14161584277) (lf 14161584277)) (node (lf 8389566517) (lf 990895278289027128) (lf 8389566517) (lf 8389566517))) (node (node (lf 103364831641740) (lf 13825531982) (lf 103364831641740) (lf 103364831641740)) (node (lf 69823350956091) (lf 124803965452300) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956933029675210) (lf 7969930265536739541004) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9335178535360133824700))) (node (node (node (lf 1597579) (lf 3440941) (lf 1597579) (lf 1597579)) (node (lf 8412490009117514285188) (lf 105564659515436) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 124807186710554) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755045) (lf 6936696430122569564182) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887652990688889487364) (lf 3342687) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 9372062981116543303732) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 1022420481317765168) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2089199) (lf 7010501426313609642016) (lf 2089199) (lf 2089199))) (node (node (lf 1253525) (lf 1135001673023848492) (lf 1253525) (lf 1253525)) (node (lf 66524816023605) (lf 136353267253326) (lf 66524816023605) (lf 66524816023605)) (node (lf 52232775721031) (lf 1022439175163199568) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 8560145037491505184828) (lf 8523800679) (lf 8523800679))) (node (node (lf 52231030448159) (lf 16643981317) (lf 52231030448159) (lf 52231030448159)) (node (lf 17114325151) (lf 1022405085873045518) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 78069083881486) (lf 16980353229) (lf 16980353229)) (lf 211114555015232))) (node (node (node (lf 319495) (lf 3227961) (lf 319495) (lf 319495)) (node (lf 7046766631) (lf 139649520484396) (lf 7046766631) (lf 7046766631)) (node (lf 15638077641) (lf 137999447162912) (lf 15638077641) (lf 15638077641)) (node (lf 9150634525732254580904) (lf 936831191234314262) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81605370723237347941498886) (lf 3506539) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 106114751766673) (lf 125356808634426) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092566125297806) (lf 124807723647032) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 129757943038128) (lf 8117414157129253093408) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 3825410071) (lf 837768495663366196) (lf 3825410071) (lf 3825410071)) (node (lf 1126004373065261226) (lf 138553095848026) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 135804250415255) (lf 6051198665889813790732) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121032761) (lf 7674737355146901635140) (lf 8121032761) (lf 8121032761))) (node (node (lf 122606352326807) (lf 1144039658738401380) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362543137) (lf 1022435872199081998) (lf 4362543137) (lf 4362543137)) (node (lf 140202699612367) (lf 8117288046444081840142) (lf 140202699612367) (lf 140202699612367)) (lf 3326217))) (node (node (node (lf 335897) (lf 3342661) (lf 335897) (lf 335897)) (node (lf 3959808043) (lf 14630469678) (lf 3959808043) (lf 3959808043)) (node (lf 1679437) (lf 1022413883442593828) (lf 1679437) (lf 1679437)) (node (lf 2056431) (lf 8117450180428713984022) (lf 2056431) (lf 2056431))) (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 8043744292016778559552) (lf 1466515) (lf 1466515)) (node (lf 941365585509941392) (lf 1022431477239513148) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007219) (lf 8117423166527531106340) (lf 2007219) (lf 2007219))) (node (node (lf 32437673615371) (lf 12886007872) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685107373) (lf 9372063007504822370404) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 7969732107153134878732) (lf 16711885001) (lf 16711885001)) (lf 2072827)) (node (node (lf 1297054836638023696) (lf 9371783745845017919518) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14161600707) (lf 1022421578950361108) (lf 14161600707) (lf 14161600707)) (node (lf 811043) (lf 8191345238716696985614) (lf 811043) (lf 811043)) (lf 3277077)))) (node (node (node (node (lf 548875) (lf 3326241) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 1135001672419229740) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393167559) (lf 1022435872735952918) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273252903) (lf 8191291198819703324692) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1138699) (lf 3277145) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 8486430114392524308532) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 1022420480646676518) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676941) (lf 999902477677985818) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 927828393717252126) (lf 12013723795) (lf 12013723795)) (node (lf 12819259559) (lf 136353133035596) (lf 12819259559) (lf 12819259559)) (node (lf 14564237461) (lf 1022438074846249028) (lf 14564237461) (lf 14564237461)) (node (lf 2040053) (lf 990896377800671288) (lf 2040053) (lf 2040053))) (node (node (lf 120958896734348) (lf 14362402902) (lf 120958896734348) (lf 120958896734348)) (node (lf 34638576082975) (lf 1022421578413490188) (lf 34638576082975) (lf 34638576082975)) (node (lf 1126021967331868874) (lf 8191345237617185357836) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 140204310257855))) (node (node (node (lf 1089541) (lf 3506479) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 9298077842039919706156) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 124807857881114) (lf 7047028805) (lf 7047028805)) (node (lf 15638257893) (lf 7969714098252183502870) (lf 15638257893) (lf 15638257893))) (node (node (lf 9887797121270329483268) (lf 3457381) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91277957943850287122169894) (lf 105565599039546) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609573945547) (lf 1022425978875985968) (lf 122609573945547) (lf 122609573945547)) (node (lf 17114718415) (lf 8560027928508030550048) (lf 17114718415) (lf 17114718415))) (node (node (lf 84023517438318590189256710) (lf 105562042269742) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11511308765289616048152) (lf 9298194954321929224270) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 47834326425623) (lf 1044959922616074328) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 8191291220809935880252) (lf 16712130791) (lf 16712130791))) (node (node (lf 34636696870927) (lf 16912449541) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738356228145) (lf 1130494775464869902) (lf 35738356228145) (lf 35738356228145)) (node (lf 52232909938719) (lf 891790796242763790) (lf 52232909938719) (lf 52232909938719)) (lf 3260675))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (node (lf 3825606697) (lf 9372080991117006307372) (lf 3825606697) (lf 3825606697)) (node (lf 6107537483) (lf 1022421579755667488) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 7231970436092025864214) (lf 909387) (lf 909387))) (node (node (lf 113810124955787) (lf 3359091) (lf 113810124955787) (lf 113810124955787)) (node (lf 12953460881) (lf 139650460008506) (lf 12953460881) (lf 12953460881)) (node (lf 1513254010252525640) (lf 124809065988152) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 958515) (lf 8191210140623480274976) (lf 958515) (lf 958515))) (node (node (lf 5972893717) (lf 864793391962521658) (lf 5972893717) (lf 5972893717)) (node (lf 35738222026805) (lf 126459138850916) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076798002144061571222) (lf 7010438364923710062604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238745) (lf 8191345268403510935620) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 105014031999119) (lf 1135043454465704056) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691323553) (lf 1130525561790906382) (lf 106115691323553) (lf 106115691323553)) (node (lf 122609976598687) (lf 8191093037137563779086) (lf 122609976598687) (lf 122609976598687)) (lf 3260685))) (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (node (lf 12550758563) (lf 17046683694) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140421) (lf 1022421580024102948) (lf 51132727140421) (lf 51132727140421)) (node (lf 1859755) (lf 8191345243114743496726) (lf 1859755) (lf 1859755))) (node (node (lf 5436219409) (lf 3539325) (lf 5436219409) (lf 5436219409)) (node (lf 33538661834789) (lf 119859653066816) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761491) (lf 990895278759051324) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 8191345250811324891172) (lf 2023603) (lf 2023603))) (node (node (lf 10404369013426501148690) (lf 1135012668140126272) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139101174472885) (lf 9372081032898448162936) (lf 139101174472885) (lf 139101174472885)) (node (lf 52233044189211) (lf 8117360102938608271372) (lf 52233044189211) (lf 52233044189211)) (lf 2072701)) (node (node (lf 1297071879269580816) (lf 113260301500446) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 97926681079912863791333380) (lf 1022438071625023508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 8117243013746342936596) (lf 1859747) (lf 1859747)) (lf 3211543)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 7600869300864496861228) (lf 95119098552483) (lf 95119098552483)) (node (lf 7896134315035445444742) (lf 1044959918186889238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777095) (lf 846759197344481302) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5033287691) (lf 3391835) (lf 5033287691) (lf 5033287691)) (node (lf 6936768500368374268044) (lf 125356405981236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 1022431475763118118) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 1044939574134423578) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182836929063844724740) (lf 1144001175697211422) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16577454231) (lf 117661569302606) (lf 16577454231) (lf 16577454231)) (node (lf 1098999269854691524) (lf 1022431477910601798) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16980549813) (lf 972891874627551288) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022454287) (lf 1144031962157006934) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953575611) (lf 1022435872064864268) (lf 12953575611) (lf 12953575611)) (node (lf 191323345494092) (lf 6936651389728249266190) (lf 191323345494092) (lf 191323345494092)) (lf 1148555360443547838))) (node (node (node (lf 565253) (lf 3260721) (lf 565253) (lf 565253)) (node (lf 11342766243) (lf 9298086849239174463532) (lf 11342766243) (lf 11342766243)) (node (lf 13490512069) (lf 124809468690458) (lf 13490512069) (lf 13490512069)) (node (lf 15638257833) (lf 7674584207470803320854) (lf 15638257833) (lf 15638257833))) (node (node (lf 11611021453) (lf 3424615) (lf 11611021453) (lf 11611021453)) (node (lf 35737416622125) (lf 9298077849736501100602) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858267791) (lf 1022439173015715888) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906709681) (lf 855771894291824672) (lf 15906709681) (lf 15906709681))) (node (node (lf 14429659287) (lf 117656804573230) (lf 14429659287) (lf 14429659287)) (node (lf 34638710399003) (lf 9371927891819419615318) (lf 34638710399003) (lf 34638710399003)) (node (lf 103367511432038389123694614) (lf 1044959923018727518) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783959) (lf 8191345264005464424508) (lf 17114783959) (lf 17114783959))) (node (node (lf 52228882882575) (lf 17046683653) (lf 52228882882575) (lf 52228882882575)) (node (lf 35738222010417) (lf 846754801915494414) (lf 35738222010417) (lf 35738222010417)) (node (lf 69825364418639) (lf 999877188910268430) (lf 69825364418639) (lf 69825364418639)) (lf 3514795))) (node (node (node (lf 598023) (lf 3522875) (lf 598023) (lf 598023)) (node (lf 11879653543) (lf 1135009369000722478) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 1022431475360464928) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 8117414151631694954518) (lf 614443) (lf 614443))) (node (node (lf 927828394321764486) (lf 3506547) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3959840803) (lf 9372080998813587701818) (lf 3959840803) (lf 3959840803)) (node (lf 1513254010252492816) (lf 127558583386168) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 811091) (lf 8560181050895361425440) (lf 811091) (lf 811091))) (node (node (lf 10268893333) (lf 1135009369605242938) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860085) (lf 136354877866086) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777753) (lf 6051252709085342334988) (lf 1777753) (lf 1777753)) (lf 1121531563521933528)) (node (node (lf 855771900802154638) (lf 837756396002197534) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 869299194305052832) (lf 1022405086275698708) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1004422578034032798) (lf 990869989521555470) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3211535))) (node (node (node (lf 1646727) (lf 3457359) (lf 1646727) (lf 1646727)) (node (lf 26941055082509) (lf 1135043453861691438) (lf 26941055082509) (lf 26941055082509)) (node (lf 59929625468941) (lf 1022425978070679588) (lf 59929625468941) (lf 59929625468941)) (node (lf 9224444023323630321834) (lf 882793492458504218) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940559) (lf 3441023) (lf 14026940559) (lf 14026940559)) (node (lf 33538661720085) (lf 126456722931776) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698602707) (lf 1044938474623098940) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 7674728336952530599984) (lf 1859795) (lf 1859795))) (node (node (lf 14832378005) (lf 13691297868) (lf 14832378005) (lf 14832378005)) (node (lf 12685058221) (lf 1022399588180606988) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961290) (lf 990868890009927692) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8389501021)) (node (node (lf 12953329817) (lf 9298122870339612098590) (lf 12953329817) (lf 12953329817)) (node (lf 15369543875) (lf 1022405086409916438) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076773038304280644) (lf 7674566191972782178324) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326231)))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 7600896322462261133356) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489704943750) (lf 124805710135322) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 936831191234068502) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476787339) (lf 3539291) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 139650057355316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 1130525563401519142) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 999917870841004058) (lf 8523735119) (lf 8523735119))) (node (node (lf 12147925139) (lf 918828891043889196) (lf 12147925139) (lf 12147925139)) (node (lf 135252682358934) (lf 119860592590926) (lf 135252682358934) (lf 135252682358934)) (node (lf 1098999269451923604) (lf 1130525565549002822) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023543) (lf 999920069864292408) (lf 2023543) (lf 2023543))) (node (node (lf 34636831121431) (lf 15301910628) (lf 34636831121431) (lf 34636831121431)) (node (lf 140200686117023) (lf 1044959917515800588) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832853197) (lf 7674521152677973508110) (lf 14832853197) (lf 14832853197)) (lf 8523849793))) (node (node (node (lf 1613957) (lf 3473717) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 9371927868729675431980) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 1130493677161185312) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899593) (lf 6936768487716607623190) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171471) (lf 3342697) (lf 1171471) (lf 1171471)) (node (lf 11215908654132681310224) (lf 9298086856935755857978) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 131406606491791) (lf 124807186710584) (lf 131406606491791) (lf 131406606491791)) (node (lf 130857723297968) (lf 999887084515164192) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 7895918115861830975622) (lf 138547391594542) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178115550791936065562) (lf 139652339056726) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804653084887) (lf 6936615359831718608908) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023639) (lf 8191291221909447508030) (lf 2023639) (lf 2023639))) (node (node (lf 86441664369572614550765582) (lf 1035953267547095140) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362575921) (lf 1022424877082640398) (lf 4362575921) (lf 4362575921)) (node (lf 12913148743045081579550) (lf 7010483402019495477262) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3211529))) (node (node (node (lf 598021) (lf 3195205) (lf 598021) (lf 598021)) (node (lf 15637815465) (lf 1144019866924613678) (lf 15637815465) (lf 15637815465)) (node (lf 14698537163) (lf 1022439171941974048) (lf 14698537163) (lf 14698537163)) (node (lf 2056429) (lf 7674701301061115166742) (lf 2056429) (lf 2056429))) (node (node (lf 2214731791) (lf 3187075) (lf 2214731791) (lf 2214731791)) (node (lf 12148170915) (lf 7896134310629814681664) (lf 12148170915) (lf 12148170915)) (node (lf 14027448521) (lf 1022424880169648188) (lf 14027448521) (lf 14027448521)) (node (lf 2023669) (lf 846766893926121508) (lf 2023669) (lf 2023669))) (node (node (lf 14563877013) (lf 918839886160166976) (lf 14563877013) (lf 14563877013)) (node (lf 68723839311917) (lf 139654620758136) (lf 68723839311917) (lf 68723839311917)) (node (lf 14564384969) (lf 8117288045344570212364) (lf 14564384969) (lf 14564384969)) (lf 1024123)) (node (node (lf 8191210140627843072142) (lf 98966650126366) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4765294659) (lf 1022413882368851988) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 7969849201842958352398) (lf 1859683) (lf 1859683)) (lf 3326223))) (node (node (node (lf 1646725) (lf 3244369) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307651596) (lf 102266661453876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082829) (lf 1022438072698765348) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501005) (lf 999887084514967578) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879587985) (lf 3178881) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 8486529200181396406336) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832836819) (lf 1130512370872401982) (lf 14832836819) (lf 14832836819)) (node (lf 8389599349) (lf 855787287454646328) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684796045) (lf 1135019265344110668) (lf 12684796045) (lf 12684796045)) (node (lf 9298023808194401697964) (lf 1022407284762116108) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 104576584825607806998102042) (lf 8117423153333391573004) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1139548161054703836)) (node (node (lf 2617548835) (lf 125354929586206) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 1022413882503069718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705812644037) (lf 7010501419716539875348) (lf 134705812644037) (lf 134705812644037)) (lf 3277083))))))
set_option maxRecDepth 524288 in
private def p29055 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27c204bc6e90dc21d543b48a571916321c5d7824f05560a8c5b0876b168e1d743a08b5901c2010c2f087270c2622d445b88e711ba230c47b878d0b6a16c43d388ff1202237c46587d5106e031416080971f75250637486e10eaa295c6558a5d07b20584080808d0096013c5dd8c91054e250252ec6e90dc21d5452b8cc519560f1457d4a578dea1ba41c0903714ae02340ad831e94af0e0408083d90ed21db452e8ad714ae0e2c5584a5d94f20e441c38a5c94f329e41c18b06a06f0e0437a86e9206b013402783249fd31c24469c8dd11a61b725a0c8db11192cd646f87d49663223458dc8db10112bae5758c6095e31dac3b48af1169a2cc42d58b4095e32bc458d8b3495e316b42db8b2095d70f2465c4ae58ed61da45838af115ca2bac2d88fe8910b1ba437088850ea940ce03687bf11c21f8c08c4fb98e4e1a6426384c50b5210043c68fb90c2122163b4888516c1221e3958533110e1842818c02b047940be43e902d91c21f2a7f4c4051a3d22163b58b47169e1aec3198645203a1d7437a86e90ce2199c3b68b590ad226d404680f5110a16a42d884c71651221656689b520222bec1c3808d14da0b2c52287270d32155c7d8878d045e23dc46e8321110a04ac2b08fe9167940ae0b080ff011940a64b2879f137124661ac8357123140963cf89bca03b1ba433386e10c861af42228750a03304040464b4f8dd21b843a9488f8dd21b843aa8569111d23061c083d8911f1b8437487530c8619143aa901916a61da433388c10d862d3c80e879f205225a44474b4f859e4092460c6e10dd21d4c31986430c8a1da435d896b204e04041ec88c116a92c9602287ef025d23061c0876b0eba1db45638b4f133e26845a186990e4e023427084e5164a2c2c2d884530cfe164c3c688f511ce23041338a68a05315a41679027933e268404650258ed225aa80dc3c903d925ae80d8b54911f4074046879f12d51f0e03687c3111d408681087c0a04710c40a9855d09b22234810c8db10fd407e165808ca03b27144e3808ca0371e7c57a50198dd21b8480950178ed21db41d4501581ee023258dc5b11635404e31c8752a0230b3c166808ca01f09941ac833c8a430cf4807857e8a33146437285209ed30d9c7b4500f90ae216c44f459b8ed6166a806c7670e2a16943bf500b81fe07ea804c8dd110921e64548878a00f040c046500590b6215a45cc8cd117121ce32c887310a5400e15b82b0a0033e1c4714f8f8eca0e140b48fff0676195c7c74fff870a3d827fec66d0dee16327fdc76d05c60e5c1a54ff989b613127fbc455091d3fd6221808c9183225c46188c09fe7116427885990b193f0e3b68f5b06923d7417482eb1f851fe646f87f89fe31f0c0364f5b8eda19d413782711eb53fbe4048fed91b6211a7f5c3631fa92246448884b914a212a7f4c4eb0a691eee3dd88249fcf1a2435e4fe5918a19627f1c6a70f2537962028de49f831db437d82e905d63f042c748e58eda162437d834a8f6b1ed44724fe187fa123a7eec6971fb93f7e13583671fbb02ec14e489591e622527edc76d04e20d227ecc7151faf16943c147998d4e1e627eac76d05c60e841a24fd389e613d4016455384be0b422a6c5530dda15327e8c6a90ced3f3e230845d005918562f186149f9b17ac35684150e76188a7dec4551f793f2e39b87929f93096412a86089f8f17ac2f7823c918315dc36b8658913b1eec46086588f6f1edc44e4fc591ce225a7e1c4651f83118c016445788b6115c0164f859f0a225a7dccfb911ed3efe2f685ef00593ef634b8f9a90631cfc09e831e8f731ee44184fb18ec2098c7d84fbb8cfa19627dcc8dd116d3d8e7b18658910f22e446688869f630e2c15b878d1f620aba439c8cd1189166e38a859b0efd11e62bb8479112a23cc4394fb7912a23cc4714fb5919a20b27d9c76104ce0e44159878d1f6320b446688f8875f0ebc1964faf866201b442487c391961f0a7d6c3e108310c3601e8255040208a2181c3030dce0c327d5c14b0212045c0f48fa98fc63e9e470880682e313dc2c4416f82e2002c0b74fa58e7e04fa29fc2db063d14e629c853f0df918762f5861d0ced3e8e10082269f431c741834f9f80a20f9422a84169f3b12bc2734ed38bd217b41ff4ed19da23b4c2158eda9da310cc2178ed09f371db413586769f33093c1db832c9f2f23844194f9580a210f40464f9382e605e4185481391c2204a434c8df10d13e463af85790af60cec44a86cf0f76238c3be45798ebe213442a87bb0f6e238c44e85790af61b34325877c837b0e3c06081bc9f1f1b6c2be4f8d84d60d227c5c44701191926324877d11c61eec42688cf0672195436e46498c92193436e83391f13234c46e88509f0f23cc426423785ca08dc18e41df83ea04cc0ef4f858f6a23d27accf590b1d3dae2f087090cfa3daa7c1c5e90c0d3e0639f86fc9eff082c15a827c9efb0ad413f4f7b8ed611642c64f798252062a7bbc1690681087e0fb821f011917063b584f70b82117c2c34f758ed613dc2e0845f0b1d3dce1118f718bd20ff43054f6f91ea213e473884e9edb0b5419c4f6b841e17ea7b4c26b068d3d9e0b482670af21b6c1a04f658faa237c43d4f6391ce230a7b0c76302d20cf2478c8f311e13d7e09483069ebb163437d83489eb716347acc4fb09fa00b27abc7390f35) (q (ReplayFast.packedGroup 6 0x2ebe1078bae93e31c444f84b7d85922df25e2c4f10a3d211e01c803d108d22be45788cd107d2eee1b68302975f1c242f0867d056e098c1ad85f904fa2e0645688dd104d2df61b882a0969f19ac3614a5d9f6a214a505cf890db927c601d803d05b60c224f1c20f18d924061208ca0916f2974036488f80da29740574887872e0c72423c26b06ce0a7a339c673007200f469d80e51b7119ce01c803d0ce51f5635387948ebb0e6c1ec46f3807200f435f866b053519ce06f80dd1aad19c67f1853d0eb1199e35286208c0f17447f143b58e661d4a064c5e901910ece45b88dd10e9032638686390c0d025e04b89b10192025c3cf87691371032604b8039007a00fc5a78625111e19cc33880c90d760a6c1da84970b2226c44918679007600f437a86e106120eca1dac977136219ec01d803d007e189437a86f30dc2147c2c8830912460ece38285e10eba25241b0820f0efa327c2fc4117919a22ba064c097007600e401e803f111e1bd433886670dc21b0c249896505920c244bb8039007a00fc4a48923041e31ec63a84711701025e5a78645111e407437486670dc21d0450586c3175e27c4064809707560b2480881410eaa311c0ad815f17f22f6465c8033020e045c61f409794161b84374901d169e191433386c3012e2ebc4f880c918b224043a083b303260ed43aa8c470ad2023406d82cb01f603d44438b7d17520bb40218091018a1f643ea88db11be211c43d84d700d601a419948878eda28741bf8c4c876b1b84374864513e2316432283b48f4f010c46f87d501890ed637086e913e2064c3b687410eaa311c1dd8c4d0ad2023406d82cb01f603d41bf8b7d17520bb40488043018a1f643ea88db11be211c43d84d700d601a419743b381921b84374901d169e19143338a0b0d862ebc4f887690eda0ed41d983a918a10ece37086e90c8a27c41d98c46876b1b84374901d0cce1b0c4f88769202e314457e876d155e0e4c4f440c99202223c5a78a0b175e199c36186450bc240746488bbb076a0f1c44380c903261dac3b489e301ea02342b287a70bb234a24f1cbc5032e30ca064c3c713d205441e386450ed203244f18afc819318cc31287690eba19c4333876d178a037c0f6880511be1f540218cd50191278e3b680f5011a15943d38aaf1a52075452d83911a05221e80e888f0bc22d3c50586670d862ebc4808c9117760ed40a883c70aae18cc32286250ed61da433880ed13c603d404685650f4e2ba45718afd15de2bdc2758699110e100421284c109ae176444081931196202c0f649e3a03a223c2f08b4f1416199c3618baf120232445dd83b5078e18cc31287690eba19c44f14d1f89ae07b4689c8811196202a3e0c8db0f8201b2666c88303ce21644074bb589ae2e26810806c876b18cc32286250ed21db466680ed0ad2023407d80f517122ed402180911a260ed466283a9032603143ea88df100a21ec0f3806909ad344e3b4875d0ce2199c4f1c76d1a2527664ec839113c5344e52d8cd595c62bf457b8aaf07223ee265cc5f10dea1b8411687e386da0c1a08bc2f504960ccc42288e10fc6045a64fc8ad11ba23a2480c9011923282c5d786670d86407437486e12022322e2b487549203126c80e8b4f175e240431986e10dd21074643c5610ea930561c88a5a93e340ac3aa4901969e025c37486e1120227c43aa4bcf91121fb646f87ec93e318cc2b0849b0ed227c43cf8ae9080a2bda480c49b177615844804bbb8dd21b843aa49018ed61da448048d191ce234436e4963932e1e7c4b14baf809e013437a86e90641282e4478b4f203a1ba43708a0b0ea9287653d8a1d06ae285253dc35906c229ea58dc1e716361fc25cec0eb03dd29e601b8a7902322c0e4458af191c21f8a575cb490b262c4a446c88d11b6295a480c5d512011f2e3e58f97058124064808d1e95cb0d5c5104a79885a157252ed02d0f7d295e40481ee94171aec31986450be21d0450580fd020203dc27084e50ac2036c038876b0ed2175420e8901173a2bac66a8cb91a3e31845e780310122093c024815114ae30540ce8a79054e297464f4a79857e030c41c88a50fb92976024823d00563ebc1ff84231a25295e52b82a9054e341418a8c9e94af093c06d82bf106a236c42383309417191437a86e90ad20234026804f064127de083812e93e32cac59f840516b524063b489011283250459585ab167d25062d685b1162d24063b5876911ff2d24442cb1f0b6e2cca3d3c76b0ed2184e57e8aef0b5a2ba204bcb4f0c661914312888f203a1ba433386e1110a1b0c3aa89b5012e184c3d386e90dc21d543b58769020213842b085d5083a2bac5728b028c271ba4370875512821da43b68613011a138447f83a88c27159430948ff8b521bd437986e915e204f42aa832120621062461cfed1069025e37486e10eaa26d4536809701ee1e9e2b4808c8c271dac3b482ab96c22d1c2d68b3c85473e9c3e540978dd21b843aa89410ed21dac4da82a30756025c1558569011a13843d382a70c2632e23d3c76b0ed22f3c309c5610ba90aae37486e10eaa0a8c37a856115e21384046815b06410a8e3b587690de61ba43388667062a08f41cd802b0556176c20c82a30aaa2bc2155c4e1011a15942ec841b09950a8e3b587690de61ba42ed8419179e305461c85551a3e06a44fb8a0b080a) (ReplayFast.packedGroup 6 0x1e325bec5ef0cde08a414d49a38e1e322a4c5c2cb057126061e283c91d7d25ee59485b71679253e398854f0dca1d524a3c7310e1e321a2a6c5610a991d6e277851c8eb31d6436f875a925b118406780a2923b056c3aa49198d52115426349178e1e13c437e49078e6619143a948c580ea007c114484d9b8238ac0d48e76905339f471881a91b8d209e35484db0d850ae635484e10d850a16354864309be1af2017c8f111550066142803b007a2eec4a4803f0192267c1428019123a24b449c820f13621a0404b883f050a2464131802f12a60e441c78917057209f415a81f307b10ae62f08707104e237445685f90c4a2312017c263041e17844d886810e0e0a1448c83ab0ebe00ec01c802f007a00fc3a08d631bfe3b944a982d5108e213447988ab104a20ec47188290bf209f417c877d0cd2094421782b9029a164423a8faf092e241a48ec9b1050a00644a78919807200f41a689691232251c1b0891c92d30b24150494f803224b44a4803f0192267c10783810e661a04383875f13162134479870f125d1eee3dd884c925b00e401e8b7d124501be372853b0ea90066037807d003224b2497c5e1115617e431287528de717ac379492d8e660b8c443823d120b18cc462c70f076920fe39687d49053178445588250bf209f431282b50d7d19c617c827d08fb20fc157c8cd10510a1646282af050a26c401f80c9012e11f438386eb0ebe25a4497894f0cf20d5c338877d11c623cc426884707020e443ea89708ce31bdc371803b007e164428f447d927226c41ae82af050a1bac2f5803f019200f404b847d0faa1e7c4e58959070631bc67d89c50bea19c223ec9b10f3e0a1401c82af13620d74496866d0bbe17ac01f80c9012e11f40be8ffd092e241433f867912f524161c0835d0ebe24141d389a2920b272c4cd8981089e30ca23ec9b1055e00fc064899f070219e41ae87070ebe00ec01c81890b221df447188f3109a211c4a942af920a025c14286eb055e11f44b84905850a1bac4d88097120a27c4157879f1299268e03d807903f524b601d803d17ca31b417a8cbe920b26c414286eb007e032404b82af0f3e0d744e2890506ce250c03c803d00fa0b44494820f056e319a482c66f007200f4636829f041e24a2142c285118b27c44a4484784ce3db2379c6330e5e199a142c28508fb1bcc4d84285812e0a1439989b900f601e47f187d5039a07ea142c03f0192267c39989b105da025c142847d06fe20b223ec2af08fa1bce3cf89648ce718cc35286be88fb19e4383875f007600e44b8894312520d7413182b7041e09f4415885b11de1df42c88188855f0e8c3ea428593620abc423828508fa24b44978391129d11f633c85e10e0e1d7c01c803f0f3e24bc4a786a106ae099c16a8339109a214c47988cd1156238c4628c750bf50a1604b89b1055e211c39982850faa25c44a1895906ba0e0c4d1428593620abc42386790bc21c1c3af8079005e0054037874107020a14482892f12e2253c1d3835704ce0b5406883390ce6213447988ab107617ec2fc82f905fa10bc0a682531f5d0a161c0809713620abc423873306ba268c7f1835d0cf21784383875f050a18942fc8bf911550a1641686a700f200ec01c807f0de61af4142847c934719e42f087070ebe250c4ac826705aa0ce442688f3115617e44aec6250c3b1c3c3a942af936219e42f087330e0e1d7c01c803f012e18743ea82af12e224bc3508f69129e0d5c13382d507220ce4426885311e6233447188c50efa19642c8844b092e257423684691af90abe39987d5187e3da4623835d0ebe1e7c37982b50faa00fc4a1895907060abc14289a31e4d311e319879f139521de4668876987f0d7439987d51ed21e7c4a18959187e0e0c37986250ce124b61c58387125930fe1ae86790bc21d7c01f894312b20e0c6238671050a268e2fa8f208c3b187431989a30c3a18941c089b10cf21784383875f007200fc61f892f0d3a211c4a7835704ce0b5463d8338987f26c4423835d070219e4383875f007600e40c485910efa238c5fcc8f3109a262e4c582d512a5262e4a9893904ce0ce2416c03b0072061a338c6790bc21c1c3af8039007e2564619894304ce0b5419c844b109a23cc45588e30bee1df42c88469092e260230ec9b1012e30fc4b286710bea1bcc15a83810e661d7c03c807f06ba211c30e8c588ce3259437982b507021ccc3af807900fe0d744238bf90c3b0a143cf82af1fc61a9c35e8677095e268c273861f0ce23e7a157c9591396250c13382d506721a9430f86670c3a214c35e84ad045e23344c5882d0d460aba61fc381136219e42f087070ebe00e401f8c3f108e31344a7892f06ae099c16a83390d3a31ee426885311e6233445588e3118a17dc63ac77d0cb21644234844b092e2572626c6f3070226c433c85e10e661d7c03c803b007201fc04b835d18b20a143cf8c4d188f00e401f8c33089619dc35486b31316124c6234c599d960f1c7854c3f8bea211c4b287331362025c1ae8bf90de60e0403c803b007201fc1428c3f189b3f8c35386bd08fb19dc25784e708fa062261fc35d0cf217843af8039007e30fc33486a90d66124c3cf8c331316311e2268980987f0d7433c85e10ebe19dc225879f186725644a1826705aa0ce434e887297f300fc76183c71e012f6601d803d0611))) (q (q (ReplayFast.packedGroup 6 0x5a419f505587460b8c39c90550f29418e3878754a0c3088c185504d86ca413282fc1291f4112ae22986a3095541767e78676a0b7030422682b30f731ee432c4fb98e363ee282cc73b0df94076356901ca0af194c2bb504f8e0e1a0482750558cd60d2a829c0990059414639786229f6f19fc7db47118e221d52827c3610ef9413616e8344868f09c41a34f738e323dca825c0c10d460ac2824c2d30685411e33a829c9083114c06086a309511b7617c88410db94116103802ca0871c74094851aa083146c28c871907fd230e46182c0a07f0b74183496986ce25a281ec2230d22182a81dc35104ca0cf281cc26b068540de22c859f0b1940c616e86fc97132e242695023813e0362810c26f04e23f4a80ec4150981405e34b80bb0929403e27885169ffb08141124ff386c63f0a7f6c3e1082d16662cc84f11f663ddc1fe84490ad6057c28f4fe582ea14627f1c66109813f861f6886700d93f7e34687130efd3f6647a8fc51ed13f5e3b0839305aa1e3446888f49f971c3c2b387549f930d941a44fc79f6e15ea42bc39310ae225a7bbc68f1eed3eee3df8839057d3ee611183049f6f3edc3be4fb389e216641fe85169f631eac3eb4faf8e220c1a7d6c1311f4f1fb43d94fa58d1e3f827d1c72d0f253e5e346900c9f1b16642c54f898d1e1c647bbc3fd1f053db607b80d68d271abc76945a78d26169c3bf4f6989d6164c7b3c44f0aed3d761278fae9eb3096c11642c788a615da161c2c70586023266ac7bf10720b0265cc6790ef9327e133834097771cb443ac6af0f2514ce43a90090a652df607a80d6898719a42614a7b87c2106a497c709125d27de0248cb8911f00c444745218eca148223cc76308f125a63b68f8c922f0e3c7b346498ebe1922481c04b193d23ce2f48b7c91cf1dac7ac48e181da408a46fc6a11f610ebe12783ae91bb1a847d948db8eda3d7246cc7651eed235e3b08cd491ab1d845dd48cd86be29ea037c6ed00dd232e3b58916908f1d9442348bf808a27da303c7690c0d22a63458968910f0b8c44348818eca403a0efc39b03bd0cf63b2833c8bef17842fb46118bc61842109c0350425085601a8214842300d410843f3806e0fca1f7c03707dd0fb601b83ec87e300dc1f840ab806202aa056c0310159029e01880a6815300c405440af806202ba098c045026104be022812e825b0114096411b8066046a061c0430185031e02180c6818b010c06240cb8086032a119c047046508d602382348463011c118411d8066047208cc0330231102602484088817012420544078092101a206c04908191f1e47987c68f5f232c3d748639196218a40fc8cb103d205646588148f9f232c3e74837919620da3edc8cb0fb521b6465888090c3232c43647ad91b61eb242dc8db10c1207646d881c8fe3236c3f847e591b61f92420c85b108120ae42d882a900722a440148ad919a3f9241ec8dd1079229e46e88ac90b3216445348a390b2228a433c85910cd22f642c88be91272164449488390b2220a438c85910e1229645288bc9073229441c4821914a208240bc8a5102d233e45289028f5723843d548a191c2228242fc8e110bd1fee47087fa8f53237c3d4481991be206236ec8d90db9232646b86dc918f235436e47c7919e1b7232cc8c90cb11f16463865880db1f1c03647bf8f8a01b23dec7bf00d91ece3de806c80271ecc00947af8f5e004a3d8c7b100251eb63d680128f571eac009485790ae216c47e878c912f16d41c9816906761b6c3b0833d0cae1b54328878d11ea239c44b857e86731d9419c43418eca0d0219dc76506750cfe3b2833e8efb1d7c3be478d8ec21e322bdc7630af515fe3b1857e8aef1d8c2bb457d8ec615f22fcc5e10bf117ee2f085fa87cb01441f24c5980a231624c5c68b131520fe3b4883e8fab1da43ea46678bd6199a48cc4db1231209e34488269eaf1a5c7ef40978ece025a790c76d1ed11e663b487989e031d9c7eb4ee58ed23f8a769c7691f953b2e0268fa49d871d9c7ec4e778bd23f22715c0511f5905c63b581709bff09547d1423d809e08f220dc0510835107e028841e8833014420c441780a2105a20ec05108391e5e3b487968f2b1da43ca47938ed21e4a3cdc7690f3537063b48f56844f00f4113458b8ed6162a2c4c76b0b110d2e3b6834a8b1f1dac2c745878ed6161a2c6c76b0b191e0e3b38782841317bc10443e98bda0fa206ac04b01a9036602580d88c4717ac311413f809a04fa06bc04b01ad034602580d081a7012c06940bd807202f2304c5e90c1118862f586208c3f17ac30f4225807a0892116c03d045908a601e8228845700f411543ff807e0ffa1a1c76d06850d163b68344868f1db41a343498eda0d22305c5e90c151e1e3b387868f0b1d9c3c247818ece1e023bfc7670efd311e0258c46958b1d7c5624b4d8ebe2d326dcc76b1fe5231601e88c481931a140644d7d8ed63ff26b1c04f1f8d34a601f8ed299ab0e542dd8bba8f531ea40094cb9884a2ed264fc0d1013e028605086769923106c2f683e70df9322e37e811318f719bc63d4a79829e29e263dc66d01463efa63ac31d03a60c82623c0f70962311a62cc4ad07cb0f9420c4c4d8dc61bac3a84c478142034a562c7630eca2b1261fc70d0c721d42619c67d041e09f25fccb470b6a28125a6c7630ec22d325ddc69d0e4e) (ReplayFast.packedGroup 6 0x4b28f2c109029e04645818558a3c709040ff8214a1ab050c08381ad21a9478627391df8d12125a8eec1e71f5204628edc43709763fb27c5c1031f15476611e802501a9475e04a80c2a3ab075448151d38d2a1b8c1be8780a3a314b460b51cfa39e329c1e18cbea39f0ee41de8ca2a15b037c85651c98cde47228e6c04d009e42d28d9d1b318d232fc17b8be0a397037c5e151c9853e46d414e51c78c1e2a3a8e2c1432387041c09651b18dd61be40e481c3064946be8d78d15085634aa480d1b11202320a8e0c2f7143946fe3f38118a37b03c48ddc09901a146e607291b78126029a8dac5e90bde42c28d9d1b317ca0bc45ed51b385e60bd463651b1849a091c63251af886610bc68551ad893645e28d5c0e501da2e52870caf121c146a60238043175932ee8d48cbb048632828d4c251048e32128c3c43b230d467e0728093233d29e60848a78a34f22b4429833ea34b0a9c5e851a38ade30425e7c12f179e15628d0c0e5012606548cfc0a705470a8c0f3519d8fda04b28cdcf871075308e6118c1d05ea2f528ccc4b70831465e2fa8c52a32b01240228c0aa3271bac37b85eb0bda15442a784b3083146468c887450e8e333a8c8ccd70e9234ba8c7c0cd098d46362f485ef04ba08a28c5c4b9216d462616586c29a53169c69451878bd617b429e841aa30b120c8c1c43f07fd45de37586f90bd617bc8bb518199062fcc17a8cd6a2ff070c18f517d99ae0f0c65d517b98ba33441e18cb4a2f303f42735177847a0c828bac5b713dd2c5e2de8b16910b1e244a08884a2e7311461e82f517ad45c68b88c45078a310a8b8c3c70792328a696cd1d1a5a14b4609516f84ae08f28b6c6e30efd45ae35785d31b8145a62d68ac08f871f0c2ac4891866222442ad51678d223e0a8b2c2010449169e38a85a6a2c7182c12e8f82a2c31a5c14f515f81f6040c249515d8d12139407c8494a2b71ae435986769f831bec7e051478cea09bc13888e68ce71bcc339915904ae451a8acc6a50c661af28abc51d0916146a83dc4ef20f54556399831e9f6f3da42c98fb68d8f4044362c6c70cb61b128a9c70b1e0145460ac813ea29f1bec2c08f5b06953f062c784651f81295e3e08a56a0fb1ccc83e514d87d617da8a5c633076941f63b6907ca17f09a413690be9ee31c647b85149847a0c728a3c10305a1451631786a50d79450e3538ed2918f22b4463514184ba08b289fc44307fd420e0b49082a27b1da439c913b85b61bf289cc265067144de1fe80c89ee71a5c7b9513588b2118c1ff4f778b460ff47bb85190a3e1124899c4ef0ad544c60b0912f820207ea320c2e1023e0c1a31fc68f091e125c7c180fd0c8218fc046512d87fa147a894d12902b604fc29d83110e9d44ae3228019011944a608781110e9f1d3c3a686fca24f06a485c512581be0ee40cb81e4a2470bd410850918836105c7cf9090a243044408786fca23f070c068511d82b6151409f4499820e046a248c4990cc21242666c0ed199a134288dc2e904de0d2288cc11b222f0cb488ac84b0fd143d621183df023243d41f651138c1e08ca888c6910c11443e076880910fe079c2688193093642da886c0050151442e0c980d08c3317f424283fe897b185c25e84188a8718642a1841a911b198c33a84948d631ad43588676899301ac0338063111a1562261c4c309914426355879aa20f0fb443387d2a20b021c2b55103810215aa880c12d002208c287fc4f10b3a162287ec43d08393e3622c8f8ca1f71b7c376851aa1f3196c3348494a1ef168c28d50f590ce1faa879c1610ad51e9e04a87a6a15f10a43e0432385b642ba18dc3230dde0c6a878c1ff00c2018c410884b102e08d41978627042943be280850d0df943b607890eb81320352855c0f1215543a60d890a502321f943ec50e7820e0462872c2050451438e034806500d6084440b87e90fa2438608d800b014d437e40b87d0a1bb421408c50db87c2108486750d98212046286bc09f01a9435645f90d38fde43465788118a19f432c1ff50cd8ade1ff2865c62f08314326034806b042a047440b87e8a18f07fc11a50b9812242e2862c0bd0d2219dc1448608a1871e7457d50c18236424c09750bf85c200b285ec091018d42e606290b90fad42ee29e841d0c6615aa3fec10b02da04bc3f887fca17340b405450b7813203c406950b58df21bac19050b388be17242c750b184b608a2857c733063942b60ce8145214a042c3ec87f1025d2ea607680e317513fd601f8ff4a157026405e50a98b5a2d0a853c10b0259429604a80c489ab1fc409644cf899e019426a50a384822e22316c7bf114a18b2850c8590fed427e377909d8df6153a84dc11300590ac613382b094f710dc53d4a1d83fe0842146c28d044d284e07a82d0919b2874466835306ba284a84cc76d05c63e0284bc0f301ad4256356823b0c45424e57887eea1231ab433b508f872a4236350878ca11706a46df508985ea3562843c2e3072e0d12842c7cf0fcd420e16a834f06751c463998710a1031ce41d18794a0ff099c7b0507d85c61bf283dc71d0df941e61718397068541de356873b082a187a83ac20f0e1217e2839c657068141c61cb836307a941be36a878ca0db0d5c4234faf85b63eba835c2e504793d7e16d871d06da3d7a46cc38f04ce2362834c71b0df9419e07280aea0cb)) (q (ReplayFast.packedGroup 6 0x153a2fec49b096612dc72c92831b2d150e70b80930136005471a8051007e01a403290db093612cc25b8e591b2e06c406287d90fae2cd43f2902d100a43646f680a703ce09dc7138e3f02ba12f612f8f8a891b026c210847b07c618bc62c448187c20ffc38c925c83fb185c25a8418824701a493d87e70f9e49646cb80f7096e435a04dce53086239542848e570a1e37b403480651c2e042408c87e70f9e026c91c8d4c8137005471a8e53086239542198e5b013630141f084210a86300c87783ff0be2143c6f68e17024601a408481190fc22cd42fe8051007e0194173802d013a026430b8d9714f6106429e849b1cb206c4852412383fa432417a8e4281370f842108e53086239542198e5b0a86005471a8051007e301460181230a121204246850f21de026c08284bd0542062a25ecded00d201ac12c825f1c7a390c71f82f5023647a43f443e580ca01ac21082a7012a08cc063860d013f126c20c409b80a2027c1f2809b20890f9633b90910c2e14f448c8418840f39dc11e41239ca610c472a85090245027e02884bd0cee081c04f802c85ff0b7c0164123802a22346a684671ca610cc72d84311caa38d41f0805108423014601850f1bda1a2424a909108aa0f942b1853d1c7a39640ff812304be390c71f82f504ee438a091cd4d1fea048c6cb809124ae12843e98883099d048e0798190802b0f84028803f0842301460190c5002a394c21884331caa396c901860304ba150c877850f0a12081492390f9111a089c22b86970ced005609184db0029048e1f08421240649fc93b4015a18a10847f68e2b09de1cec00a92792502153a00ac4211fda38ac39d801507c21214028803f180a300c23d83fd0246396c21a8e5521de081401682e1061a199a091c3e100a200fc12e86170cee080c01682290246491a00ac42107c212148628c051806009493e8fed1c560bfc277873b04da0a74081825b002a158c72a854f086a49e472d847b0c2e19da242c4850c0a0ffa17fc03f08423fb471584ef0e760bfc2a7927f07fa089c6ff825d0ccd0bfe17f84211fda13bc1f092792416120c1fe851b0e3a08aa17fc4211fda38ac39d84ef180a300c28785151caa153c37e843524f20bfc72d83fd228149f604790c51a9a019424d84b3096e39646cb8e17036203143ec927d217149fe1f0920b1cb243146a6850f1bda49fc940528383620312940c50f0a1210842738101032149fe0348065093612dc6cb809124f61f8459a80c50362385a862c3e108423014601927f1ca603f424383ff24061c6430284e7096a12b404e90c4a4ff0f84028803f0842301460184310866395472d850f2406180c12e8543248e43bc1028227016a00b293ec46707c210849018e5b086a39542878ded00d21f9493dd0d91c2d49e621083e12416480c93bce55086a396a93ac10309cd49ce25c80f709cd49c635484550d1219da80cc159203140c639b87d4966f1db48184b238d12246458ec0f5120527f637286ed0ea927e621c841893e72c744fc89f30b5627f258ecb23163a16cc59b4b238b7216bc591526f86ea3b0a936cb350fda0314005812ca207021488146d18da61b4432c504d87424132935c7830e161c5c54d52698b16163427b85dca4cf18cc3ac526585c60e5c18f526389ee170c2c352618b961e5a869c10721a5439e0a190e6a4bf1d242ad525d8d0a182292dc4870179496604892569ee31a3c7b8525781ba02a2144c2890ced49563f3811a85470a8c054525388760232928c09523f5493e0d791faa31707448c54417887212dc20b524d8976072c85b524b9fe2202c0f34017888a005a883c471220e48ea150c44924910a5e14b86630541005e0b08101002d491e0148603248e08a2924c16123e1491e1708fa0a48b180c3234f659eca135a921c8930ab1490621e841aa47f11242b5488b8ab64344445506985b641a291ec48709cd48ee0748471015148e62399237812602a291ac7d311061362919c14b03424862918c56f13f548be5038a050f3a280a58dc145032a2c6c097522d8b3a48ae278858ca45312e406b51c38892111436250d38286434c8e152278bae176435792258e721e52911c6390d0a1afa910d121027d0c5e25b90ea86230c4418b86fca43f20fc2b5521d8876105a90dc80703dd486608391dca42f0f7c2988406a42b04340e7813ea42709747ca50afa05a217c857521189e21622907c6af1b814836222856aa15f11d41f6800f0151007602490ae802f005c00e808c802b005400d808ca1c340b48705115a22a0472468c475015122d6222810109cd0f8e1f183fe8c2b234445a8614a4171114259853d082d48265858b430b262d4a903c6ad0c411ac607e84872406009c1f180bd05121ac24fbc24b006a054407689f6a40b052c86c409d8136027433b52038c060ffa900c0ed01c636ea8ffc77b0b2d47f615680c2a2cb09548b251fb893e03128fcc1a9214940ce0199032a3ef00cc0a78431206547d61ef860f081146263459188a3e71c543c151f1807203e404651ef88460f7c20383ed10be21aa8f6c34f0706211a349c5cd0d25437e296812e88ff03f423f809d0179287605690df143947ae08482f5023502ae13b80aa87cb10f430d83e49663079c59885588c03180418651e983fe20844258817042208c415b832ca3cf051408581951636) (ReplayFast.packedGroup 6 0xd228e4c6ed0b1d04960928306a38319a42c7516382b604fa472c8e50cea162a112c60b22c608928d3c2e307420d2a8d0c2c922d31a2c36147b9821a04fa2fcc6a3056e098c3dc44fd8cf21c142fc44fb89f616242c584fd08ca00b227dc4fb08c6161a10cc45901761a5c24b4209843208228b0c2dd12d145162318465005a047c0c547b988a61ee482551398eca469a895c35b056e098c61950b18d2e4584858829c9f8f113c2c98fc6a24f1d843508267072222b4429889b06821b6c2be512585aa0d5489c51238e12214c4288117107a17e43a382f8a0b71a8c82d46158bc61852448c15511214466321912a8c7f1c3431f46b1888a1ac2889c1452431222e0a7888a943b090450e51098296477287cc14d22313dde38c8f76992301446484479889e11e248bc765122d0c0e21a830280af037402b4b1b82162c6a877c0e3249d42be07290aea1d345a456150df81ba449a86dc1512249435e21f84e68b331c642cc48578b6a215a479c65d11e53eae0198faa9c7f1a1c71f41d9829a076280cc04d203143460a691eaa19f038c92850cb81c647ea864c42f23e941a62f49068a18b052486f50c38482470285ec145234142ee07a91d8a173052c08c509581ba42e2848c247222541161259122a07b1e84861501b8e66418a419c25d1065186625c86188bfb10f42fe43e584ba0f92242c43f09093fb60b0920c9f67055c90a4f8b8886480a73bc65d2391396e34291449cab1cf484a4e5381ba42f2146c25b0519394638c8fb2917f050c45f46078e6e181a443c733110d393e07a90d69c9b0e9c8b54e438e6a4422715c71b2079197e21b8fec812f197c04b4dff886e38aa17fc03d1bfd0b8617082fe908316cc4204e3f86fa1e1271ec72d1dc938d62d8857a9bdb0dd47804d4d840208f262cc6390e1a0ed2602c3ff004e02f2446c25b0449216621c84b3083920ce22192448d6b141c28a86fc8c3307447b64617808a05243e0460d848e17d40ff82128c0b1c3430440a181ea035486b80a08bfb186c20c45438d521b04258c661098d0f96301822887bb04240a781188607094c152c1550f81002601b885b0f8200241f64015802a385a150c3c703c9076617a811c80af11d485c4015802a393c2168e55084639442178e5b00ae37b401d815f05423e543228421002a393c2158e53085e396c2118e51085a395402b8ded02be0a9472c920d0a16148c72b856f03b2126c25b83031b2e1f7c0d888590b7d076621080151c9e10ac729842f1cb6108c728842d1caa015c6f6815f054a39642858e570ade48440ec920d116a1a248a18785168a2d2418bc79d168d076621080151c9e10ac729842f1cb6108c728842d1caa015c6f6815f05420a9472c8e270336142c9088e570ade27ec0c6831703b10a9625990ba85430054727842b1ca6040407e80571bda10b472a82a10a16395a150c5910319015e02b8109002a393c2158e5300d20194081810101ee38fc7138d97032e4344403901a80af0054727842f1cb610ac729806900ca015c71382a115e2201c35d82a51c7d0c0e00a8e4f084639442158e5300ca12dc2fe80951b2d0a8602b92051c4d026e1e482c080af015c6cb809b0fce0c0a02bc0151c9e10b472a84231ca201442178e5b0856394c0328421012a015c1508d4d06061f843f38b350f9e17f4054846709cd0c0e08480690231015e08480151c9e108c728842f1cb601a412e825904be38d47218e3d1c7e0bd40ff9255012a017c02b881f0fb61ebc1ee83e481371f3c00a8e4f084639442158e5300ca108425b84e708ce48dc8758d4c802b01a40328421002a394421384251caa394c70b850f0a0214246f68e57021204643f387cf0a86040430284e70c1a365c25892730b1e026c72c8e350ade390c18182f51529183600a8e51084a394c2a181010842019470b84271caa143c6f680690212142408c87e70f9e1814273849b0852396c35d8e3f02c21f8459a8095018e0a9c71e818f009e09648f8460588ce121c91b8d4c8a87005472884271caa1424091448189723db2152c3c903dd08160cb91d683fb0b04055c8371015026e00a8e510852396c2128e5300d201940358421180a300c358860304ba353404d86470d761a9435a8e3f0cee080c113822904e60bb4870883305820f14721409b884e39542128e530852396c12e806900ca01ac6028c030e821d3c721820521ca089c176827321c2211419983c50d7638fa00ac09b002a0f8403284211c2e02ac72d84351caa482c72c81fd1a9a024c15284670906395c2b780a90fa6228c2ca42a59c2e108400a809b0156396c21a8e5503fa3534049806900ca4a0428785fd1bda1f643f290d883fb121c24041238a1e062a055c09b07c2108405581231a9a121c86740ab854a009421083e1013618640fe8e17002a38d40328c051806126c25984b7095a39646cb86770362025413490a50d761f5c71f902d091a35342a184670155123607e925a854b10841f0809b0c3207f470b8051007e01a40328c051806048c6a68487013a0ffc01690cb020a048424d84b3096e37b472c90e91b2d048e21083e1013618640fe8e17002a38d4032806b180a300c049848d0cee150c2338123015237b43e687c9103a2cd42fe8fed1c56183439d861b1c7a07fc11986bb1c7e0f941528d971c9a141c28780f723aa)))) (q (q (q (ReplayFast.packedGroup 6 0x237611788dca6970e7c3ea50138e1a404a9a4c3cf0d854d1e16493458c721b12809c72d20254d0e21d841aa683117c2e385869fbb0dc41648fdca67f0b2495b533d8a2e05dc28e533b8ac2175a859c4f121654ce639987549bdb04cc18f470b8e1637b2304c7190c114cde342845507fa136c2d1848ea2030584046843b088a130a40ec7f1103a440299ac09101854a7e94f8b5d0f3e2d7a999c68726631c2c3bf532f86d23b0a8a6c45509b6123a29ccf8d0bd2166429c8e508d231a442d08f5aa17f04a481fc71d06153dfe1b28f7d82521c7481f42c789d616ac1634f198cfa115426d90610d5245340528f7c9c572f3c00187c287ef1a14960862f1efd088e1bb81291c56088c78c83f7217d4cb622788aca64b0d5c1a98a86a1df025487746778e5219da82cc76b20b14a263449288a0eb19bc8d348db8cfa41d2348c5a106d20d24373932511b5088e3488377025238ac111829f1e320fdc05882e0a6571a2435f53298b4a38fa993c62f1f111046342862f0e761a9483b86bf0d7a187c167841109cd4bc622284e6a52b0b24978478386e2293a38bc4db09810dbe38b836f0f054a061cf92948d1b1a3494052f19fba19ac978421f86da087a991c36d0592088c99153258cc21e1a991c0bb052d4a4639b839f2521430608390c0a643099c19c4ae78e762b9a931c5a124c54c7e1f083fea0e7213c7e29072a2cf1c648b3531d8d52131238dc71b02520ff428f86fb060d4536360848f0c4a453210cc3fd04314176354905c979f05245e75073a0e615fa98dc1f303154c6610083e4a4b719fc92d53178bc219ec988531585924b02989c669092d4c463b286a104ce22b2987c4410a3d3e1698185b11f09118685591d508c2131a986c59d24c54c2e80288fd10aa1edc27585ad0f1a193c2bf53098a461ff2983c4cd0d854c16343900c95cf10542aa45b78b6e2b9a7f3c6a91fcd4c0e34f85b10f1919de34f85b70f190a3e33086690d7d0a0e141828f0ced4c0616483daa5ff18d439d86a50822187a22dc0b308b61252255c0c109554bf622f8586a5f7099c80050598bd6416297cc6a91645087e1648fdd0cd6087a978c68906e20b2410f92f10d7d4bde14e91a10d7e111c8bc5001867240043be52c18d4a4b0297ac9bd25e71e744da51c98b8e117c8e49292843f1a2c16486bf2342111c1b880bb09ca22a410f83daa5e30b242cf80bb1fba0864454826984d20f92977c59f25314bb63ce8b48a5d7013402581d6a0b313dc82c52e98c4e19f445750578b424b4a58fc169163d07ae47488e311a6225482b41e983d201840f552e784160a027f3c4db1fcd4b8e9718acca5831a1496052e5888e139a971c79d159d4b860f992baa28f1d94132844d228d4b7e3498ae2a5bb0e3c4234b81970230ca93dc73d24f54b6e15a83d8915f083c83a88af05f9466e16a8265041e0cfc8cd82fca13313dc84c52d9873620c296bc1f325ab0e6c1eb478586ea1c5c78046958d2a1e12968c67d25a14b4e1ba91f2a5a30b541aa9125041e448a967c68725854b3617f831aa5973e1c45552c985b60c72963c5a10e2e0dec3c152c582d21d9446c889f10a2194c2bf52c38e2e0dec3c052c18c5e1afa92ac45324a94afe39c92bd8f2a1e5c35785d6a5770dc416483d6a5731ce43ea4f838d0a3e0a95bc68b0539480e2f19202a56b16b44fa52b386c6421a958c1690af241fa85dc25721754abe07980d2a55b1ce4955c39d0fa941fe1c7907ea3eb0b8c4b450a185ca47d21bcc7170d2a0de43c045bfa14216fa2e4c45f0b914aa6343877e8b9317242c552638b8a05c2927c5c3228520967da924e9023498c3348ed28f7323c441242d982ae1ee216bc2d905ae1ea44088210966716ec59952a7a3da29ba952c6a909b61b028bac6a114d9199e39e8666962f2c5c2dd9174962f2c5c4fa4f859f0a0b1a951c38b14a94a8695092a30b7a16d458f52a3969216cc595435ba5462a741ad8a44a5470d741af8a18a543281c4fd85b113dd4a7e1d5903d0f462d8294ec38725370e0c53752998176063294bc25705a12c8e59188269b83172c6e052958e6e170c3cb52938b8e21d2930c739074e4982948c5d10f2d4a3e37187809da7170c769528d874e4892945c739074e1f52841c3852105418634484db20c14a2626d845509254a1e2298169070a16cc290528589b6115480b4dc1874e3702941c16103f5049616d8124964b1eac0a18b24a50300fc01e860aa4ff113490c49dd8706277227cc13b09f2044a7bfcf7f0c1149f633686fca4f71ab430f527985c21bf232ac6550db20ce293bc45f0b153f2616e8fc8a4bb1cbc30f525b889a22b292bc1a91bcd495635188ac8c47013c0288622a4a319d414d481f8462207c3f9524f8712412a817d02f09a1491e10083208547024c07282a285bf178c16f52458706099c19e52398266058a90cc5e30d3622b290ac4f70df9480e34d889c9f730ddc7dc51fb827a076a8fac2e7005947c62be91eb8cae0cf26b8cd7308de35c28f4d0ab0311194e32988d285bf1cac469420985be082244fc7651132227c46990050caa0d028eec1690a41443e3e0910ea3b302c40c6420984d208228ebc16908a61482830c45509293c6638d90609aef3c642388d769baf065c6eb51d581f602f28a3c6831159371e6e38e31036e3b727e0d1471f82) (ReplayFast.packedGroup 6 0x5a41a985791f1d0ba692a8acb043e2be40b48223073e2c3c3b281670f6e16443bb9285164e114c2d9857f0dae200453542238ede4a7a10fd2551596088c10f8a9b08a2280c535838f05d11146111821f153607cc1bc83812575088e52192ad24aa2b2c5af93770446164c58787730b222d7c340925515960d6422891251ebe2a6a228d25515960994429900511fa0b5c59384530d3e1b4498142d7855e045c34492551596099499b8f1916a1088e5af925515960d640b387b7044638d459382d70c9e113c5878827056a29ac1c8888110a615e47da85a9056202fc48c42d78d020d64132857d0af61b3436d878b2001088e5358b5f0d024954565835904ca1d9435083910446114436787070e0a4c8454d8b5110a60b5c456844f161d11461ac839104461a8434082650eca1df480088eb11c61b5445688f10aea1e32111c6d70d961b4c36c8648843f4954565821f0b162c3c227867f0b260e7c5af822302d2280c0f984508447059c3db9255159615f436b912714d5087e92a8acb14d6087c587844f073e088c5af8b51262e23ac3c2458ba4aa2b2c1a9835906ae2be4521821f15350e7e92a8acb0b160d4c1ac8af9073e290a2c5c593089e059c3db9255159618d450181690b1518d62c9867f24aa2b2c364859302ce1edc383870515362d4438d863516751c6e3b4873709de41a2364c77d11c63e1c36486db09d62cec2e887370f2e29ac1c093208d93164c22781670f6e15dc2d486c916761cdc1d387968d93059c3db8635858e39345934223935a26a4111439f8c6a280c2c981670f6e0e7c59382c725222cea1cfc39f22d518d622781670f6e4954565816926522d742c9858ba38215ec59d85a90b661cdc43a8b26843f26b44d4821e894717ac2f4864686f329ac174d255159641b480288fd06e226b44d492ad16be0ba433f82c906f22c3c5ab8827252a1c9c593930316890ba61b892ad16be4954565906d200a23f447788530e0e0d5c3be82c905d24b5c50142e98b220ba45939285161e164c5a284f10b82117c59d85870e52423a174c6a124aa2b2c13383710eca26b44d485bd05d24a045a286d3252a41bc5874451a4aa2b2c1ac8a4306a62be41a6930086f319e43408b51262a290a16bcb5f24aa2b2c3b2845125b2162c16b83790d921b2c36787710672214c8028f731ee23e2415788b9115a23f4521820b0c4a18bc3c6827d16ae0ad4308882709462c9a2c5cb5f0f3e2be492a8acb06b24c8c52144518d4229aa1bccb5f0f3e2be492a8acb2646290c34083790efa400447186d511e21e3431a85a91f1a2d121bccb5f0f3e2be41b685910e350b5e92a937715950aee08b88da82cf059c5ae858b15f2491442a925515960de454d91ed14d5059e2c58af924aa2b2c42a835325b21dbc922868b04e620bc45887651356269c94f86a7244a1ce49458a6b0caa0cf419c8a0323da4dfc169816902ce2a6c15a82bb1f724d3c35f8b51164e189433c84fd0d460b5c22887c4a5b34954565826714d51e1633d87050d2b164c3be458b94d623ec42a925515964ab45af86a10722162c5a28635193e1a549708a428c6b0b4c36a878d0b5a16d459d92d91405162e92a8acb255a2d7c1c886a104ce23ec42a88ed0eca18d452191250d2a2a6c36786d90daa1e143c68b5d0b521a041ac87c50efa112c2c8858a8c6b495456592ad16be0e4435088fb059218d436a82d50f1a2a6c1b583d30736280c2de85bb26b22c9a31ac2c90d16495456592ad16be0e44350826711f62154990834d0c6a2d5c46a85a909e2163c33a866908be116497b463585921a2c9568b5f11f626b44d486a525821afc5a886350c6e4d5c59d86770e522c9c3c6898b0b5216ec0468a03026607d41cd81daa6af495456587651eea13dc59393570bc219ec22687c4a5c34954565816914064b3e1cd92e0a48b290c535885524aa2b2c1a8882f04ca47b41c182b7248a2a6c9bf92cf253d4dfe92a8acb0e724a2c501816920964d3c593535385920f4a92ad35324aa421a9bec25d044d49561b1935285d34c0c369925484df0ba4137834aa6f7168c9ad535395f24154997929e9c6b114c71a51438b52450c9a952158d420e2c3c64f018ed6485234ac265224a0ce454d834d06b21c747808b5c86e70dcc34a5281872616f43c6508f8b52423c5355225a6f2390e9458a029b831c1c1ab82d507022c3c33f8dc10efa1644278858d0cd24ddc9128b5e9b8337049bb8b5e9b8323a43b2838114d60e0c57c8dc1071e280a6e0c5cb250237047218b3b09d20b7c5ab5379871e29aa9bbc39114d54dd626e918e97b31c745ec537385b64b629b8c5d70f251c5e22a871691b31d9446c536f871217e29b6c4eb02d215fa46cc5b3100305a4229935510a6226c46c86db0afd06f60b48453037a20047e2884f0afe1b6c64f536b887a10629b4c48f030a124a93ac6bd24ea1afa9b3c0f5252d4d9634586bca6c71aa426053618502039c13e4d1f82a603b468f535f87360f529aec15103de3fbe7f7832ca6b73f9c8308827250a03ec2a953599eea2cea7b1c2631ec540765738415203a395409d8fcea6af40dc587535584ce49529a9c5af1675227e44f857ea6a3131458e8826a0df1d8434f844d115a214c47c906f0671212640a8848a69f4a4c5a251c18b5e3da26e0cdc10b9647029a6c45f0b1d)) (q (ReplayFast.packedGroup 6 0x28e2440c82f239a209437586f70cde1be42f486e3060a41e41ed8f19059a0b241678d63063a0e044408a49149e24a450d8a11144619e48d9826706ae055c1bc8cf9202216447fa84490a2d220637c86eb07b60b346b1831d07363c643379079105e0eac8e68881236600ec16c81570a464044210855f11220d841aa8ad6912331b465f8ceb04961d2444848818dc620bc37c8305104a2aa4541835919f231b46258cbf0d76092c67380ed26b920be01e86eb0df217a42f788811e32096c11382c91ac60c74417813d12d20ea25b5c3c7197d22065b586650cba3d8412e888096d72dac37586e30ea600f48e686eb0cca17a432e85ef0dc6190c322937d23121b0c046891d1e312dae01e91cd0dc62db45b5810102c238d638d83b496db1bac371875496d72dac2f485ef0dc60ed48c686bb26fa0dae1b583da96d71bac37187530d7645c457e48258dd61b8c312875310492d9e337865d05322be45438b6f14512b5624383fe949b17a42f7803d04b6407c11349d18bd617b42a2841a938b03fc553482f8bde3c648e686f90bd21b8c8da828b051a0c1c0868fb318f5209631286650cba1afc2f4882516ce17ac4e28625105d209631285e90bd627447b1882516d620be4178f73232120967b18b6d0c4e209445c49e3a39a1bac37c82c50522358c71a831c904b1bac37c85e90bd617bc37182cd0592089c6b18a4d063a0e5c1e58ad5060a0d644f188249ee73c640ad91cd0cca197480884450d793d8e3128f618cca197435f49d19396189c4e84b6f86c2278a526ca4d0c4e292a4b9d02512e52db631286eb0bd217ac3718b6916da189c3a98b6e9e3317ac2f7916f21693b4e0e783a89c87465c61e4e3f82e631ea71ac6eb0df237b419083a90272073c63d4ded8cde197414d82c51ac532866508a4f06aa31b26e0c65d251d32865b4820f149d1f8e37c86e30fc52f2601a824b14ad0b5e336865d05ad2f165ab90b485f30b541ab82f8977b1974371817902f61e1a5afc07f00ee1bac37b86f90de21b8c0bb8c8a96bb05ec2474b5784b2358a5a8c6eb0dee1be437886e3038a322a5a2c5eb0bda4daa59dc6eb0df207ec0e4917e964f45f46314b0f824205fc63d4af9a39e312c62283b718850a2e2f485ef05162b2e12d8226954f07140fd4aa585aa1c24132820f186611f417c4aa398fe17d46874a9b8dee1b8c535c4410a35290e00590b89407126c06b49cf8dd626ae3718757134f46440b348f1a34a328245cd29f15f922c681e816691031b0c43cc447094520be4178b050f462db2417c62716021e8c5b44825954e2a8c3138aa49003198c33586be8f77052c0f24773888a4052258c65b09611dc63d0879f139d1cd62b087508e4f42847c0471b8c86191404646d58d52014402584551ff11aae35587350c451b463548661095e1af2364c43b088a130233bc63324b919463408f628c9f00f490940118236004410a463584c6400a2ffcfb1018917ee3d1816688ef11dc23688ac8bf31ccc46545c98b9e076a2d0c05124a5166e8f687bb2255162e27582de8b0b47ac7c8457f870a16cc0de845304ce05a4943857f077a209444d457d8e524c2a27dc39b1bd90d1e1a380d08953065c6f043418b5a13ac9859073068223d4328878c88a31a1c2cd437b8872106a1bcc2d50e0e4002111c7290b761e3210fc71d0ed619b42329278837f1dac93e858e82cf087c5a2925515961144501857d02ce2d742d08e3f1fbe290c5a8867d037e088c16a8709224a083c4298851022e20f42fd82fd07d6045438a8bc48447087c5a2816716ba168454d837b24d506fe1a6835524d5059e10f8b450b3a059a0b8c7270f19059e2288a030afa087c5a281671006495456589ad13520de422c845f161e2c9c1118a9b0e3a05c4535846308ca0b841bb867f08be1d9413380c101b212a482d822f041213ec8a2802d0b5216140f0811f022604ac0df44a997921dec5db4223843e2d141bc845f164e19a4225866108a2280c2be816710f24954565822314860994892885324223ed42d48a6b01821a8c82584a9056a4c1a111d25515960d5c38382d5043e2d141bc8459161e19fc22f8b2708ca19a4225866108a2280c2be876502ce21e44d689a904463b4c59d85b90e721e4c53580d90b0a099c06088470d4615d480084a910a6496c266846f0bc22ef435e85ff16a10de610f922b1689088e111837915f115f692a9379159515d66be876b0b12163422f846308ca177485087390df905c6521868124aa2b2c1ac826508a2280c10f8b4502e213c42ba4171843e2d1492a8acb135a26a427b85c102e240dc2c68b270b52170c587846308ca2d7c170839320b241bc2f18b568aeb087c5a28d7d0b12163422f913d0bb9114610f8b4508a22a6c2ba92c716b915d62ba84511536088c57c81f306da4d7a2bac21f24c22d12228c21f168a114457c857524c22d7a2bac21f168a49545658789070e088c5ae85a124c638fc2e48b3b14860e7c5934451843e2d1492a8acb20ae2d749868b3b1b7216749088dc10b92172c5938b5f06f2290c1cfd1251ede19da10fc21f260a2d72174c267209629747b042d78166125a10fc21f15f2088c72192551596087c57c838502d2088c1cf8b0f06a61d940b387b7228611442c887730eee0ba452182652076214c16b8b27250e1b5c2fc8a6a88a3) (ReplayFast.packedGroup 6 0x66c0ca81971a22302430c8bbe909737b46298cc7078e30b40848cc7029a27cc08d87e910963e3c5b34ded8bd617bc7cc8ded22de324a7cccfb918e630b40848cc7029a27cc08d87e70f9e32b47cc8b911ff309dc7d84f99995a30b40848cc7029a27cc08d87e91096331c0a681791f32337a7dccc2d0212331c0a689f302361fa442587e70f9e3e3c08a85e90bde2f148c6822b195a34541398fb117220a4c66f83b70e8e0cca7d8c09301ce029a4f9cc2d198e3e3c0a6811500661bac37b86f90de217a42f585ef0bda1b8c17a82f318e6337c01e8bc504524634462822b061a0a4c656808b1a2a09cc6498b9101ce011c8db87cd0f8200744f98d092332322a7c7c253049e3e3a48dc03304ee029c870891b001a438c3de496d84a200723b8c77112d93e3e65686bb1a293e0624d84d69ee719b432e8291030a123c8554b5d9a1617a42f780ef01c603a40768cad177e2e446298179051a2d7466f8c7304e6430a7b1c79506093b4e07681e69c8706546164e3f808e091c3de4aa782b22a9a6f6c0ff045e1bac37c8ded063a0c84553c3cf154d0cbe1978849042137b60ac90b4994305f43c04b69821a01345b48af296cf2d9c19949f3884227cc2148bd993a234225e2c6f90dc60a2c18391b496cf2d9c3a0896908921d246864b6b821a2c1a5b4c1c320152d76336865d16ba42aa5b3c7471a292c1e0268c7a960b1e6c3c5c78b06092c0606f80eb17612bce01d8e3e9253199432e892916ae1afa576c03b161d2bae12c887895bb06745d24aa995522b5e0ca819717452b4e5ff810d17bd2b2e332865d0d86040488c4aa997ee06a45d349cb93962d52497cf87125d2a1e38d8f6095072ff460b860f181528a65148d169427284c62a4a4f893637fa524c429084e34ba51fc5e90bda4612514cd2b0c1e325a509cc410c1e318a4f9c42f086a34324f1ce4318c50efe1df83c11885272e4ca8a46933720ac140499591b64b2c8924971889225a612f84a2860b4c1418249598cba199435e494d8bd217bc565482f972211cc6854785988609d462545f7971a337c2388ce68bbf2bac5b0458f96f6310c13b8c3c8b171be43378348860b17dc2c79171105e1be4371830502520c221b3c25904790c162ef8a8712e217a4580882f0bee163c18291cd06ce162c1bf8a2920ea083c4f58c3d17f6065460e458b8dee19bc37c865d0bde17b414d817f0162426a1b3c5df150e2c1c3af85e916021c144b885eb160a20bc2fb858f060a0d348e6866f0cba17bc2f6894d053602ec1b3818501622b745598d7d005a0b54579813b0f0a2bb42c588e8929b177c54385e9160220bc2fb858f060a199432e837f145241d410789eb187a30740cb819b1756320430c86c2860b1be42f486e3060a2be45808b67160d163e2fb85df105e473433786f90bd219743718f190b1e0c144a68b01160e25c454391b3021a3efc4ac8c6d041e28a4058829e92b32a1c37c932506c22acc4b48a28929b253462283bb189525361e08b6a904b2dac625458f904a0d9c2c749438892128a2c7c6f90dd6209441782911bda0c741c08f190bbe19b437b85eb13c60ea45ec89d3129a272c4a1895918ea04f43af870720da0b542c7899510a2162c4cd48259e32177c41791cd0dd61be4371882506fe2f64184811f02fe31ec9b38ed30639271612b8d62904b177c4e28f190bee20bc8e688250cca19b433785eb0bde17b41b291a722de29241688a1301b603ec08191a918f60414086813b147e062492084c50b3a176c4f98cd319022fc462f8d271a3a05441258a4b884a40ca524c9c50dee17a42f686e30116097c51f818302fe043416c8b0f1a6a2e7c2918b7d093641841ff8d150a2e11d488e91ef1a4128fe6318cd723020f1c54349c580fa01e416845f78bd617bc2fb916f138928e637c86e306fe05d418449c58bee3c640ac85df0dd61be44e2831c9463020c04381fa8f07021404184a28bef177c8e686eb0cca1be432e86c302021e0c2fb83211103056455345f78cba199435f86c3088e1bac2f485eb0dc617dc12c81610eaa191a3c1d1cd1101177e8e686eb0df2177c51c8a31079a1e0a518c5df147228c4417866f0df217a432e86e3060a41e414c8aa919422b5a51cc6eb0df224a41e7831c9463177c8e686eb0df207dc51885f7063928c62ef882f0cde19741e68299148e1b8c37c8305153e46cc1b08173118331b465382771719220637586f90f070c7c18e81590bef19942f4865d0bd61b0c35f84470202096488c86468bbf20bc41288810bee1e0c46086810ebe288c1a686650bbe17a432e85eb06c60f641c0839b1ec21b0c5e2831514622b4c5648a59041e236c131869d18ce319445588b3114e2274153882b11d22eac140904f1eda11b426d8ab4946317a48928853022e236c5aa48c18f06220451185f7104a17a45b488db11563e1c1b18ad711824492511c6eb0df20f2c494831c8f071e0c4404a1b996a31fc13b8b989423092c1278c66925317ac2f789288f070db454f45f7910217dc1b8836d143517de44083630f061bac37c85eb0bde17dc1c0831d07b224a6166823c8bef22041b885f69123199432e86c28bef1c1c3af8881069a209433685df0bd219742f58a491496288c33c8a110d3a41b4133885306f2045c45685910bee35f41f58469147e28c4229848f09b6))) (q (q (ReplayFast.packedGroup 6 0x53412987c08607010c1818c4482cb046c0b28a1f18ba14241498a918bd217b422185a307fd287e0b28a1f023528de1ac877c943f19b42008665017e133426280e3008600fc33786f90bd217bc2f686e315222a6c284817d02ee028c1a48ab907fe169403b808b088600b40828a17060e39da50bc6f90bd217bc113905f143e28dc63691b3142d28de53e8ceb19f209348fb4a1f96ea2f945ed827b142e28dc1ab8a1e957302fc2d18a9a952319b433786f90dc605ec5de817902e60d246788bef14d6405c18385e90bde08ac53e8c7e82cb19b42008665017e1334262811b0cde1be42f485ef0b22059460c8a9b177a05e40b98349184e2f54535901720be08ac60e8a7d85ee285e53e8a9106b2285a535c6f70bd217b43718a6b07fd2a6e33685e90cba17b424a83ff00ee2a6c546c12115e522863bd8c4a90ff15042eb41658cda02542008665017e1334262842501c6059443f8f65219521fe2c886f70bda17a423386e307fe110428d8077007e21fc587812115e6312a43fc5910dee19b42c6866f0df21974371834d06921e1c43f8abf02d22c8243fc593157204a41ab8a8c82cb164437b866d0b1a100433280bf099a131421280e30cde1be4268887b166a433c8778165069a0d2458f8aba82cb038c04a84d110f62cd443e902d015247e4450887f0fca19b433280bf099a13146498165197e312c5c68c0319b603e44404cbf8b221bdc3718cbf16f605d428d4cbf82f2316c1ee817f17ad05962c8866d0bd219742f6816499271644266866d0bd219742f68c9302cb143c22083ff0b2a05940b48cc7197e1252663c66f0df20d2455d4cbf82f22f5c08c814d1889324e26686650cba324c65f8c4f07961b0a65fc6650cba0f443614c938dd61b8c6758755197e31ce3a481668f4f038c05f86650cda17ac6ff8a7b0936131c268854910f62aa43d34c538f2a1752616c6650cba25a43614ad58bd217b421f8ad4981334cc68d853118212fa61c88304977f0c1437586f70bd637fc2aa88849723349c24f8d1c90b334b442c85270a56302a42ccd190a62303a149cc6318b61bac3718292894312842528d16909710ec4e845878a5a2c6a149c75102631d140b3411b82362fa42c388590a4604c4686884b0a9234242138bbf030605dc0c08c2d19be314c5c88153052646e43e68b410ab12efe0988cc6909704c467d482f8dd61bdc3edc04d00a21542098c131009e324c03a807710b2161c8c38d090bd626942b0860f09463452098c8590b0e1504604884b1a1e046c5f4803b025204842af8fbf05ae1f6c629817302ea2bcc5c88e7719be49cc098882f14551f6e42c85870a8230242918c2d0fb62e440728b1a8fb721642c38541181205142918e431096046c5f4803b02423efc616810b025e1fcc3ed82d70abe461c6848099177e433c85691ad1a15216608d8be910b20b6485a811b17d234440af8c729a23046c5f4885905b233ee604884b198f1bdc37185169097046c5f48177185a314c721884a98e71bac3718d63011609643a9856a90b3161c08d8be9007619b433785e90bde2164026810d038e074c0e88fbf18a630b467d8bbf014605fc0588cdf075a04a41158c73198e054486d824b05e23fba5ecc6eb0df20c7242ccc09185a2164043917690b3161c08d8be9007619bc37c885902e605d40e581cd19be0d2467d83370242255463d48598b0e046c5f4866f0df2314c5ec817f19be0d2442c91e6995b012c829485982362fa401d85eb01da03ac06f8d0b195a2efc42c804b03aa12e468484bd19f642ec68a83371926183c5644bd998a62e4407291e69097051408d8be90306060466f884b17212d9e0af920c96bb04347df49f38cba45b22c3c66d13e634446878c2d0ade1bdc2c3811b17d217a42f7812916ba08ac6398b43152a083c51e4b5d82362fa40948c2d16ba2e4468882731cee05d4629819b233e05446634b5d9a2227cc6878c2d0ade19b437b858702362fa432e86e302fe337c3c3877b168d27ce688811b17d227cc686818302ee06046168cdf18a62e440cd815310950dee2f585ed06f527ce08d850b17d1212e8cf829384e604c613d827918e62534656411b8236331c08a824f049632b45e28c728237212c6858cc7029a27cc604810716ba2e44149811b026203bc78c8cac8527331c2f485ef05da0bd41798c7319be0a4c1154b5d93e6302408380451096342c663814d022a00cc2f485ef01d204c408d82ed05ea31cc5e2918d045632b48d78273078a3352098c107008a342c663814d006617ac2f687e10fce1fb47f88421084a342420d8523026127ce4258d0b16ce2d743f389f3198e053401985e90bde37b46568bd918e630b4084811b05da0bcc186918d0456337c6498d1504e60a4c71f8b91205a3ec25eccb5d0fce2f646634ded998e04545e28c7317b343446164b6781b6038c07480ed177e2e446298099223d2d764258d0b102a2d9c0778b5d195a27146494b679096342c4f98cc7029a00cc37586e31fe201246848b67087610f46868d150eae1d2c0b34b678066212c68589f3198e05347f880491a1221b42f585ed1f0210624f9c421086210945ec8d0c9097045437c86e310960c245e28cad198e0f146168109198e212c1768f8f21f1212e6168109198e05344f9811b15e2201c6f68c53109632b41e180eb03ca) (ReplayFast.packedGroup 6 0xa74183937d236624ac0f980c11215152637b86e3017e00fc37586f90de2322a27cc43f02022b5402680bf007e1be463d84f9009a05843718e350ad5134e24d888485e72e4c2528b9a8553071c43f416582362b5405f803f16d6046c28785eb093637fc0b288590dee1bac2a880bf131e2a320b2c50f0bd637fc37b86eb0aa228fc332866d0b1a17542eb80cb839a1e52063c5eb093637fc62a849f18ae17a42f6843f07fe119c56a8b7b24b21f3451f818916822b545bd80dd006210fc01f85e90bde143c0948c5b084e031c5fb852d0c2e052411f855b04521d0461e84a3049a318a063c121017e2c1a043c0bf023600fc04380c718aa10dc0658a3f15aa0592065c5e90bda10dc1ff84670bd637fc05f86650cda315c263918718b610c43d38c18818f046c2f485ed019610fc56a83ff08ce134c5c980dd012249643e48b35018e1f343f290950326040405f8549181601340ac8a8d17d60aa40fd8cfd079a3324671814d05e604722a4d0df185d134e2f485ed087e0ffc181c5eb047b136c6ff416580a21bac37b86f90de21b8c63d81210a36274464540cb817e046c332866d0dee17a42f585ed0dc6032c22183ff047a37fc1288165098d08f608d80cb017e19b433284c50bd217b422183ff0cde1be42f786e31522094480b8a9b17d64df40bc8bbd18ee3e4c671834914f9032e05f8251019602fc332866d0dee19bc37c85e90bd608f42628d2117d60c0c0bd8a6b08ce02ec0bc8bbd0b1a30bc67183490a92134c5978ac906b228d22a4cb2d14660d6455e44d3806610cc07180430c52134c5c4887b0286053c59a8c0b1a3242940c981b110fe3472181c0bf047a2fac3368665098a032c0718043007e17a42f68b9301222ae41ff8a6b00ee022c2208d19029e05f463d8c2f0b1604142d290d9142e1f9c13987cf014d08f6332866d0dee17a42f585ed0dc637fc21b84c707fe05968c390f6819702fc332866d0dee17a42f585ed0dc6345c6ff843714f6131c1ff91870a92119c606825117da455c8738b950fce1f3c92c4087817e046c0b28303010e032c11e825182e605dc54d423d810e032c2008bed0cda199405f84c50df217ac2f786e3047a45bc5148ccb178a31e418482f5151d08f6332865d0d81032e33286f70bd217b4371843f147e04041ff84670196496484a87cd0f92064c3f28b351ca608f4128851b02c207ec15487d7079e4caa3ebcca917ce330c5e281d918dd0aa637586650551094606585e90bda10fc1ff846724b21f2459a8e53212a1bac332825105530e041ca8f6284a308f406585e90bda10fc1ff8467212a064c080825102ba328c66183cf03f509462878a49019617a42f6843f07fe119c92c902d0f9a03740188043007e17bc12890191ac604a411489010f7a0a940a38c0e84a3010c05f8075047e1ef41528147181e0434579423d819617a42f6843f07fe119c92c87c9166a394c3e687e5212a064c81680dd0062010c05f85eb0bde0aa4153825111e208f412a823f19ae320c15281d91a5e143c5f9425195aa040451f842904a21ef40a087d7022a05340fd818f079a330a3ebcad5007e1f5c0268c7b021a2f7418a8be68faf2b5401f87d70a1e048463d804f193205245fe47d797a6051c5f040cb95aa2e7c0658b8501c22b5401f8b790fba2ddc0d491f90fb21f943f887d68fbb09440708429008602fc0268c7b020a04345ba9033029a2e1a156c8210fb9032e56a8b9f017e00fc5bc80950616032c03080c50fb21f943f887d716ee013463d810d170e05345ba40cb95aa28fc5cc8101007e032c4e28b830c1e0ab45c783cf11020f3c5bc830b012a02fc37586f70df21bc42f586e316ee1ff45cd81cd122a402c0ae8c8a8ffb15bc29887fc81972b5405f803f16f20c2c04a80cb0fb21f943f887d716ee013463d8105021a04645ba430b820206bc0d48b8f154e2dda043c401010e0374070830b15aa1aec5c240878bd217b422183ff08ce100404387cd0fb249641858ad50d762e1424580c7012a2de2245c2a716ae2e0a185c5e90bda110c1ff80bf0915021e2f485ed08860ffc2338401017e199433680870326425418581930fe21f94375866515aa2de43eb8b77038a071c3cd8b8f0f162e6a3ebd0e702162dd48628b20810f100405f80870122025458f8ad516f1021e05f8401157e287c2f485ed08860ffc23386eb0bd6031c3ee87d7107240b40548b1f02022b545c28be503f6021c4d1864697cb0eac15f892904862e0a590c50f172d2c7e2f485ed08860ffc245c6650cda0c2e2628b95091619b433786f90bd217bc3719017177a05e40b9937d06152afe2f485ed08860ffc332866d0cde1be42f786e30d762a4454d9017177a05e40b984c5051a0c2e1a4830b19ce2fb453e8c78943f17a42f6844307fe2d5c50f8c97054e0ab46588d0104be0f3c5488abb8cda197424a80f9202e0b4250fcb5715aa1aec50f803117060a9c5c24a1f943e04045ab87e500863214644824f054a3264287816117ba07ec0ec87e3231a319250fc10100860a9c35d8ca30fca17b42f4844307fe19bc2f78245054a32cc287816117be07ec0ec8fdd26fa319a152c42705490c0e2f485ed18ae10fc56a83ff16f6119c018809101ba02a43e687c9166a031c1818b5718820a9c35d8c428607010c63184290606316c2878bd7188a)) (q (ReplayFast.packedGroup 6 0x12861e18a56863b021c08d86eb0dee1be42f586e312b22b5428d84a10fba1f8c07580e516e62e1412889c510fe0c723f1c0870a92256437b86e30a36049c09084a1208622042f6811b007e01342f4843f07fe119c37b86e30a362b5404386eb0bd631ec07b8251011a216411f88850fc60b62442c5e903262f6418684f92496012461782a317252206026811b02422b5401f86eb0dee17ac63d825110ff3ecc3f1c6190a951f7608d89590dee1b8c28d8121007e12840268ad5017e31ea250c11b12b210fc37b86e30a36410c2f485ed07fe2b5401f866f0bde1f7405f84a10456231458790b08943021c06f85eb023610fc8c98a7b10b21fc48ca8ad509f212845cf8b9716ee2e4c5bf852d049a1f0a250c11b15aa13e404380df0bd217b421f83ff08ce49643e684a10f811f764ac86f70dc6146c09081272086021c08d8ad5087e17ac8c98a7b10b221fc01f85e90fc61f744628c7a8fc7021c07280310bd6046c21f919314f646542f485ed07fe119c56a803f0bde012c07b802d011a023c11f87e290ff2e5c5bb8b930a5a2de4063c195018d21ee07580e517091f8e3f887e290b3292468c84351a411fc60a98145181d1f8e7f887bd101640b40f380a916ee06545bc47dd89f246545e88bc717562dcc5d18bc1086a054c12680e50faf14b43e147cf8092011c64a4629811601d4149454982a6054466744f9806a00c45bf44a1847e358c480445b81da472a197c49f19990c1e019803517b50c06332866d21da03440ea84c0854b34bc8e88d20852700fc37b85e90cba17b437183ff0a36116c0908fbe82cb305c2148c0a818f042c5e74087810e046c0638ba702ca2b5451f82930a1e0622149c16505262b545bd80310bd217b421f83ff08ce28fc62e86f70bd61b8c35d8c4301ce0c1c1978c5b0a3630648db87cd0fa6228c8ff8595189615bc62f84b91bfe31540248301187a09241528c4486030c048c6432f95aa10fc35d830716f6310c07385e90bda0ffc233850f17ae31140a680af0f9a1f9408e82ed231a45ca183c5e90bde09cc9be858e82cb012c33685e90cba17b44ac8443185a05941ff8d290ad2142424a80f122310aa63a3816682cb110c5b68c2c826324b47df40c7823600fc063850f088234a4098830702c9094625b8dfe82cb2564098c5090a1e29ac22086650cda19742f58131185a0aa424a856101f229ec26284c10132072c06841318a12143c53584410d762b5408086eb0dee19bc37c85e90cba17ac37181311fda191c41984db047e0c2414d87cf1bfe09440b2855484a3070c06b41318882040469481610cba473488c40c78236031c09885ed0bd2110c1ff86f70dc628fc28d815d02021bac2f587550c8e136c03a8a8d167607cc06b4131888604c2063c0c712b104c633686f70bd219742f686e307fe43dc2d18130818f046c197843f0dee1b8c51f851b02ba17a42f683ff0202313401f86650cba17ac26d86bf1bfe031c02584f9202246441288b6910b22c62197c03f0cca1bdc32e86e3094210fc51f832f0a3605742a480c700961afc8088b691e31152625086f7147e1b8c197851b0bd6126c6ff8549178217ac546882f134a10144c74549887e040424d85e90bda0ffc37b8a3f0dc6146c0ae8d290bd637fc37586650cba012c88c854904a21e4c3144549820207cc501432f894210fc69485e90bda0ffc56a8101093600fc33785ef0a1e058418386bb0a9207ec7ee89290fc64df4197808d047e035c3e7cba116e62ecc5d88bab029a076417a80e7210a246a197c075009a012c2518ba317422dcc5d98bad17622eac3a0814305ea092c0ff8277065d1526250803f087e34a42878101060e05840c985490e3601340258ba321a62e822a4c4a1087e34a42a4430782c2040437586650cba1b8c35f830703f61d4c2a4c5491fd90c1e0b0901107a20c1a2a4c607060a07cc45844f98dd61bdc025901103f6072c0e185548943126c250895905531104616865d0a12143c535866d092a03e40b0803f0dd61994154871b0f263e34026804b177e2f32250c6eb0dc612844ac875518591286221895882cb072c06b413182e61252063cbd1189a04c45e340878236021c0b280c684a31bac33286f703f6071c0e6903709f1059608d80bf02ca094425044f98aa2314a250c5eb093637fc2508b91017e1bdc2f485ed0dc613e428d85a30b3a05ec1ff8b5f038e15242eb455b8dd619941e787948a9317ac24d8dff0dee1bac2a8882f017e00fc09d8c7a89f317ac24d8dff09420aa45c843259a56127c69042a98dee19742f485ed08820ffc3368509092a1be42c682a9022603e40b0803f0dd619942f7845b005a01d419284f903f64d243ea44f982c207342e8921e864b17a42f585d50bb615840f9864715761b120b2c11b147e05946be86f7147e1b8c28d84f9087e126c0b085eb1bfe1bac19285a9177e155471e856a864b1bdc51f86e30a3613e421f85e90bda0ffc56a803f0a920c940c780750bd217bc2ad822906ee089a2adc6f70dc6146c080816103f6064c2ad81cd1826434c5f8455b8df21b8c18486eb00ea1994337834b0ab6474c47986bb0ea61e54314c8b10609156e37192a914710c9602786eb0df2156c192430780ea1be42f485ef0dc60c1c1148617a366252a2adc6650cde1be42f4865d0bde1b8c1e683cf2656) (ReplayFast.packedGroup 6 0x4814578880703d2147c0f08185077e329a043c5e90bde08fc124822918fd007604380ab029600cc00e811b013614242878a6b08ce03c456a887b015e08f40f68807101205945c2896d172508f6078811b01361424287830314d507b604380ab0296046c0788ad5003a21ec0f7808703c200748b840af810e046c0788ad5003a21ec055814b03c207b405780870236026c2878509003a21ec055814b14d6119c5788165023a2e1c17682f5231a2dfa0f6c0870236026c287850901e22b5400e887b0156052c535846703c22e7c593921b02cb40b457883bc81e3007444840ab803a046c04d85090a1e29ac2338441010e17ac5ef80eb015637fc8c389d109362fc45e981a1028a2f8426d83c317da07b468984ce8157046c04d85090a1e29ac2338087003a2f7c0758beb01562fb421284d91106203c32e866d092a05940f48bd5032e06645d08be701e2026418041658236026c2878087003a0f245ef40ab8236026c2878ad5010e14240f08188803b046c04d85090a1e29ac336865d0156125435d816517e608f45f5801d04a62f8200ec08702ca046c04d850f17c205440558b7501ca00c432e850914d619b424a86bb17e6119c00e87cd246e2f520b2c11b01361974284850f14d619b405584950d76021c37c85eb0dc6059407280df173e2dcc12889c517262e0c5e28309170e183c5bf82f51531059608d809b02ca021c0a5902d100e07bc0f38193063a14242878a6b08ce1f4c45185950ada165c37586650b0e1e7c3d1830502ce4cec3c945878236026c32e85090a1e29ac33680ab09b6125211ec11b01361974284850f14d619b405583030929059632e811b013614242878a6b0cda02ac24a85eb0f4e18a40b2823d172505963d386290b0e021c0a5811b0136110432e85090a1e29ac33680ab092a1aec233830724b202a4002800b20661f44919816513a230ba0b2c5eb02ca09445d147d18136046c2f587d104a230ba3e8cbc1230e2f323d3c11b01361974284850f14d619b405584950d76119c0438b9f060e30ea314c049010e052c019811b013614242878a6b0156119c21485870f7a40cc578800b023a02a417691b516fe07645c345878156094c5c3811b01361974284850f14d619b405584950d76119c043906704e625344e28900863b046c04d865d0a12143c535866d0156125435d8467010e2fbc5cc8d35063a052c0728d1b009210a42c380a920ce002c13989c52066253448045878236026c284865d0a1e29ac33680ab092a1aec69a831d1a36021c5cc80e517de052c01987cd003a094c668431d8236026c28480ab173219742878a6b0cda125423384410bd637fc128918713a2126c5e58d33182206dc84a430781ca48148429236815703ec2f785e9051a046c56a809b0a1e1104043803f0dee1be405580ed08b62fb463c8c31009602644e292051f7e325c66587e902260bd40ad808d04be43c469540ab82362b5404d85090a1e29ac233808703c20c745f68bd5060e2e840cb80ab0fbe2cd4441880503ce01a426887a7093e2faa055c087032e046c04d850f0bd602ac8528a4f17d50c1e2f785e9051a046c04d850f063a2f6c56a8bed060e142453584670882021c01f86f70df2012c04c89c51f7e2f745f08113008e09040a889d117d61094887431d81f6046c043803f063a012c04c8fbf020a442c884431d8bde17a4146811b15aa021c18e85870c521f445fa85ef0bd20a3408d809b0a1e03ec01f844118462b5461886f90dc60c24332866d0bd6056c4e8808d098a097c12b8c1f185e30ec24f91c68fa304240cb91088c53021c0a5811b013611045d98ba517862eac5d1824b13a22f040248425065d161e043812b0c510c76043814b009a01442c3831d0c53041c8848ad715b90c7608d809b0a12143c5358467010e302c5d18bf5084a0c722c3c08708b62f0c606819d222515262128ff089f310a47f843b999960ee4673409b8236026c54889ce891717a42f78cbb051a24021deca4301510cbe0849032863b065c19742bd809a2d72149c709115d02ae0cb90ce8137021c08d803f0dee17a42f686e3063a110c1ff851b2086049c233918d01362b5405c86290526128c7ca804d0096010402787410fe2116c0558d2318fa34645e38c99084a00d424f90a2815723846188d170b0e303204dc31d0dee17b408d85e90dc6146c22183ff010e19b432e84950d7602ac04d8cb302a6046c221865d0bd217b41ff866d092a1aec043887b0242119c0f0803f0bde4734016808f015240b4057c807015d026e0558087063a046c221865d0bd217b41ff866d092a1aec43d86f70dc6146c0908467007e17bc04d804d005a023c054902d100e152435d81e1015f45c40f7409b82360c7422185e90bda0ffc37b9043231a19743368495077a02ac04386bb10f613e423385eb23261fc453d82bd18fa09dc05787d11072026a1dec6bb1422092463442bda32a0ef413b8bfb057a31da1ded195111e109c60590bd185d02ae043831d0236110c32e85e90bda0ffc33684950d7621ec37b9043231a13e4371851b0bd62e5c5c28b7f02a60924055919316ee29ec0228b93057b109c3eb40ab8d762e148c68b7f0492021c0a9887b09f201343ee8b7315da122c5c683bd04ea07bc05582bc8fbb021c0a9811b0d762e1443d85eb04a22e4c0248427170e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dcc25d80d680a7005c5c98b7700c2014c2918b75020e439c3f087ed025e06b45bc4053803a0fac37586f70df21bc42f586e3192210ec28e401796ee1bac37b8401002e2dd408380530b52155404d853116f206b44fa409b8a6216a400e83df0802004c5bd86eb0cca1bdc37c86e3032602ac1798b7303921e6c0df84d30609014e00b8b7700262dec5cd805316e6072c04d8b9501de2e14057801d07d61bdc37181610a3902be5ba810700262dec03180db03f60eac1e88bc5170e46cc87c409b9736004c5bd805316e6072c06d922880a7005c5ba801d07be2ddc03280e301c22e545c286bb173e014c04d80af0bea2dfc145818e815f00741f888670fd6439a04dc01316f6038c5ca80e1170a2dd4030817d16f22e3418590c105da0bdc8da8b7e80a7038c5ca80e1170a1aec5cf801316f62dd4083801d07be018403283eb0dee1b8c297851f0b222de4185809521ce43d43f087e70ff2218c0b683f10be611e200bcb77002e14c45cd805316e6038404d40538a46004c5bd815d01b619b437b805303962e540bb81fb01de16345c2855b0bb1005e00b8b9501de026e78c8b84802f004c5bd803b003a0f7c5bb806100ca026c5b980e1170a1aec5cf8b7902160c2c09787f30fee2184449840b0c1e2e0c027825718f6005c2ac8b968137004c5bd801d07be2ddc06d8b790216026c055849b02ee00741f5866d0dee19743718497116a145a04dcb79032606b49148b9a80a705bc5c9801d07d619b4298852d17362e5c25c84450a164782009c0131e32026a009c0af01ca026c06f8b73138a2e0c8d586bb173e05bc5c9860f0096007437586f70cde1be42f485eb16f2004c01d815700a62e341a48ac9066e2e3c0e78fb30c32152c5cd87730336096c50485f516fd014e05780e50136037c5b989c5170646ac35d8b9f02de2e4c307801d0bd217ac1458b7f0bea014c0e783cb1412078c57f405396f21bac332866f0df217a42f58b8f069606645648a0903a21e6c5f48a70802703940578b790136037c5b989c5170646ac35d8b9f02de2e4c307804b01b600742f485eb020a0a2c5bf85f5002626fc1088fbf171e066409c8a08802702bc072809b01be2dcc4e28b8316fe07fc00e91ab0d762e7c2fa8b75021205bc5c9860f07be014c03280370bd217ac047811b171e066400987af141221c43ff81d12192102c0b685ab1735046e00e86bb173e2dfc2fa8b750df217a437181cf0c322e6c5c3830903360bd44f0410583c2061a057c09b01da036c00e83eb0bd217bc01c828d015e116c7b98c790132339c6188105057a08445f68d0105ee0eb40cc8faa820b03b40578c0d013600742f785e9051a31e40f685f51a56116c025803901323efc1f58f7319ce036c37b86f91862044c0ca81050fda2014096811b1a0104b612f809900721bac37b85eb0bda034418081d524823e540af854e820b02bc22d804b007202647df810500c204b20f6c0af01da026c22d89c5192e00741f58f7319ce17bc2f4828d18f201840318ccb07720bc48f18813108a0cb2057c5ef013617ac8b780df015e08f45e381ed1782007404d86bb17a217bc2f4828d175617d437585eb0dc62eb430782510ea22d8a128c6bb0e8a2f4211ec09b1e32111400e80df015e07b45e083df01361aec5e885ef0bd20a345d585f50072019406d804d02b6023412b8bad0c1e08f443283f0847b07fc0318821046902ae0308065015507b604d8f190136007421c81ed07d61bdc37189d1030214720f6c01d07d61bdc3718f1913a2145a0b7c4b702d502be04c80db015e03520b5c5eb0bda27e2057c0af009600e404c8fbf020a026c35d85ef0bd20a3406d86eb0cca126c25c84b702d605bc60b82110f361e2c683416f8bde026c2f4828d013202bc24d84b9096e036c0b789c5003a1bac332866f0df217ac60f8c1d17ea30bc86481ff0422183c437879b069630a45648821060a0e44848416f8bde026c2f4828d0d76026402580391f7e0414057849b097212dc0b586f90dc61bac37b81bf138a036c0f6821102de0342108c1cf01a107b600e86f70df217a42f5811317f62a0c0c085f523462d2a0b7c099009600e47df84b903c204e40ed416b8df21b8c37586f7037e026c4e2805301b6007401b866f0bd217ac64e8c81186e304c68e8d3703fe442c1ef85f50c1e43245048b4b10d6073c3d5834b02d62b42057c0af032606540d090b7097230da057c09b0132012c01c8fbf0dee1be4095811302fe17bc2f4828d020a060405789c500c2019406d801d01aa126c25c84b702de327464a83df0a6202ae055812e82df0414030812d0136019403187f50fde1fcc3f688170ff6218440281ed047a347463b8ce30ade07fc0f4816f06a20d3c108423d803a0f7c20390c90a621aec69b41ed803a30dc90b8c2e82cb0f7c203411b875a07a2057c0db186a065405780d481e3207c09640af82560184032801d093612e425b8c091a3604bc1ef80ab8fe62184203409b81d603b437b86f9160221ec658804b013200e47df809b025602ac65a8181022502ae0758b0110f603b4658809b0156012c01c80991f7e04140308c21015e126c25c84b7196e32bc2b785310b7e04ba057c87b1602036c87540ab8326068485b84b9196d026e025803901323efc00e83eb0dee1b8c5698bff022a462c6108cb70336) (q (ReplayFast.packedGroup 6 0x1314193859306dd0c9e22889a50cea113c489893b072a235447a8fc5109e13bc48b857b06e625540b38fc9064e4b4c97943279296059c489807300e2012c02681fb12ce20a41938dd686df0dbc4da44518e76188a1ffc6d500410dbe38a877e823f196c33084c4804326f408f92110bba13dc6dc802113420dcc1b7816686e7014402685610e6215421b7c79d1fbe26d2010c02100ee17c41ff836f0ac2059c3ce845113690dbe27b8051009a403c36f8550844f068c0cf8da2823f176c4de811f1226089c3cf87a1136a4ccc4d64227937a01cc038801f00ea01dc4b3898708d226d41b9836f1fbe116c49282271296409c1078eea88d30144027804b009a1e744d686f30a9a269449d898f0182379222dc07300e2014400f804b00ea01dc1b9836f1fbe2494113894b204e083c774849f1b9d10e622183fd0c8d10667f3882709b61a2422a86a90bda17ac00e924107d61314944915f2375101e00c8fe7104e097c26d86a908aa24642608b2301ea10f47ca86e30dee1bac2518565123a153a200cfe7104e097c26d86890d521154830848f01f60fac00e8fbd05a10c2638e83088793054c0f343bf85b60efa1e1c2791f610efe39f907a877b0654097432d829a0bd419643b987be108c1f843b3885600dc07681510f79034e25b80d2875b1ccc3ab437d8c220ecc2534369863641ac18f432f8e1e146a150c15105410c2e21584331e910be6398870f0e6909f61aa826505aa083c384867d11d623a44718117055e20f47c38f6b04fa4d8417c82fd067e10bc127814d065d0bde45888b884a30524097412d8032023412f875280f3006425e8752807f1a1431c8604807300dc238842b1fc1006600c812d12c9006601c87a3003227c40b3403b8e0e0d5c97d4019929204b44b2801900721e8c4d44039807626c200cc12d007600e401f80c900f2274c49f89c312de20fc00c868b124e166c1d1895680f74494107892e80f304b401d807b00f240a4945801920aa1a2c1bf81fb105904b6956812c8077169401d86870b4a4cc201dc715007504b64dc8039807204b412887a1133e24e40b3868722a64b0c1be83691292248c2cd895284a3094401cc03913610946937896482630df48a9403d88e63bda01cc0390ede27c4098403985ee094401c83ad127100e63b78039007a1a2c00c830b06e222a21d6c94912461a843b08263133e0dee1b0867f0bc2083c1d68f6b0772413c47582af06f622b21dcc46908ea266c32c43ad86c219fc45588b3114e227441588e9050211b4827437b88d60a0219bc6a50ced0bde17b876f00321a244bb430b8f3a0c2a18ec39120d90c2e3b7877086071c147db43018c661d4217bc76f02610bce2d68fb6851b01147d6407f84ca0d4419c403b80f600ec01f807f0a3244cc28f4251807a00fc38c86850c1508f62f08fe8842319fc7e341ff836206a471941ed9b9206b46c941e38df6147a0eace75211638a20dfc1511c09063e387875082db236c1aa8b8082d71cfc38e82db1e0104c60b3879d136104b6389868c823f047c2da85bd1309047e48785b11221046e92c849f205d044e21b931e815f01f452f838514b101f61c9838d14a5014e28185110df9005e009801d07d61bdc371801700a62fdc0bd81730a3d014e00b801301b600741f5866d0cde1be42f4865d0bde1b8c0298173030205fc60c8c5d0f0e312c1a480af051a01f462b848f01c611bc5d388a1156e2c5419b89e3025a313a03ec013002e014c0b985ef0bd202bc1468c1902fe312c32e86e303021e1c62e801d07d61aec4f1807d174e2aa404a81130ef617a42f585ef16ca45bc5094113802601841bd816b0966148c8668c5e80fb17bc2f4828d003a0fac0b986bb13c61be4337817f0692312c32e86e303021e1c2f589c500fa05bc509811f15922a841ab8b64815f005c029801302e6310c0708ba7024201f2029c01700261bdc37c811300fa02bc5d380e100a5041600e83eb0dee1b8c28f40af8dee005c00e83eb0dc605ec28f409b803a0fac37b86e30a3901f601c85ef0bda32b200bc013003a0fac37b86e3002e039c03e809b267a310a04dc09b00fa02ae37586bb135501f603e809b802e03a40738f19196101f606d801d07d619b4222807d013622d42d191e08137007478c801701ce03745d8816f195e0f7c5ff8065093612e465b8531080e47bc435847515e232d4873850b17bd01f600b80e70026014e78c8c42802f005c5c9801316f6014c03e918703962dcc0718b9506f610e48c9407d80a6064c00b8b9300a22ddc0098b7b01b6007437586650cda1bdc2f585ef0bda02ac291854f013610ec5ba8419117e1fd440b810516e6131c0708b850d762e7c0578b51079e45bc03e803d17062dfc306827305a102be5cd86eb0cca02ba082cb9b00262dec3758665039202be5828b8e81571bac332866d0df21bc42f585ed0dc60dec20f8c91098e022c6b191b0813717ac00b8b930bda1bac37b854f087610640298051007619bc090813080a7005c5c9805116ee004c5bd8061003a0fac37b85eb0bda1b8c029803b02ee2e645bc85170242461c21d8fbf1736106c047856f035a4c22029c017172617ac2f680531736026c1bd80ab083d026e00b8b9300a62e6c5ba809b16ed02ae25d8b9501c62dca04dc523020e018487387e10fda04bc5bc80db0352) (ReplayFast.packedGroup 6 0x92c1298e02837f053c0df488b829a052c0a18e24910b10ac1f847a780961e9a440c0db1102012c04647f38b3e1fcc0d1819f1b211ff60d687fc9103220444280e901c634e2442cd5b01ba370a440c0e501da037c6a0487f8ade165243dc151028a37aa438c46724b1218e56c859315dd21861ed816103f20232199c14d222a0cca21bc051086e023242cc19d1c3d0b8602782e08087010c6ce43e787ce147a170c2e1005a080481f44f9809213e241ec74105ed04760a69117023920e6344914c8ee31dc454f482d917e424c873482b8876151440fc15b0ad520763b4876b0bb1203e32e866d09251ffe0a88bc88ff74b6c0b647f9889e47723facdbd1ce606a471347f39c3239d40ce8daa8b3f167c0d781990356364a2cfc1d5032e06546cc400d854e00320ffc1ed03fe06540cd8da283db167c0ff81ec8b3f369470981b71cfd09ee2cf8dd11a7a09ec6e540cb81961e4a002c42b00091fc61ca8a5a8e6b012c39a414f829e054c0aa8df2827319b433284c4818b008c09c80d08023053417a80108003011493680c500021eca3f4c0fd087e48f23f1c15316611f7e89091508fbb14b4083888a8faf13c49a641ff832e07fa3e8c9df13ca27544ca89fe8f8b04ac4148195033a36d23b9c773147907d653285ad14cd058e0fa81628f4f03d404645b58b6a281c59f85af16911e863d08d4901da35123d0c0e901ca37da301c60322811e6e3cd87a10f4e0bd470784731c211e9e78f84731e351e8677584731ddd1e6e6a58d7905ea35a23c5c04d009e0c6a3bfc04f04b202323b9c5ad14751dc654a85ad152516d62da8b3313f516d62da92b48b3f167c6e682771a7d15465aa8551148d1d5e01b8035006235923a8c9950c4a1d62324c94111fd18b675b8ea705ea37d2310ce23033a36da20cc5f5085e18b2203c40708324be2191c32305fe0b7a28dc46308ca00b2250c24f0941145e13383910679087e231821e8a0b145c1f5801c86030e8c41f42df85b60c2211bc25d0611047e08f86c283bf169428d8b610b22169428284ff0a361dc40ef8acf06a61d5c4718f87254e2a7c38885fa83bf146c2ce8b490ee61dc43a883010a3616742d28b4d09de13cc37684e90b4616444de8b13159e2bf433f8f5f153e1c1c1ab82d51f6e19243be85a90b5e25041c088e9140e077c16f81f316b61ab40ee80cf019a183411b823b1caa023421e86208ee7146c2d28b608ee31d4428d85050b4616942ce859116c226f45898b490cb23fec8d38afd140e47043db88ed0eae0d741af8a9f0ec34584523475796c2161c5aa80c9253d1d4628d84ef167d1cee21683f08603146c2778b3f0e4a059c395851b09fe1bb4372830116b5146e27f851b2036059a317c2d50479146e2ce85a5169a141427784e90b4616443ce8b3d0e2a2d1c588851b0f6e23ec227903d0e421b948ba878d07021d5452286830ea21cec5ac8b530c5e3e0a3aac37126a51cee2f0873a8ea3178c34c873b8f8a098c53647158b5a2d1a28dcb471ece2c42178d30f0a3509d613a83b705e22852078c34922361be4175870881870b6c85f400d848620743ec80c30016003407841c7838e0b62333c10b0a560ef2311c39121190cee36d833a88234c9c208461183e64d7a0b8c69902e1152e2d487391dc9087648c91bd20c1081e10e820684ab09546a641df89f6077c06786b0882b13848c7409d813a02f2118c2390c6e199a09dd0771f9a096411d84150e7a1ab431187150a962b9c09d815b0c221cd42654205840a0ab4118464b88aa457c07a8a7b098915de3b1932c8a5f07e40fb871a88fb18e435e43658c9615da17ec3650a5d0bce38382f285030bf423e82808a67039c12188b71f61129e39584050d3616ac22984eb0a66129a00cc019150d0af600c82bc8e6b00643b9471b80321c6a10fc019043d168600c85a08e4f00643934575803215d238ac01920391b1e00c86c68e270064880469180321a42384c01920b91b7e00c8fc08d630064850468d80324062170c01905c11a1e00c8ff2897b006425e46778032453a32cc019204118fe00c863e8ca3006464542c380320b0a320c0191eb518a600c90108c3300647e1461180323f3a22bc01908ad183600c8fd28c1700647df46058032239a300c0191f2900b600c802c811b0064046403d8c0200f477d84711df100f623a803c8c0335bc6b6846f1ad517ce2388d508b7f1bbc3aa459f84f209d469d452f8b1614ba2c3c705197115ee00c8445200d15962188d1e864f0124193437b8ebe0dea01dc2d500750de61ab83788ab71d7c32843418e520d02174c38f05d106f61c781bc8a731c6429c45598ec64d52149c67d052501f61ca807c82db09940b6455186aa2a922a7c681146d153622a937488d30d54234449982861262069c0f701a505962118164840b037c102454981ba4cd2092c71d024914be38e8b368a3b1c7432044d38e3a44f21b9c4ef06e5133e0af8758892b0e3c962446d8e064ba20f5c76303d511ae3b1936e88d31c248cd445b95aa1ac210cc59f043100e600c844904be40aa002c47100121f340548005001e00e2228c3ff0c3632421ffc71d0c010c9e0768548816b00641fe84f51fa6115c05a84968043012c028802109860c9c2ec845f26390dbe0cb8da0864f0ffc01085c1137a012c028811f098616a44cc89790d52))) (q (q (ReplayFast.packedGroup 6 0x9ac2d485d90baa064c24d836515d22bbc57d8ad90aca13ac33f8479014a0632135cf371faa16d2130c23d032207ac130826b05ee0b1c1e08edd05721752163cafb144e0d843888a8485731aa43b6835b1f9206343318271013a475415c426b8c261dcc1af82aa84c308f40c881eb169a03c432485d51a623b741e08ae915de2bf457d8ad915c63da427587290eea22647c288d307020b4c81c423d832207ac5a684010c92175476e8d311e6e0f045718ae915de2bf457d82c708a61a7c39484eb0ef21dd444d88991f0a22b4469838104c241220c8c3bb0322177c3cf8862832307ac3a8823d080217547998ec905ee1d04344846711c23cbc271826b15d22b8c0c8867315ee10742028f2a8323138c7ab80bb058a1aec26781908ea3100432443bb847a07ac59e8b4716c20eec7ea85d8877716b457d826b9d920f1c784423d8ef607ac59e8afb16c21c5411e83c1077603c42ea8ebe847b3de41ad40f18d1609ac3b680f083d73de411e8a4f19de07ac1b2cec7078e3c1a0f5cb4d15d22bbc5578afd15f62a14309872909d60b5438388c903d61edc1b2877c847b293c17b823d0ea2275c567475192d62d841c3818d0316029454e812714a62c4452c8a45140609943a8868310a62d4c15792e7007d296605b871b0eb1294e05d9137148a1d445a9496b8f3e2a7c2ef913712d64a6c3a89299148d08f65a68ae915de2abc57e8afb150a218c275872905aa44dc4b5823d10a20c7452d4a4f9ef20d3a524c71516c1290e8748ace869f0d3c51f8aaf06ae2a121a7cacd153a0d3c57d4a3f86a60d7453f4a399b9206d47194a3781ee4bc251ac68b1fa128ce35484db26a128a600e847508de2e524fcc6650cba30b435e40a7803a0fac05d890a810f2e6465a89f9014e021c3e54a258f4628124a4c9491569287e3539168942f39bc92b8ea0942b06bc0da8e20942338546d3819d1ce128265a381691409280e54e9125148918de22484450d81187e35286370c3d132e35484ca93f327e475880e71abd27e607580e51add27c6222927293c7007421784231a410c1e00e8b9b18be2fc461b8d2708e20c1a39ac6210e6a1b0a4f0c6bb0ea5275e3cf8acc93a7012c02884c293a308ec01649cf937a270e3cf8966858b0b14165808c9303260477883c71d6526fe1c3838b13ad26e633086690d8526c63cf8aee935b0e4c55849ab8d124a92414c38326411d767b786228cfb19e4520407b8cfa01ea15dc1f30eb909f6475827d057518860258828864f058480540af9b8e02bc737819d1bcd08e60d88dbe83ff08e418d41ed83da36bc0ce8e1c83db065c0ca8d9c834307fc0f6862103420c9a17fc2ff06ee0c321dec10b0779266e4cd8c61183606cc62844f7847e02320dfc4f71ef5001607480048237109408d414b829606fa255c5b30955105635484148ccf054c33343bd828a0ef2196c24b0659261612090c6837b16cc0de45398ed614e247fc8ff13091c5e354871693530524715437d8d360df208dc0e9023522a621988a8933f398474981ad1e85266e4cd819b034e30aa4cdcd05033230e2057c1a1034a368203ec0af00fa0e3c1c48ab29223012448849858cda199426349778b9e130a4b7cea308523a624b6c5d90bba117c91547738ee6291a4b2c719225923b64768f531b1e11c47a74957967242a45aa4631822618c453d44739ae211cc23a8f1291db23b46c2846f1b1123b623984751e95088611088ec92a70d841aa8ab68a37146c91549499586164c56649239292248c0cd81a11c41252673e8e31035a3b72459c065116524fe24181908563297415848b1a1ce22c472348d594da299c2c98a609167079c92588d5116524e637186f90dee1942497c5090925216634b829c8cb7196c98947c58f8a24bc0cb8858925f36c40ca8d9e9257289c1b08a84892b25e44da8593133104b6275849481f703ec096484d80ee01cc2b5441b909a106c0cb81951b35249e12e8ffc920303cc941482981ea04b23e2ce2d1b8606a473c436f92021f141b7882892473a840ca8e6e9237186c190491788aa3e9248ac4f1268100360a3800c901f123c0c0880e92230114734448f8cba19b4247490b8cba19b424b4043808a010a46ac1e711aa492a480c7c51c41022e04591048f4f097c3d348ffa30e04e214fc65d0cde0a7a479c1e701ca362a445c661208d21ee43d888a91e3099489c48ed8e324442466c8cd06b62bea14ac35d06c22892144c2950511239e330925087d300b430683e891ab10bc2148f468f771eec7d4920485230624148818a916f22dc6fb48b985ea047245bceb905ea3aa2459cf5108463d32021c0490085222e4458de9028e37ca004c475001122c687381d91c6d22be01980350062351a3f9c9ed115e27ea0eac7f303a9078e37381e2915f164c50248a79c12434c72f4809a40a439c70f445da2ca459c186441b9b5a067470d4327834a3642185c4c308ba106a0f3c0ed03ce202440587c1064e0c2a2cfc03701da229a0eac1d50b3e36940da8e12915703b406f8dd4833f06540cf81a11d2921ee0a5887a80130024455800f806e1f043e6847511a2003c7f0486390c62bea455c7cd221922a62128ed6914f10ac52b433384960bd419948a191423b041268ea49143092c1298eae913b013c12b808c912742246ab488f911e381c1268dfc911f) (ReplayFast.packedGroup 6 0x3e8c3ca85a90ad2167431088ff0bae074c1818938860f06145b685611122112437586e30ad2167431088ff0baa19241834303931e26d44d08999060625e23e7c9c50f9d14ce00e803719d6309c4b68b8d18da329c647842d04ee011c29940a7814e4df21d2c5d7074a1752077c01318ae03bc621411b803a0fac2fb8ce7171a2ee408d8ce2854700741f58c4b0bee2e341518c26848330f41208c4092db312c0a98cea92d717a42f7918d06ee4df24abc01d085610b469146c1992e090463c453fa38615aa103c6c10d0a1c7436080c30a7e0c6c39e8206925f00c46ab492382ce268431389a49057199432e86bf25ca1b0a136c6650cba09b23aec07700ea128a262c15b10564834262470982b648343ae41ed883610b421181ed1da909b62a08637103d008e50880231b7606a47124023832e06546ca401b804a006c011826d0e11246e4f48a2502cd1a9632387491e15191e3a387451e09133e70b819d1b5100a60ac802887831b0c36286a50c8d0a5e82084430a31000e00184cf07823aea124c24f04923b7a134c5d72062176a087c29704d20a72014c13f0052043c8a447518ea2059a470c55910a5233e7738ef304ee35fa464c663169d12c635484b10d85203697a81668fb31d1c6b043678c360d9a3e5c56302c51f1e48d83ac8f8701144d4414f820e0a320a5c14b029e1f0a001c15300051ee639f87b88f873aec0a681511bf11ee609e909d10611e9621887c28efb0e9441f477b84ca1d9490147738ee6265223ec68508f916de48389a3011916c62db85b10b5a2b7a2dbc5b715c1154e2a986bc8ef3178c34e857688271cf493d9207082627423bac6bb0eb11dce1c087fa8d1f1ca437442a1900a0a8205ac697016918be1d287d486770cec8f842258d1e0892108c707042108961fe871904490e861d082e320ea18bc39990348ee31ee4895437d880a0df21a0c2d506811ae60eb84b903b5199e35c86668ebb48fc35e46f58b0e2d5235cc6b9253a4a8a374c3910eba211a368c79f155d18fe1fe863e8833188c7b784188d8f0e0c01d40e1a2ba1a24497400d81c2003235ccaaf182a2bf2359c6a913a619dc36486c68cef198433486bc8ccf29bc57e8383159d1966368931c87cf4d0c53d83e68c7b3f2c3bf861c88ff470c87941cf88fe073c767463b850239d40dc8e128c5f1c3c83e827185c619641a540a384e2028a309c6770b1915be75e8dfb05ea3ab22b2c113044210da2a1ca151b6a06ac6d043c3878613dc0d58da284f3039c12782788a4b18f431d808c83eb07d46dd4149829214947664529899618cc6484525829239ec0d78dc4898f1ae43598b1c878706bc27b427984f21f2c1e1430b86161df42a1430b8d52131c2a18633061511fe0e7847e89ef378474a81a91cc513567a08e6d03563a7a254c65f1f3e477a234c63306cd1006399840086cb110c3bf40d385b63e82013c0d3004e105a155c2ab033212a2155ce95034636da0e7c1cf033e388c0d38e18850306b40d98e2883eb39c40d78eb6839f06640ca8e628323065c0ca8d96831703940768d868293052474881971bbd05260cc81a31b6502968f980a5210e064206acde11cc6067476740a59ef2064437480d509aa062c2b28149022a06340c983ab24222d3452182ab0ee20b5438381f5014a3cc47638cef1d1a07a4402880d0fda233c3338e57039e3c941c88b3f0a5214943e3883b05f61d243d240a5948607d413382ab0ee21c1c16a80a506ca1dcc855868108d20a04105820f007e255a234ca430556059c234856f25d911a63b987710c9211a499b895686cb0aac32480bb06ca177a0a4c6e901aa3de40a444d58b6a49dc2dc4149a4221de206ac6e909aa3ccc0a48191031606341d58e8f1d9213dc0c986130ef602cc05c80d48c2742ac2b2c39b03b913de0a982d91cb2065408581e9233a201226ac775029306340c586e9017648447bc81491d1e3cdc76486f505b21fcc0ca8e588293063405b80b103161ba40c8861309aa03540c886e90c263b740c584d503263d540c680b70936054c13983ab024e0b242b28efd1ea6052426f84f689ab0b6449184d48c271ba4908818d01761bd430940d5873603540ee46139292184c1ab8a090c5e13520fac1f514dd1df621e84c28ef7126c26d85651e5d1de63b88a430ef61de21b2c79d06c91dee1ab8a488c5f177c4a4861305aa0e4c1ab862e8ef32cf45608357152516e658b8b3f140e16e459547759ef214123a8ca6f0f3a29b21b2c1670d520d948d046f583220e6c95d46e992da18440c846c1a59a030a34fc3950726295233ec73324c918be5a383411679184e54e8589952a164c54445058b1214141b08ae48b132a7453f8359143114165228355159913564f28a0506ae277a0fed2e3148a2d4c4ca8a9c82932e7407581fc800705242824001a4da00043d987d900061352282c1551c49133e0a881451c9111fe73f81ab1c6511e637486f5063d107607280df1a8510661c88c9e88031c7489d43c1828e38ba1ddc6810cf90d963ac832f8d760f6a163d13f23061b020c8c19105731b8c37b8504832347cc0c841eb8eca18ba0c8c1eb032206346dc922b0cc219a4232847f23aa1b0a0f5c19103d60bda135c79d02cd09861268418847b13c44b6858883d713c4197812714b206320c8c19103d608f41308f311d8e)) (q (ReplayFast.packedGroup 6 0x4e4082815f015e25620b7c01902ce17a42f58b0b0c4e2c32057c07918ba004c00c801d006e0fac4b88237089207f465a877f047e0974668917b1936054402380af19aa3eec1208a1b030e20e487640af80f20074211842b1a3634948c3816f109602bc5e5800d1821090603c8c9b008e32d400e803719aa3eec1398a1b2156061a0fec019128504e603c82b88237012c028813900f200741f5848f00321d746958bd108de0c944ba40ab8032199432e89710d85026e23784d880f3169403c801900e601dc04d856b0b46006403880770156139c349880c8157006403b89f8813701e400c875d00a201342f485eb105e263c49182a480f31974371809b03061e0404d811b0156026c0bb8183030201e40948e768237046c04d865d0dc6060c3c0411b813605dc0fe8f6080f301e404d81830b16142c0948505189625b408d41fd83fa19bc32e809b03060a742f785e926fa00642c586650df21b0c1ed90bf15d6142c15141fd8302026e32e86e303fa328412081fd00f20a7c00c86eb0cca1e4c4ac809b05ed0a7e12081fd003200741f586f70dc625c499e42418cba1b8c12087811ec2090437c866f0cba0c1c14e85ef0bd24df481f801900f21bac3328793053e0c12183c17b03f909060be81fd8cba1b8c1208781048201e40fe80190dd6199437c8793060a2f147d0829fa366059c3ce8a9c8483197480681fd1446090211bc0190f0507f603c86eb0cca19743c9889103fa1afc32e86e30f02006419782f683fb199432e86bf00f2224433286eb0f260c1400c86f90bd2189443c8237053e0f641c0836306e20dd4183879d03f90c1e00c8166853f01e400c86650dd61e4c136d30505ed090603c80190cca1bac3c982f6813707dc166857b013502ae28580aa80f3090403c86bb003209b428589a684db090432e80190cca3c6404d85410e1101e612086650cba01e40bb826d0d7901e632e86e306661e0412083330b160a7c4ac83ab0032199437c897112d24684494843d013625343e78181217e141403c429f8666162c120895900321be44b8809b03020a7c82f91b4853f1be485f829f069e209418340799896004c03c43338482060c4ac826d803225c404d42418482060c6e0824102ee0904285824104da162c7b0866f0cba060414e80190df217a42f7937d11222bac19790bf05472334299426d83060906120865d0dc60a8c3c042418136006437586650dee1be4378865d0dc60ccc0bd826d04810cce7b082a30136006422484a30106022c2d1801907b620ac162c69305ed0a8e00c809b0dd6199437b86f90de21974371826d030a09062d1865113e21b0a03cc957003a0fac2fb896d00f1046e6138cf503360a8a03cc079048207bc405886d09b21b0203cc01d006e01b452b888309b2315a00cd1cd00320b1437586e316da058403c801902362db40b086eb0cba1b8c3c08acb0ea50b165b68019112200e44ac428b99e233441db8cb48237006408d81750209074e33785e90cba0a6c50d8a40830f32d464d82a71795046e0be8018814f007463685f519f1006600c86f920be029c37586e30ea61aec08d80510c8a2db402588ff009a005c020801d07d646d40c3850b0ac2203c1e38051003a17ac4c789a5130e25e4202846f1a2d061e05391b50236006430b411b814e1bac371875304be1aec5b68449003219743c0866503a6061c082815f0e6a0b1431480fb11fe2d142c588cd0235074e37c8fa1217e057c526418796da15a405386eb0dc61d4c5b68449003203ec2858186814f006437586f90dc6074c199828b217e1d4c2f485ef014d0a2e00c828a8667006457c866f0cba074c4488489053a1bac37c85e90bde1b8c3c0875307b64df485f830685172be4375866f0cba1b8c3c0875307b6463414c830683a70a2c00c865d0dc61e045b6917107b6142c2b081d31afa218a0e9c1d316d90c1e2f48a8515f62bd45b78a2683a731740e98cb48517197433286bf00321be48b883db1f4246348d98a84803300741f58019066614a4183833316da057c00c85eb0bda15849a1834d0dd619b42f4865d0dc64cc414584450206139c03c8621099616a46be830285171bac37187530bd617b45b685612686191400c8307066605fc0af87cf0516112412f87a711020f1c514897915d90f1e62e8c7f19a20f1c3ff4645803a108c2158d16878f0f1c66845b1888a00741f5866d23c228dc0388aec860f199432e86bf003200741f58333060e14a60bf890a860f0ccc5b6815f003219749988891088a1bac33286e30c8a1cd41838529092a2bb2294c0191af90cce00c8104860f006465a8b6d0ac231748bd81d3803a17ac2f693431a36108c02480130e8200dc66881511eb900660c186eb0dc6074c4f086eb0cde1be432e86e30ea600644b5818506120a6c2d292ad20aa0dfa00cd1710dd61b8c3a98b6d03a61584222834d0e82199433686f90de219744b58645066615a42ce85a30e6a00642948649060d006638585e90b521754270830300310cce98286eb0dc61d4c5b681d30ac20c14322896b22e211141a687410cca19b437c86f10cba15a42ce85a30e6a0ccc29485b1060d0cce2f485a90baa1384181808c83a71bac37181d30ea50c1e6698c8106662fc20e9d305003a0fac336865d26d206145b688910ac211241a686eb0cca1bc42f486e3060e) (ReplayFast.packedGroup 6 0x1dbc48d879f2026281a18bc7a302ce276c5d786250f3e0be450383a3257d091e48983170b3a13c434882470e1e246a123c913048e15d2178c70f0ace27f417843bd886205543df43b78d5245e21bdc58d0bb505160a290a686eb024c3fe436b888e1dfa19fc25309f10cce259865e864b02743428c0480031a2c00042858e1e1ccc14285b6862f1674343412d8b5e04b217bc9a31f9618a2174c91d05350ac61c182b1105104961b6871d076a1c4448381250c8618a4430428d848609f64a3816684874c14121828d0ba216a413e8741259e0bda13ec7210e820cd4282879d153a1ba43a84243851a090c2e785c50ba21d944dd8b2b16c22d2454f82d506ae20f40f982e916b610445aa85e10cf20c14523826504fa083c968854f22460e0419f87fb0ae21d0c3a386dc85d307cc5b0872305660c1452342b38d36178c22987650d020994478877b118e238c2b8854e851b1d042e8828c84871d042e886ff0e06090c54e828da6e60bda121c7010e06090c7cb8a9684871d9c14141c1a4f6014420941bd8b66114c35180c120fe099c1c7816905d206f442988550a4203ac7da8877100613b415984ab108207041218425028a0a32188c7310e1e13bc0cf41cf855a1522057c4490cee1b22020c1cf015e0102183c25506410c161b89300834b1a2c0d242e18d0a149435e42d79fb205c2162c26306f50af6164836a8573093c4618330803705a47c840018002006a155c00106210a9600084c685470004200429f800228ca14ec00114690a6e000922085130004144428b80021f7a04ec00101390a0e00083be8503000414140538002014a0b5c00102d509e600085f884c30004393424780024262120c001163908e600086b4814300040504237800249c2115c00122b508a600084d28413000483e41fd800244a20e9c0010e9d06be0008902834f000446541a580023e6a0cfc0010df9066e3449158830f10c42ae8b0321cd05be331866b0d7904e615a8a1e82370b6c19041058c8e1a9479a40ef871a26b2067c2e10411032e5be87c48083073c020863b033e3862057c1a70c7502ae05580af0366069c0dd8da4815f02ac1558e7f035e3722055c0ab015e08e473a40af833606946d540ab85563b3a053c6e70b7d003e215800e813f04d43e540998cb2130a043c9a30c7901e683084a880af184c472404183360a0200ec03504c1006626e864a802f10f4228401184960042009c4270fb90006371865d0cda00741f580790002004c082801702ea05cc3c38d7d092e125200bc0790032004c09c884d0a461d7402889e3009a005c0278041003a00dc6088c9b1a3634d412383df0c1e102c43487b3028e3342009c0791afa021c0008057003a0fac336865d020a04a40ba81731cee162c24b8012810f000402b8079003a19743718105025205d40b98e770f0e162c04384750a0a2e32043c079003a0fac336865d003204e4000810502e6125c0ba858b0dc61e1c0948e7703fa09744b88a891456254c4604057827201e402b800102c2006437586650cba27cc35e86bf088a18a417b80cb225d015e0008079003225c465a810519a205d40b98cf1051630d413c8b98801f11c407492352475000600c85eb001e013c028875d0002284c4d24001801e00642f485eb12460064007875d00a2278c026801700e2013c020804b00ee01e400e803707d619b469a8c1717a2046c0a2819d0002126c8f0848b2495000600c875d009a305c0258bd1033a051402780791a6a01444f180170082007402b8b9f09160002007c079003a0fac00782d70c160484082400f8132027c043800f00f204140948d7d0c4a04e400e816f08ea2dec053858b1cee004a053c5ef0bda01e40828121005a35f42d88aed0972033c5bc8b9b033648c204fc00f0c4a256204cc5ef0bda01e4043800f020a048401681291afa18940bf80b10b16004e2f785e904561b8c03c865d0f0e14140539208801f021c09c8079003a17bc2f68105001e318c0098121025200b40478099173e11d405487cd0fa640b442d88a3100e027c009801902ce165c3d181ee813f0074034814507da305c1ef884b1a4102662f785ed013200b2007c019027201e4082800f16ce021c2f785ed12e208dc97289f322e21a4c2e08863060a0cbc1b18121069a2bb401680cf0fe600640b3894911aa1c843508857062d003e09c8079020a057c0438019003a19bc32e85ef0bda027c6318c5712e208dc22481fd0efe10ac23780ef047e09746208c45187a011c090802d011e02ac5bd858f0536003c50e832b145902ae0bf80b10f0a28aa04fc079020a00741f585eb0bde17b400980ab235e34ac2378121025200b40478099173e441c85783df10fa3484268843b013d026603c865d0dc605fc0588787048233e2043c13900f2006400e803707d63174009810502be02bc69a842f010e119c247890b088a2d9c07e8523011a30d411f8099182201140a28fa7077902662918079003a150442582bd1a66346c04c91ef094a2f2a043c019027201e4082818716ce11140af80af1a6a17bc2f68121025200b4047829d0452020c97880870c5227cc162408780f217a42f781d3045609cc8bd808683a701e400e83eb03a508a603c801d07d617a42f782290af6074e55181d2853b01e432e86e302fe02c43c38cf10483162c282418780f2)))) (q (q (q (ReplayFast.packedGroup 6 0x8944004373827a17221b4c7af237d0d0e2d7936c860713d4175819e85ef1ccc04b870f128e0ba48a5890706d1095e19a807d13ba095a170c07d137e095e03e89d913d5021e33e8887072e0bdc04383d904ae0b843ba40878e66040404342f7a0e20e5c171834b068a0f4446442ef859e06d2170c15b043d0b5e1aa86e8803f007c17b4285803e0a12092c01f02490b0e00f82e081e3007c07842bd803e18fa138c01f04e10ac600f852480af007c02b40a5803e0292140c01f0a3503ee00f80fa84c3007c1f44225803e14ba05ac01f0169087e00f857a8417007c9244039803e00e20dac01f0e35063e00f821e8273007c1304131803e15d208fc01f0e25046e00f86de822f007c35840c9803e12f2060c01f1fe9023600f82c280ef007c3204075803e18a2039c01f0c3101c600f845680a3007c306404f803e1812016c01f0059013600f808c804306d4711401f8182263c00f8021133216b4275807500a2269434c85e30e5201cc38589b5009a19f402789550f16252c1cd87071fae091a010c021245a01c403b845f08b2139a060c37300eb0ac49378073a60a01ca028c051066d01ce00f89c31369013e399804e803f007c4de8557019201cc060807481931cdc20940758d5626942f19305136a00844c7872b00ea1b547268979048e47042d7889b1132045c0648139050103264c784eb136a1d8c2b689a106061c1427e834d11a6082c16982ef217e252a060c5570c4a1d14060816680eb1aac4d2872b099a01c403b84e7130e114c2d5837d0c4a046a00fc01f137a01ce010807100ee01d403984e680eb36e44cc4073a392266200fc131137a008400f9305136a0a04233807100ee139c0398075177612bc0c79026803f047c4bc807300e201d403b90270b4601cc00f83fd019212547bb8129044a3f7405d867523bd047e08f838a8263008415e834305ae04c41c3838ba60a25fa1c3c6ab004213342d389c9094e1b544c44131870e1a4c09843879612169c4c942d785ae0e1c1b9898e870f12544c7839d20610b5e01084cd05ae1aac4c384a713490d0e26680511306169c40684db06e60cdc4d2898d094e265a15ec9bd0042119c038807709ce4c1415883730be215b43968bbb0b520c0c9569055009e0d3a158c80d136a0a069568494831f1da403880750d4e20fc01f9223073a0a0416841398e5a30fa098c071004201dc273811f8d1240344da411b8d563e2449180c18e5a063a025c1f3048d008601080c102360af495c805100960d0c354931d023e19d4098838702720e2c7fd82b0871724241c58ffb12190e1e0388075084e3c84168413192aa04c409c8391070e24c421e89088687263449a838b072a0e444b0890f084e254215ec02125720af216bc6d512f10af608d80c100420af409cc48f009601444c6931d128a117c4ce86d5130619fc33a844b13a616a4354875f066e11f42088139138e1a743828373132e1cac7db84eb1ed20d3444d8899115a234c13382d30686256a15ec11b0182261c35489d30b52122c3cf8051066e1144025931d08be014419b837305ae2662158c395071a24c2060c11b0042030495c82b112e6270c158c43d048d030601092b9139e1dbc40692b900a20cdc15e89a5127603043af8051009626f449285bd072a05c434082631bb6377447c849d243104c61c9838f1289008608d802102620e7424a401b8b26006a09cc5e10bc62702098c0210d56046c098839d134a259c49d84a10d4e11f44d0869b0e5a0d4c946804f048e252c060859b05aa249409c82b08043046c24489bd0f3e259c49d82bd124a1a04251839b12aa0e0401085910e66013c01d894a89471e7c4b3804d0cf90af68d0866b0d160af2247c76f10190af69a382c906e24cfc14c88c5057a07cc0bd802082374c144da404f809e013408d41318262261a228c04b00a24c7422586d50d5225f44af85e30d3205c48d088f51266156c48f42d78cfe0b5c4b18991234205c449b892111f210ee131877885af3da439487b711f61e340b886a1127904c6228848f009601444e986a9023e4c7422f813109461b5419b8381087625dc4d289bd133226d44bc82d7131d128e0258051263a117c04c86390daa274c2e6839d12ce26d41818353094341544aa413180e201d4385813105a1123e982848f136a12560b387a312cd123e1ce880c89171e24244d30510191146028804b0b52130c4c3443d83e64baa21dc3730bb1109e025804d03e60e640eb441389de1f6a208c051009e26344e686ad20a104ee277813a88031c5c53d85a31071088e350822287db0ffc0cf43df8ae60cf2075c0eb09410f1e74a83cd1cfd0efe74b8e650352378a1dac0f903f50c5e7438e450352374a123d305048e27fc18b8c59245d091e12389e5062e281c4ed8391140a244c2f8879f13d23d7c917870f076a189429783050fa10c5e50283bf0b460c5c4ff8679255a27a439c86a70ed2276c1e389df04520a0c278935b26e10f1e2d185e1048e27948f6859b10a6275494289ef0ab236e44fd43bf940a0c5c4ff8679048e279495689e906a61d944f689db0706099c1df89df23da00ec42985910fe6246c48a870f229627bc93f8a00877f1c143b48229050613c44fa89fb0a963eda18bd2ad077d091e7bf8247265e2812123d1f513be091c4ea92b313d20c5c4ff83bf93d2) (ReplayFast.packedGroup 6 0x360768431000a3004679852b0fc5002e0058ce90bc21794024873a801701242f285e107e200346728445005631240b08101009a08fc0058be3085e108c02d8cf719c2206c3278813197a011c635402b80ce002c5f1800521a63002006c0490bca1784442400b997a002c62485e50bc201240068cf7085e0fbc0af80370bc6094c0648ca5005633942228103043e227412d8c8d18d61d1c4c2862b117a208a005c5e10bca01240068cf7085e0fbc0b98b8b08ea002a006c0490bca178400683f081930014600804500aa03aa015c47108de2e2c0c08cee801b057c2f385e100d60194215842319ca33840648ca5001a312402d81011036193c4098c6b042609dc156400d800a30040308449001a2edc07b8cbd015a2064150400d82be03246528449000a3004015877f197a0034646402b8bce178c07e8b8b0056323415381cf046500ae27085fd00560d9a056c5e70bc6057c3bf8235191901260028c0100923124033885d0fda05146124067800a3004030c1951849016e2f1842d085610bc2118ce919ca33dc670816102020dac3278c8d130a31aa024c8670fd60014600804921ce2f8a024c85d006e00460028c01008a179c2f2817317163094049810b0f5100260028c01008a179c2f281cb184a2edc0858008801705dc6774009812a1ea2002c005191a016c67485e70bc632f412282351036217c005800919b9002e65e8005191a09142f385e3046a206c409801117c6011c63580d300b633a441188bd021a33dc578902d00aa180c1f2827300563e2c23380bb02322e2c00580ac808f179c2f082f50429004602d8ce9197a179c2f18005191a091411a8823117a043467b8819100a206c8168b7102ae004466e84430a0e14541558cd9009231240b98c25171600c4023825f04ba32947fc8c6a808f179c2f18005191a091411a8821008e016c674804d0d1a036c1de8ce4809301541d88b9d03de329406d801784be0302008c5e70bc6001464682351036217c02d8ce9001317942f0873a800b016c6748b710bca178c2f08313063232f400881570472337421683f110ca217442f88a510d2201c0868cf7000a0ffc0cf84ef0536005c0c98ce10816149c67981c703a231245db80df0791001602d8ce9197a17842f2831306322dc4008823919ba10b41f88865114a043467b885f100e055c18a8cd900aa31ac125800518920ec400480db00c20792004c2590c020dac6708ce500920eca002c05502ee05cc6778b8b0012001406d836b19c9004618a8cd9197a016c674805517c6034c03388451176004466e810d19ee0964221931918d60bd419683af07623294624815901fe0132086c5e30bc21d2c12984350c55004602d83130632034c5f18033197a33a45b885e70bca17841f5842d07e2219442e8867102e1fac0088c6b04020c3422e8719033e1d6c0288017011e338402487a902123092033caf117c633a41ee8c2480c30664612405b80b62f8c5b885e70bc6018462480670a1a14041558cbd01a6336408883b1023a0bd46358203046a0554646931919ed019e66e810d00ce0184624805b17c6179c2f18cbd0222050c38c820504923232102c315061a336463583b11171050e66e810d022201846248b710bce178c1558cd90762050c0ad80550bca178440d881910be210c1dc83f10662338421787410a8a48fc67b411196e20914129824b191a33dc635831306320fb2086c0611892056c02a85e50bc2044429d9163032632f4086823f00d6093c1f88ca510be087c4038ed319c9043629d84ff09e61b940308c4900b62f8c0ad85e50bc208141f888670fd60432102c5e7085610bc2118ce519ee338406483e7082e329430d8bb7191a0a9c1028c24849308d4101c81b15e204369028c2480cf016c069406180b6034c02d8be300aa2dc42f385e1021a33dc01c8ca50406219c0308cdd0a1a140403382ab18d6092465e8cd905ea085442483ae8407016c1018be2821b043402d8be302aa3374030886704071fac612805521b105565b885e70bc614342808cbd04a6050e11a8c8d06260c640cf410d80b62f8c02a881b15e243646124067888200e41f2860304ba00ac101820b10b23e2a030c15b0bca17841f88885077210842178ce519c233dc0808545036a43ca02dcb710bce17942f185e100ce0184624817719de016c0b9850f191a2e2c66e823508ea206c42f83f280cf32f45b8824500b63232030ccbd021a01545b885e70bca178c2f085110a06143c1558cdd19b20ec402d8c8d046a206c40c885f100a0fc41dc806519c207940c9911c80b70c4c18c805280ab015462481511979015602a8ce902aa32f202ac0671802050c5f1806100b601542f385e502ee05cc6778c251716042c04987a90f9223442878cdc887b024c156c1731715070e04a8c2480d3042c612406780c2019c2f385e300d2064c0e281c3184a33645db8095087a323411a82ad23f910f65b88313063210f2034c069021a2f8c0a68cbc80d301a4033814116e2179c2f285e322a24474765852319c2102c4378821046a3234189843d997a014c0a68be2884f13dc209c413036206b46cc44139b5606dc70c41a383ea06640d18da688230e341c4c38914dd0fa63f88afc87170e3c22985b302d2236436b86cb0da61b6444f438789b61aa43448553104d0df67ee82c9060a)) (q (ReplayFast.packedGroup 6 0x406c0538557012e4ab4399870b048e141454f8a5114fe1584549809504461ca42dd88f711ea402442793210a2e1b6c1698535064206a446e40a981220bda017c73312ba021c80d80a718b21c2c482802f16a62b344ca8a44814f025c00f837d060a08940fc86c510020a3c14e92f0805f406c0488c59010e00bc52a8a69132a2832017c561255a00bc836900511fa091c05382231395029e51d8995167100be9568ac9048e28845638acf1582236c01788d68137035c35481ae812b07f430e4091803e0aea00dc67f089e006a047c42b01350156272805480d312fc12040478e32011a033c78905c101963b6830280c30044193405f8022402a02ec3d300b700441ea40598e5e1f1a02ac0f901c101262b38569009901162dc80d48057010412340298156091a00fc733003d00461e780ff059a0114008802b0e6645540ac82ef0eb215840f98028808b01141e89086808b0f44761804b008a4ab43a84045a55a0f3c1e880450592059c28292e3071e3bfc3a387491e4e00e47914045808a0f441e782c9040d01161e8851d03e607dc07f83cf1d96454406192c9008a2272023c3fb05623e0a022d2ff04a900ae933833702c21682008c0a70dce1bbc01c8752801b15843b480a70621002e3988c86801311243bf400580922f8c0048ce9001a00140338c4900162e2c0088c248017002402c8ce8800b0014600804917c6041c0048ce9001a09443f78005180201245f18af121cd00260248009008a00ac02d8bb7008e002c66e893f146d0116015805b176e017c67080471716002c66e8009000a300402a88b51eda120c61281cb19de0dd4679402b8012016c5db805f19c2011c5c58005180201245f18107005601142f385e50bc6126c25c8cf30a621034435805d0f55016e02f8ce1008e2e2c0028c0100922f8c083802b0012002c66e80450bce17942f180dd01221ec43d5882110d6018424d805b00d210240338cf700d6312411a816102020d9464640618bca179c0028c0100922f8c083802b008a011c5c580910f561fbc8e28009000a3004015804917c6041c0238b8b008a17942f380910f5a1f340338c4910e222d202fc04717160014600804917c6041c01580090016337402285e70bca0f849058cf300c24874291805f176e02440db8b2480bf01940058cdd07c2011c5c58009241633cc030921d0a46001460080f721ae119c02f81ad184901960238b8b0012002c66e83e1241633cc0308b7101b6039c06e90d7194a2edc23d8e4f0455017e0248be3000a300445f87ef205a017a030c005180201245f1810700560024022849b096e2edc06e8091036e016a023c005180201245f1810700163374004843f00aa2dc424380fd00ca148c3f483b709360c94058868b023201843f08cf710d201a46708113008e1822034c5e50bc610a42044065801203f40058cdd090e0014600804917c6041c21f805516e217942f187e9076e126c19280b1023220b403087e100ce21a4624840d02c2159467040618012002c66e848d04e601245f1800518022dc422d8c6b00c220543f3849905ea32f2030c04917c6179c8228cbc8093002c66e850f0091017e054805d81263092024cce900922e2c02ccc25001a00ac0048005180201142f385e50216024c3d587ef04a2064c0d681a919e612045db4049801a00146008c25009205cc624400d8a460032024cb1b00ca031a023c0fd090e0f8432f8485096a12b4144809c801b00240058cdd000a0034600402b8012002c66e8005180200cc018805d00be01645f18b8b02e63124033850f19d21f0c291800d8a5614b4679833319c10026004800d19d2002c66e802b0b22048a015c00b19ba0034674850919dd00260058cdd001a33a42208ce5000a300402280550bce17940b08c25021600245c5803101261ea43f08047176e03cc026802b21b22f8a023c0051802042c0d48048805717942f38005180230940858009171600c402280930f56206c67280e9001633740068ce908820154041823f0f7a02b42198cf6801300240b98be28013002c66e800d19d205ec6778441041603e40028c01184a042c02280550bce1794019811906d21f843f5808f012a228c5db80110a460024679853110fe33842338113017a18c4110400981f200240684011800a300402280550bce042c01985e506d202545db81190fc221a404785e3105a43540c98cf3255e493424d840d19c100360068c4919ca00ac612801117c610c48f24011808e10c402a80111112497c65e4047806600c41568be28057011c0028c0100562edc0d48c24808f0014600806919ca0034624804717c603245db802b00c210f4612402b800a3004295802b19e501860028c01008a179c2f282510fde01843d540c999ca0034624804717c6070c024806180620ab2024c0e3001633740028c01008a01542f385e50f56016c3f7849b093e04bc67085230cbd011e0058cdd000a30040228033020e012467980470a4614b40158ce1176e197c071849b0386016e2f385e50bfd011e0028c010862011a024c0051802041c218852b179d003667280ed001a2f8c033800522263002023c8bf0fee0154921400d800a3004030800c8057002c66e80051802148c29691db19c1003667280ed0862003412381e10aae002c66e80051802144c3f185230a5a029467085d30cbd) (ReplayFast.packedGroup 6 0x61485589170aa100d601886b71c9a0b3c166861101ee007c0b382ab0796016c35480110756064c01a82c3266e049c45b81e9100e2bc40998479116202743d04035859e0b3407b801f02ce0aac1e58011032600d4031801700d605fc3a4818b1db101ae45b851901ca06140914063824e48e201ac625003e059c00880b1089248fc40f8127114e096c144839116aa1dcc52340319c9a007c0b3816f059e0b3430880f705560f2c1a6805b0d5200441d5849b03261af47f386851eb200d40f4880b10da02640318183024e013421080310162143c2d086b30eae16a408f811d02a20ca43a388f314ad00c6064803101ca135c0358a5702a2054c78b406b86523b841268f1c80c7004400f82cd059e016c30883cb0132064c1d5803503d2202c43680f70d521af43428f590cee39340b3816f0556126c457814b01f6018c06480e500d604cc026842114ae135c194888f0f763a22035c193075607a4405886d100e2bc40b1804d0842295c26b88b1111d018e00f8677029622bc35480110756126c0c980b10a1204540d481db0976018c03588b280c707a4405886d100e2bc40d78063111e135c40441af915e07a44038af114ae079c45887a0835304cc0e886b2822b13140eb40fb8022007c16682cf00b618441e5818901333f9c33b86a9030a05fc855846103ae02642e78133098a10dc28c4035859e0b3430880f70d52016c35e86851eb23f9c726801f02ce0aac85983cb002200d40c2817f0ade18b412f82530722095a01ac011059a016c3088fe70d521af4342801f02ce06bc0d482cf01ee3d644508e4d02de126c07d8115006a2ed20b7c20b0f3a26ea01ac035125d045607487d91ab103ee30886a9059a016c35e868502de19dc72682cf01ee007c0b382ab069a0cac0a581150242096c144892d038203ea0d7cedb0e8e3ae20a5c2cf059a007c35480110282052c43d804d016202bc0e884c4835322a40898ed0828f22dc07488930f41047e5308b0916262a243478ab481f70b5438182fb10763e1c990839116aa291c2368b5a80b70e6c167805b05a2137c0268011079604cc35c40c3942e03ec061406180c211fa080c359056503fe27591d681f30924495821481b71a042354085a0460d2a041c7070e0a2a02038c071092d01de0fb81f9008e0ac4110804c807b38f43244039807202140ae856b0072040407981f903e2025c16c812902ea1d0428580f90a1e124428180ff01b6020c08a89b90d8a23249a2922b03a606bc87282d300ee00f408e83c504b2091c08f814704f606a474682751d05051e0a382b880ef1b14312934500ee07245448b0b052628aa03bc21f037606e40e18baf00ed072614a8a88823f39ac2f98e668073047c01c9283035b4a2c1364181835a07f20bbc233040105ce56c8b130f3e077208fc0490a22241a06fc07304dd00e60ba805d00720aec0cc826c8073037c01c82bb250607343538e3d01163fb49b282d081bf0aec94181c9039a037c08f8511120e022a06fc15d02ee05cc28781810cb64bc406f418182ba037c7f6818111690aee008815d005e14fa06fc0df0a7d0ab662384b906f50aae54f879d04090a9e303826c8543172c2e280a4853b0d4c0d640efa60a03ba144d3050ea109e6982922e84ef4c14466426fa60a0d3a12fd3051291096e98292e284b34c144314257a60a2352129d3050bbd094698287f2849f4c1438a4249a60a0d6a122d305241109069828bf8846b4c145624233a60a25ea115d30516a5087e9828ada84334c1453a4215a60a2bea109d305168d082e98289b2840f4c144d74205a60a2a72101d30516b108069828b6083fb4c1456641f5a60a2cf20f7d30514ed07969828ab083bb4c1458841cfa60a2ca20e5d30514d9071e982837e83874c1453141bba60a2a2a0dcd305145d06de9828a0e836b4c1452241b1a60a29ca03bd3051629015e03b826f00ae0d2c231846505d600b20d7c15d02e6017c95b40d38252034a0d6d305148a0d4457d41a385ca491a0cfc1610011066639989a3036a18720cbd3050a0906060da932a80331a24354882700320e1a0afc8e1105105661a882651ffd055632b83de828b1a0c21d412582b6049203ec41107d1019e033807c825f176c9508f4281a70ddc069406f8e721f5494587690e3a08a416d8711229601bc281812e8287167413c82e705ca0a02097c307061104b6408928b0dce1bec09840919ee23e240488219124d0496399829a8247354c6c38d491b061d2453c411d88e635dc78a406f8e660ba403782aa82230e4c0b48340821b1c9427586530685041e39281068217282c83241078e060b54096408d811a4752010c3c3084e00846db40fd83ea068c74381971ba503ee0d681b11b4103de1bb836d05a103ae312877281c70e6c0f9837280370d4c00d404f85ba3f6c38e876d068a0d2488d811b0cea013c3c7819e81c317541d2883e81bf06d436240d7848e059c06b928b15f9035e982903c81ab1cb483140c981921d243a28d7a819335d43a38d8c818f104c0dc81bb03663642061cdb5036e388203ec07d04ae279a014c1dd005102f634484928163158c2af8074815b0e743cc40ab803e0f62054c0fb031102460488538814f44dc2cc4095a026059a048c459057a15a4728404f8b02013a043c7970ba64af2017c0a9070200bc04381250122))) (q (q (ReplayFast.packedGroup 6 0x396c47e81710431025600f8167003e0e7414482c9048e0f2c1c08011056a0aac04a800501620e5c031c70304b61d94423826710a640141578fb511de23f4825809d0f3a018c5238b2b0e321a042a7933704fe0fdc5898b5b0d3a11da04ec201044607d204ac2c9072e065a041ca5506aa06da03ac39d040100ce019805c808f011c03a838d048d01d603a8389048d01d641f83ab257209b2023c075107e0e840234075875606b2023c3ab0ccd00ce00583d8806307cc1cc801f07ad00a67f5826d0e7218ba005c011079602ac005804700624ab401483cb002201d41b68289071e099c15a834d153e211c4298fb520962cac019806b88be48b2019c1930bb207542a0814918e603f2005c03103264ab401483cb002203d41b8836d006601a43b5800b0bb601d424d84b909760a24068838f004a31446818cc519fe22344fb8c7080670db41b88363008e4ab400882b5006601d4342806280171b84005881c808f01ac023407586c60262034c06916f900c6023803100d7007c95680290b520d340b3872106da0aac3748288808f0d8c00f92ad013100c6164801f255a00a41e58011056a09e41b1836d159e018c018828d0baa1dac34282cf05920044053859d245a19a4050809d03ae06240ab804700e9018e0b380830555013651081fd14fe0b1456340418d7a10fc93a4029815a01041e58011056a0d34026801f05920b3c03a806302ce0d8c1b6804705560a2412d802921fe01ac041c0830e8e1542014c13f018a00a2026c04d02b6018e1e5801103b60044015404d80820f2c008803306c60134031809f048d0136031804d0b6a1f5c2dc404d9e8231cc7884041879600440268095048e04dc0204095826a076a026c011079600a407a804d048e266c5be807501360a94354840f1fc5013605883cb0f7100ce1e58011015500262de81670f3a073a003c0e9079a40c40be80e903e600440038f75037e49a445a89b8800f03a42b081f304f203a40f983cd0ac205f41b1836d02f207e40b0855f009a03dc003803306e205d41a680090a8a151c30f81670d3e2a7c523825316b62b3c5a4820105aa1c0c830872305662caa004c55f009a1cfc0ff831b063e1a7c00481e304a63f9c072403384d2418412882530726097a003c1f902c203a42af804d047e13bc0bc817d02ea15840f985230022001c2a0853d012a09e42a18109055a37c46aa8e211d0a3a6474e8033029a039c212814e821324440d585431c8235446f78e69055a039c0a68109149639aa04ace8b1c9606ac13c400783f20584074855f009a05e41b1817d02ea15840f983ab022a046408d80071e3e0254745411b82fa004477e80951d09046670880951be104566c78d55012b06cc13c4007829a00cc11f80e7012a20d43f290d921ce04640ec8e831c42001c12e854512de1f0204ac0e7047e0afc13c8395012903de0fc816101d2157c026823f02f20d8c0be81750ac20f341a681f30a4600441d581e101ee046c08a8f0f025e3a4c7058d7f1de6053413c849b0276042401980e70232267c3f087e70a8a21a441b8f3b02ca0b0419f8f39119e20cc7a2411b88ce418495083c71e22383477a8d810212053407390dd246d0456128825302ce097c07d86a104ad03ee39088570f3a084a07bc1f901d215841e681f300221504134827901ee067c18d40f78d8a12e41df82a9062d03a601780e881e316a408d85b481d343cc00891c281cb37fc280855481c7013c1d5829d03f9033e98888f90c450306155816681671fd40c884ce813f1a7c5378095871e2b3a041ca4716aa1dcc56740738f3e015c9458a4680b7167411e40198ce6006202bc0570f3e291a02bc247009e0eac02d805700e61e8c51d81670b5e38f480985d714821c147db937b145501ce3d1827c80b728f402bc05b0b3a0e8c02b405ba57228342fd8a2107021ce4037901314320eec01d8591025a069a027c5fb00e6013c02d835f0f3e1d82039c04f06ba1e7c54f404f809e016c39c8ee5069a3df4124894701e20382027c05b06ba0d7c1a680730f3e020c8b0804f148d020e1a680730236160c1248a9f1e421e440d2405b86be0d4c51080d3147d014609484f309ea033c028403581061bfc04a40318c220b3c16680f707960d3402d801f0d52393415a816721660aac01886250182027c05982d504ce01ac1008a470d0205b40718b55006a0b0c8b281330635038e3818329041a19c2060ce4d0511027e3088e4d003e0b341678421009a049c04f80310c4a059c07b82ab0e0642cc11a83cb069a016c15a80b302660b5418d806b045e291c5a48b3f02da1c942758b551cb62d6c34e84030c2900d601a80310c4a393400f816702de0b3c166861101ee0aac85983cb069a016c35480110756126c15a80b3051201ac4db8a4702da2d541618141024e295c5da88b680d7007c0b387210f3a1ba412785a900d607d2059c01f0133096c0b3406b827a02c484f8830806b00c435b8e4d059e0b3430880f7003e059c15583cb00b61aa400882b5006a01ac07480ed0132051c63981271aba038c91f4099830a02648558ba9013902667fb80b307ea030421c81170e7a13ea035c0e901da059c6ac92011d6e096c14490ab07224cdc2a840359c9a0b3c166861101ee007c0b382ab0796016c00882b5006a3ae44558f0d01ca096c1448d730722) (ReplayFast.packedGroup 6 0x1b34275803103e9005e001876907460e9c00080231c7a01bc2eb801700860094577821504de0142012ce3d0b5201bc00181e5155a2aac01a8fb7003e09da011c3a700020e8c0018167048e0e045578aef042a296c574804d04ce041c54280d300424ac407f859104b24d6c571400d80121c3c00680e11c7a00944fe8022804b009400680e11c7a1c3c123876d0df61bb404282e9008900963878208801b1c3c104827123ea002401280d50b6a176438782470eda06640408023001a1ccc17181df00860a6c0528027034208e48f440278a3205fc476402589c20662004c76d004a20fc1d0870f024a176400440258742009401384e10e1e241c0244027804a1aa48fa876d08fa00dc71e84070106010c2da8027007223b40ef870f004500e635490ab08c212c2013c6a902260cdc0134025a3ea1db41d082470e1e15a409280e1007a009402f83b503f644c448080390d8a4d144dc8f7f0c661d348a090fd00aa028c0328069018605f4284911b04c100961d080e10eda1c3c092824703422df47b686c50e9a0364171802508d20c82034c0430b221e6c03a406795fa08545748a8505e62bba030c7d7039d00a60148a5480a70e2c52d4051950a091c0b485930e0e084401885a911c622547c3833b0702483a026c5af15d1010e02183ab02e6010c9458000808701340218b12809b4ab456c404383ba1e240b98041805e09aa016c771005900de91383a30bb1008e10483a88043038c513821506b22aba00ec2410401000600e8000801b168c10e400180321abc84081fd001a00641d5873925261a4c3579081010e0e0443a85a90ed2091c0b3821303ea072c2758107040a08a40e58267000206043fc937b03b900060008050803300340b387a30042000c00c82470426073c11484e90afe072a010c003048e00643b28335001a0eac0b3826f003a084c10281cf040e420c16a870310a221543db810d037a072a00cc019003b00342fd4019a0aa07f2006c019000638f400685d680331da41d58e3d202601bc18085cd003a295400b8ab50e1e452c564869d003e013200bc4db104e08dc00b84550032066c1438a7b01790076180806f003a007e345898b050900761d5826f107e0e0471e85cd0b52404c001872d0032091c3878057003a007c03d8a51040a4ac454a401f94d208ac9588b42803b01d403d824480331a2400c40038e72000c92792610b3a1c6427881308007000c772801d0b3a170c27886a71b7248b4330846508c6007c163851f0a321c3c31b910301163e741e0401f83120a448ea401d9dca172c00186a709e2167400f870f0a3e36e4916866108c644d400e82c6803f000c2ce8ee50b86172c35380610a32171c2788db9245a1984231829700810076044805e8007498409381210b3a472403380210ada1da491690ff0502119423185c32556023408b8239034e014c16c82470ed2000c33080690141000e353841b0166008c0bf90810642068c0e3823b11ce107c165889d008607b4639803700460dbc0018071003a01b41258e811d56065471c401d8006220c451801d088e023c00f4071883a357406e8dc4803b007423a8594803b03246c6801d1acd019e0ae9261245a4aac02f912f13710086278818f2459003e002826c8013091c004800f0041009e53d84c10e2e0f8a007c79904da091c007913101e61e6403384d50e82253c01381fb00fa05747318e0d00263cf2033d13104da253c04f400f92021e64123807d0f3209b4007879901e61d044a781fb0282027c0ae8f411e7e061c706400f8f3203cc053807102fa05ec1a38067180e397c6a78093001e3974079809b212e1984342868902264d8a038c799048e01c403e8e6280e31e64079928304da253c4fe8070814f1e64123807d1c31028662389b8813f16a44fe85b5269a16e2038c5a90b6a4bf42dc4021818e0082022c1930b7217740228227147101160c985dd008900462d180bb0d2e00447b883fd0242086c038409d948e09ac0da40958d2e02ec2d1810f1116125a048c76d080d02361a6859d01bd00c633f8694805302340148a5b06c600c2046c0290efa072c3cf8a6e80af06d402b8a26805705a4015401b870a006a041c6a9015d005e22a801680eb1624102405186ee0142031c5a3012100b61ca8222805715e419e864d0b09007e0c980ca802f1a2414f4015a5de167487f922d05424c6c0c691d90cc219d423185690ace048405b808d053200b410b8048800f001c01940119ee2086c05a896480171d94275810a800b002c002400983b600aa002c05d1ebe0e6c00482c9003e0e741358a47153e0d841e58005003e0e74144801705920254123838100220ad40b389b71376005403180f11e121d2479940178012025400f8247073a01d454f816705920e741e58011136e26ec5238361002a02942ce85d8802b0f2c08286b700220cbc16783ab0a4600546608eb51e0a3c0c04d8153099248043d240158796041435b8011065e0b3c1d5874906560ca47628ced1e5a026c2cf80ed1bb23ca452b819d002e04dc00a40758012007c1354009840a007c1ce807505121a84123801f0592027403a8397032e059c0fe808301f61f5c004409d873a08042d4801f072e059c041c01107020f2c00f80950592020c39081b505ae07f2041c1ef14aa020c0db810525a2449419781b1200a)) (q (ReplayFast.packedGroup 6 0x3d7c10282d5000a084c10081930222004c0fa872104f9001e00380090002000c7af8a9e800f00240008007000a000c59f8b490016291c017800106ae000c0028b49136e003433c800f07020e6c1238289037a00ec5958591250a094a007c7550005002e1ab82d5001a19e40018265041e251c0b392d122460e0483282470096090c8fd400780020d5c16a800d0e0a00142f0800300122d240078a4704ca001c0058015848e012c00b4007801a000c38f872502ce1c3c03d8381000d003e0008005169213ac001800f0e4a00bc0b3400f8002000c1b8835705da003400281eb11d2161c129837d0176003c99f8095100100260208002800b000400a8009003200340018005005e006c04e922d00b60a3c0f980ea80370004001802f1ebe030200ac68b00060dc400a801d0326007a00ac371002a006a00fc0010012016a00ec0010b3a0024001824700960074052401583e60052004d30d128e3dd40b58167003200342f08db9008619ec00f87210042073c004844d019e072a010c26b003f0004006867b048e00643b285e104022cac54f844d06ae29bc13392dd0d4621ca00ec0050b3a48b498d8669024e18dc2b5401b800200141b883db044a0be402d40198022000400192b3013100460178002801b000c0178001000600645aa8005001a291c1b8807707b50036000800d00063d7c00c8b5502ce1bfc54f92b3159e00149608b5b0e4629bc133869d00222d2403180430bc60d5c00d8b2b228e214c83692dd0702012c019401b800200340018f5f00322d540b386ff153e4acc567800525822d6c3918a6f04ce1a74008806b169100460008003000a4b045ad85e305aa0d5c2b68011148e1a040808b2b266e010c2bb88eb00610046000801100ee010c12992bb0cfe0e041bc401984d60036115800d1ebe000a003c05d000e4ce2006c001040a0804001800d042600bc959816703fa1c8416a81cb002607cc00bc39b0065004e0008247003a05a420c400d80021dac0018005040a080401792b302ce07f427887190e42072c1c8922d08be119423181cf027207d40bb839f0dd206d41a6807725aa016a004c0010b52091c00e85bd00c1000e000826d0286000413689470e82003400b800900062abc8fa8a2680071d040068013002e002400191f50f3e06d200bc0010e8200340098335002e0064333879f042607d412781cb0e5213ac31186a104ce1ba447c88f711ea08147da9009109e0ce4169873301a606d446f8635045e02fc3798c750642080c09581450a6e010c2028919039d006619a802101a609ba00bc001066a199c10a8ae915de296c39485ad0d421e3447a884f063a2a1400c87b5109e099c10a83390caa1b3c0698a270a9e05542ad400980120e845574009801209cc010904d01f1002601482b704c6004c00b801b03ea093c0fe82050e52002490a88f9055e30cc11586390e1a0eb200dc79f0025005e009879f1efe07f2009c001002647d4567820115fa013c59f8b4901a62a7c38382d5003e25045958fb7008644dc5aa85e10cf2057c537401380022d2400985a9128200045a480170086080457e807300462d6c379863300364a5c08186770829008e0008a6f04022bf4027814510a623ac01883a10d9e2b3c333932080370004537801704a6010c1008afd00e6013c5a4801b16b609540a2803f11d61bd200dc001004a005c12980230035009627080cd0615008e19b870f04620c54187804900b1006e000820115fa01cc53782b70d02006c1d08ace8037000410083830d8e3bcc6558a9f03be0a8a00bc6a9080215343798633252e26aa009c00104022bf4039870f07422b3c00985a3226e2d54399801700362a7c023807a803704a4191401780021ccc5aa870f14de166c54f812905b63ebc16f82ff064231d40e2813305e202a44c0401380022d2459f8201009e010c1298fb700461b3c03f8381008d00360008167048e09f42da85d9002e47d4006820116922bf459f8073009e3dfc54f87071f6e010c89b8b550bc2024453780db165500360b3827d003600943cf800102ce09f400b91f500ae1c3c07c800d146200243b685d90b6a2a1403380430b4644dc57a822d041e3b8c7768fe502ea05e41fc8e0121f601e41458ee9002638ea012cf7f002d006e00b800923ea06d410a81f5048e3dfc1028733039600b461f822a802f091c00b801b042607d410a81fd01de04440b482050afa034c0ac80568037005c12389b10da20e4c0b4879f15d204442be8a85112e00660698020802f00042ec85b5048e08045a48afd167e2b3c027838502d2006c01580430b22025c0cc840709ca02e4595819b004a2d6c2028e9a80071e7c0fe40018002059c956802680034ab494580010a46000c00b92be800300d400c876900020a0c1024035a55a1d0400c87370f4600d412384ef0002000c5428aef05fa2abc3498ae30072289c01b805280731cdc27782fd155e000c577868100a500d60c9934b01ad006601a81f48003006400080358f464ab4574400180324ab401a8000806f19fc33c804300222bd201ac3570e6e1d0400182a70f4600d43ea824715de16cc1c0802b0eee014a000d2ad20aa000201ac7a325bd00065578607000100660fa869300324ab410a40198c0e0062013c947002e20fa012c65f00f2138c248402390aa40143db88ef1ece) (ReplayFast.packedGroup 0 0x12566000a000c0010022059c12d8003000e005400081cb0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29055 : (runProg 6 (evenMask 217) (s29055,get4 s29055 0) p29055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3927 := (m.poolC true [37] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5976 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h48 h64 h77 h78 h87 h91 h92 h106 h112 h120
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29055 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R Z5037 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z6193,Z1765,Z1765⟩,⟨Z2601,Z7092,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z168 68),Z3692,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1101,Z5334,Z1101,Z1101⟩,⟨Z1957,Z6390,Z1957,Z1957⟩,⟨(R u53 Z2762 53),(R Z7315 u77 77),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3890,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1331,Z5642,Z1331,Z1331⟩,⟨(R u106 Z2164 106),Z6578,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2948 57),(R Z7689 u92 92),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4510,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1553,Z5976,Z1553,Z1553⟩,⟨Z2322,Z6853,Z2322,Z2322⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,(R (R Z5108 u48 48) u112 112),Z903,Z903⟩,⟨Z1818,(R Z6246 u77 77),Z1818,Z1818⟩,⟨Z2661,(R Z7184 u77 77),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z214 65),Z3743,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1128,Z5403,Z1128,Z1128⟩,⟨Z1986,Z6442,Z1986,Z1986⟩,⟨(R u53 Z2821 53),(R Z7392 u77 77),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4156,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R u91 Z1391 91) u92 92),Z5730,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R u106 Z2188 106),Z6646,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3000 57),Z7733,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z712,(R (R Z4652 u48 48) u112 112),Z712,Z712⟩,⟨(R u91 Z1591 91),Z6030,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u78 Z2384 78),Z6913,(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u64 Z3271 64)⟩⟩,⟨⟨⟨Z88,Z3570,Z88,Z88⟩,⟨(R u4 Z973 4),(R (R Z5172 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1859 68),Z6298,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2707,Z7234,Z2707,Z2707⟩⟩,⟨⟨Z301,Z3801,Z301,Z301⟩,⟨(R Z1208 u56 56),(R (R Z5552 u48 48) u112 112),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2024,(R Z6496 u92 92),Z2024,Z2024⟩,⟨(R u120 Z2908 120),(R Z7442 u92 92),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z546,(R Z4248 u87 87),Z546,Z546⟩,⟨Z1473,Z5816,Z1473,Z1473⟩,⟨Z2222,Z6725,Z2222,Z2222⟩,⟨Z3052,Z7788,Z3052,Z3052⟩⟩,⟨⟨Z731,Z4676,Z731,Z731⟩,⟨(R u64 Z1622 64),Z6074,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2438,Z6938,Z2438,Z2438⟩,Z3353⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3635,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1023,(R (R (R Z5251 u48 48) u87 87) u112 112),Z1023,Z1023⟩,⟨(R u117 Z1913 117),Z6340,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2740 117),Z7261,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3868,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),Z5600,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2066 120),Z6541,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2931 121),(R Z7516 u92 92),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4428,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1518,(R (R Z5852 u48 48) u112 112),Z1518,Z1518⟩,⟨(R u106 Z2271 106),Z6791,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z758,Z4946,Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z6126 u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7006,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3471,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z859,Z5042,Z859,Z859⟩,⟨Z1788,Z6202,Z1788,Z1788⟩,⟨Z2608,Z7139,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z172 68),Z3725,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1108,(R (R Z5356 u48 48) u112 112),Z1108,Z1108⟩,⟨Z1965,(R Z6406 u92 92),Z1965,Z1965⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z7347 u77 77) u92 92),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4056 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1338 u92 92),(R (R Z5673 u48 48) u112 112),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u106 Z2173 106),Z6602,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2955 57),(R Z7694 u92 92),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 (R Z700 u77 77) 78),Z4548,(R u78 (R Z700 u77 77) 78),(R u78 (R Z700 u77 77) 78)⟩,⟨Z1561,(R Z5988 u92 92),Z1561,Z1561⟩,⟨(R Z2344 u77 77),Z6871,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z914,Z5126,Z914,Z914⟩,⟨(R u4 Z1828 4),(R Z6258 u77 77),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2670,Z7193,Z2670,Z2670⟩⟩,⟨⟨(R Z250 u14 14),Z3763,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1137,Z5417,Z1137,Z1137⟩,⟨Z2001,Z6458,Z2001,Z2001⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7405,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4186,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1409,(R (R Z5736 u48 48) u112 112),Z1409,Z1409⟩,⟨Z2195,Z6664,Z2195,Z2195⟩,⟨(R u57 Z3011 57),Z7743,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z716,(R (R Z4662 u48 48) u112 112),Z716,Z716⟩,⟨(R Z1603 u87 87),Z6044,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2401,(R Z6922 u77 77),Z2401,Z2401⟩,Z3317⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3585,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),Z5182,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z6309,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2722 53),(R Z7243 u92 92),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z306,Z3809,Z306,Z306⟩,⟨(R u120 Z1223 120),(R (R Z5567 u48 48) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2028,(R Z6506 u92 92),Z2028,Z2028⟩,⟨(R u57 Z2914 57),Z7450,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4286 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1498 u77 77),(R (R Z5822 u48 48) u112 112),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2233,Z6742,Z2233,Z2233⟩,⟨(R u64 Z3071 64),Z7801,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z739,Z4704,Z739,Z739⟩,⟨(R u64 Z1626 64),Z6085,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2442,Z6943,Z2442,Z2442⟩,Z3372⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3642,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5292 u48 48) u87 87) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1929,(R Z6358 u92 92),Z1929,Z1929⟩,⟨(R u117 Z2744 117),Z7274,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3876,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R (R Z5618 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z6549,Z2083,Z2083⟩,⟨(R u121 Z2935 121),Z7549,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z615,Z4446,Z615,Z615⟩,⟨(R u78 Z1536 78),Z5862,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 Z2284 106),Z6803,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R (R Z4984 u48 48) u112 112),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1706,Z6138,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7038,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z885,(R Z5072 u87 87),Z885,Z885⟩,⟨Z1799,Z6218,Z1799,Z1799⟩,⟨Z2634,Z7167,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z176 1),Z3730,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1116,Z5371,Z1116,Z1116⟩,⟨Z1972,Z6416,Z1972,Z1972⟩,⟨(R u117 Z2786 117),(R Z7365 u77 77),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4092,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1379 91),(R (R Z5691 u48 48) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2178 106),Z6618,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2976 121),(R Z7702 u92 92),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z704 78),Z4604,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1568,Z5998,Z1568,Z1568⟩,⟨Z2348,(R Z6901 u77 77),Z2348,Z2348⟩,Z3257⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3543,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z938 u27 27),Z5137,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1836 4),(R Z6270 u77 77),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2696,Z7198,Z2696,Z2696⟩⟩,⟨⟨(R u78 Z262 78),Z3782,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1153,Z5519,Z1153,Z1153⟩,⟨Z2007,Z6470,Z2007,Z2007⟩,⟨(R u120 Z2891 120),Z7430,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4204 u87 87),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1419 u27 27),Z5752,(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨Z2207,Z6689,Z2207,Z2207⟩,⟨(R u121 Z3028 121),Z7759,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z720,(R (R Z4666 u48 48) u112 112),Z720,Z720⟩,⟨Z1612,Z6054,Z1612,Z1612⟩,⟨Z2415,(R Z6926 u77 77),Z2415,Z2415⟩,Z3325⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3593,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),(R (R (R Z5201 u48 48) u87 87) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1883 53),Z6316,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2729 53),Z7250,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z328 u87 87),Z3835,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R Z1229 u87 87),Z5572,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R Z2052 u48 48),(R Z6518 u92 92),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2919 57),Z7462,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4380,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1502,(R (R Z5840 u48 48) u112 112),Z1502,Z1502⟩,⟨Z2239,Z6760,Z2239,Z2239⟩,⟨(R Z3099 u128 128),Z7821,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z749,Z4726,Z749,Z749⟩,⟨Z1646,Z6094,Z1646,Z1646⟩,⟨Z2446,Z6972,Z2446,Z2446⟩,Z3378⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3651,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R Z5298 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,Z6368,Z1937,Z1937⟩,⟨(R u117 Z2749 117),(R (R Z7296 u77 77) u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3880,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1299,Z5630,Z1299,Z1299⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6554,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2939 121),(R Z7640 u92 92),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z623 u14 14),Z4466,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u78 Z1540 78),Z5914,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2302,(R Z6831 u92 92),Z2302,Z2302⟩,(R u64 Z3169 64)⟩,⟨⟨(R u78 Z786 78),Z5010,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1736 u42 42),Z6158,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2560,(R Z7064 u77 77),Z2560,Z2560⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,(R (R Z5081 u48 48) u112 112),Z895,Z895⟩,⟨Z1814,(R Z6234 u77 77),Z1814,Z1814⟩,⟨Z2647,(R Z7179 u77 77),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z202 65),Z3737,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1124,(R (R Z5398 u48 48) u112 112),Z1124,Z1124⟩,⟨Z1976,Z6430,Z1976,Z1976⟩,⟨(R u53 Z2817 53),(R Z7379 u77 77),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4126,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1387 91),Z5722,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2184 106),Z6634,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7719 u92 92),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z708,(R (R Z4624 u48 48) u112 112),Z708,Z708⟩,⟨Z1582,Z6014,Z1582,Z1582⟩,⟨(R u106 Z2379 106),Z6908,(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3550,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z952 91),Z5147,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1851 68),(R Z6284 u77 77),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 Z2703 120),Z7210,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u78 Z269 78),Z3789,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1185,Z5534,Z1185,Z1185⟩,⟨Z2012,Z6484,Z2012,Z2012⟩,⟨(R u120 Z2901 120),(R Z7438 u92 92),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4226 u48 48) u87 87) u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1469,(R (R Z5796 u48 48) u112 112),Z1469,Z1469⟩,⟨Z2216,Z6716,Z2216,Z2216⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7772,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z724,(R (R Z4670 u48 48) u112 112),Z724,Z724⟩,⟨Z1618,Z6062,Z1618,Z1618⟩,⟨Z2419,Z6932,Z2419,Z2419⟩,Z3339⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3613,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u68 Z1006 68),(R Z5234 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1905 117),Z6328,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2736 53),Z7254,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z333 u87 87),Z3841,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u57 Z1254 57),(R (R Z5591 u48 48) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6533,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z2927 57),Z7474,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4418,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1509,(R (R Z5845 u48 48) u112 112),Z1509,Z1509⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6782 u92 92),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R Z753 u77 77),(R Z4924 u87 87),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R (R Z1657 u92 92) u128 128),Z6112,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨(R Z2450 u112 112),Z6996,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3385⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3686,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1090,(R Z5312 u87 87),Z1090,Z1090⟩,⟨Z1948,Z6378,Z1948,Z1948⟩,⟨(R u53 Z2758 53),(R Z7301 u77 77),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3884,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1310,(R (R Z5635 u48 48) u112 112),Z1310,Z1310⟩,⟨(R u121 Z2125 121),Z6562,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2943 121),Z7663,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4488 u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1544,(R Z5966 u77 77),Z1544,Z1544⟩,⟨Z2318,(R Z6836 u92 92),Z2318,Z2318⟩,(R u64 Z3173 64)⟩,⟨⟨(R u78 Z798 78),Z5028,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u106 Z1749 106),Z6176,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2582,Z7077,Z2582,Z2582⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z5039 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z6194,Z1773,Z1773⟩,⟨Z2602,Z7093,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z169 68),Z3696,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1103,Z5339,Z1103,Z1103⟩,⟨Z1961,Z6394,Z1961,Z1961⟩,⟨(R u53 Z2763 53),(R Z7316 u77 77),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3891,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1335 u92 92),Z5645,(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u106 Z2166 106),Z6580,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2950 57),(R Z7691 u92 92),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4512,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1555,Z5978,Z1555,Z1555⟩,⟨Z2323,Z6857,Z2323,Z2323⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,Z5114,Z908,Z908⟩,⟨(R u4 Z1822 4),(R (R Z6250 u77 77) u92 92),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,(R Z7185 u77 77),Z2665,Z2665⟩⟩,⟨⟨(R Z225 u77 77),Z3749,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1132,Z5407,Z1132,Z1132⟩,⟨Z1988,(R Z6450 u92 92),Z1988,Z1988⟩,⟨(R u53 Z2822 53),(R Z7393 u77 77),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4162 u48 48) u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R u91 Z1392 91) u92 92),Z5731,(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2189,Z6654,Z2189,Z2189⟩,⟨(R u57 Z3001 57),Z7736,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z713,(R (R Z4654 u48 48) u112 112),Z713,Z713⟩,⟨(R u91 Z1592 91),Z6034,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6914,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3581,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5175 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1860 68),Z6302,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2709 120),(R Z7238 u92 92),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z302,Z3803,Z302,Z302⟩,⟨Z1219,(R (R Z5559 u48 48) u112 112),Z1219,Z1219⟩,⟨Z2025,(R Z6498 u92 92),Z2025,Z2025⟩,⟨(R (R u120 Z2909 120) u128 128),Z7445,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4250 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1495,(R (R Z5817 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2223,Z6726,Z2223,Z2223⟩,⟨(R u64 Z3057 64),Z7791,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z736,Z4686,Z736,Z736⟩,⟨Z1623,Z6078,Z1623,Z1623⟩,⟨Z2439,Z6940,Z2439,Z2439⟩,Z3355⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3637,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),(R Z5256 u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1914 117),Z6342,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2741 117),Z7262,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3873,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5601 u48 48) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u120 Z2068 120),Z6542,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2932 121),Z7528,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z595 u92 92),Z4436,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u78 Z1529 78),Z5854,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u106 Z2272 106),Z6797,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z766,Z4966,Z766,Z766⟩,⟨(R u65 Z1692 65),Z6129,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7007,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3472,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,Z5049,Z864,Z864⟩,⟨Z1789,Z6206,Z1789,Z1789⟩,⟨Z2611,Z7141,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z173 68),Z3726,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1113,Z5361,Z1113,Z1113⟩,⟨Z1968,(R Z6408 u92 92),Z1968,Z1968⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z7349 u77 77) u92 92),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4060,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1339,(R (R Z5687 u48 48) u112 112),Z1339,Z1339⟩,⟨(R u106 Z2175 106),Z6606,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2973 121),(R Z7695 u92 92),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 (R Z701 u77 77) 78),Z4550,(R u78 (R Z701 u77 77) 78),(R u78 (R Z701 u77 77) 78)⟩,⟨Z1562,Z5989,Z1562,Z1562⟩,⟨(R Z2345 u77 77),Z6872,(R Z2345 u77 77),(R Z2345 u77 77)⟩,(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3534,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,(R (R Z5131 u48 48) u112 112),Z915,Z915⟩,⟨(R u4 Z1831 4),(R Z6260 u77 77),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2690,Z7194,Z2690,Z2690⟩⟩,⟨⟨Z251,Z3775,Z251,Z251⟩,⟨Z1139,Z5512,Z1139,Z1139⟩,⟨Z2003,Z6460,Z2003,Z2003⟩,⟨(R u117 Z2843 117),Z7406,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z493,(R Z4192 u87 87),Z493,Z493⟩,⟨Z1410,(R (R Z5737 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2196,Z6666,Z2196,Z2196⟩,⟨(R u57 Z3013 57),Z7751,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z717,(R (R Z4663 u48 48) u112 112),Z717,Z717⟩,⟨Z1606,Z6046,Z1606,Z1606⟩,⟨Z2412,(R Z6923 u77 77),Z2412,Z2412⟩,Z3319⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3586,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),Z5186,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,Z6310,Z1871,Z1871⟩,⟨(R u53 Z2724 53),(R Z7244 u92 92),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z307,Z3823,Z307,Z307⟩,⟨(R u120 Z1224 120),(R (R Z5569 u48 48) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2029,(R Z6510 u92 92),Z2029,Z2029⟩,⟨(R u57 Z2916 57),Z7451,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4288 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1499 u77 77),Z5823,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2236,Z6745,Z2236,Z2236⟩,⟨Z3072,Z7805,Z3072,Z3072⟩⟩,⟨⟨Z740,Z4706,Z740,Z740⟩,⟨Z1634,Z6086,Z1634,Z1634⟩,⟨Z2443,Z6947,Z2443,Z2443⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3644,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R (R (R Z5295 u48 48) u87 87) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1931,Z6361,Z1931,Z1931⟩,⟨(R u117 Z2745 117),Z7279,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3877,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),Z5623,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z6550,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),Z7554,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z619,Z4448,Z619,Z619⟩,⟨Z1537,Z5867,Z1537,Z1537⟩,⟨(R Z2293 u112 112),Z6821,(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z4990,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1712,Z6142,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7042 u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,Z5074,Z887,Z887⟩,⟨Z1803,Z6222,Z1803,Z1803⟩,⟨Z2635,(R Z7173 u77 77),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z180 1),Z3732,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1119,(R (R Z5383 u48 48) u112 112),Z1119,Z1119⟩,⟨Z1973,Z6418,Z1973,Z1973⟩,⟨(R u117 Z2787 117),(R Z7366 u77 77),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4096 u48 48) u112 112),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u91 Z1381 91),(R (R Z5692 u48 48) u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2180 106),Z6620,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2977 121),(R Z7706 u92 92),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z705,Z4616,Z705,Z705⟩,⟨Z1569,Z6002,Z1569,Z1569⟩,⟨Z2356,Z6902,Z2356,Z2356⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3546,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,Z5142,Z940,Z940⟩,⟨(R u4 Z1837 4),(R Z6272 u77 77),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2697 120),Z7199,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u78 Z263 78),Z3783,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1155,Z5520,Z1155,Z1155⟩,⟨Z2008,Z6474,Z2008,Z2008⟩,⟨(R u120 Z2895 120),Z7431,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4208 u87 87),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1420,(R (R Z5789 u48 48) u112 112),Z1420,Z1420⟩,⟨Z2210,Z6690,Z2210,Z2210⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7760,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z721,(R (R Z4667 u48 48) u112 112),Z721,Z721⟩,⟨(R u64 Z1613 64),(R Z6058 u92 92),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2416,(R Z6927 u77 77),Z2416,Z2416⟩,Z3327⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3594,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z990 4),(R Z5222 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),Z6318,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2731 53),Z7251,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z329,Z3837,Z329,Z329⟩,⟨Z1235,Z5576,Z1235,Z1235⟩,⟨(R Z2053 u56 56),(R Z6522 u92 92),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2920 57),Z7466,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4394 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1504,(R (R Z5841 u48 48) u112 112),Z1504,Z1504⟩,⟨Z2240,(R Z6773 u77 77),Z2240,Z2240⟩,⟨(R (R Z3100 u92 92) u128 128),Z7837,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z750,Z4730,Z750,Z750⟩,⟨(R (R Z1654 u92 92) u128 128),Z6102,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2447,(R Z6983 u92 92),Z2447,Z2447⟩,Z3380⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3671,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1076,(R Z5301 u87 87),Z1076,Z1076⟩,⟨Z1939,Z6370,Z1939,Z1939⟩,⟨(R u117 Z2750 117),(R Z7297 u77 77),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3881,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1300,Z5631,Z1300,Z1300⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6557,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2940 121),Z7656,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4468,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1541,Z5954,Z1541,Z1541⟩,⟨Z2304,(R Z6833 u92 92),Z2304,Z2304⟩,(R u64 Z3170 64)⟩,⟨⟨(R u78 Z787 78),Z5011,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1737 u42 42),Z6162,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2572,(R Z7071 u92 92),Z2572,Z2572⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z897,Z5087,Z897,Z897⟩,⟨Z1815,(R Z6236 u77 77),Z1815,Z1815⟩,⟨Z2649,(R Z7180 u77 77),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z207 65),Z3738,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1125,(R (R Z5400 u48 48) u112 112),Z1125,Z1125⟩,⟨Z1977,Z6434,Z1977,Z1977⟩,⟨(R u53 Z2818 53),(R Z7380 u77 77),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z464 u42 42),Z4127,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R u91 Z1388 91) u92 92),Z5723,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨(R u106 Z2185 106),Z6638,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2981 121),(R Z7720 u92 92),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z709,Z4646,Z709,Z709⟩,⟨(R u91 Z1585 91),Z6018,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u106 Z2380 106),Z6909,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3263⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3563,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z958 91),(R (R Z5158 u48 48) u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1853 68),(R Z6286 u77 77),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2704 120),Z7212,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u78 Z274 78),Z3794,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1187,(R (R Z5535 u48 48) u112 112),Z1187,Z1187⟩,⟨Z2021,Z6486,Z2021,Z2021⟩,⟨(R u120 Z2904 120),(R Z7439 u92 92),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4228 u48 48) u87 87) u112 112),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1470,(R (R Z5799 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2219,Z6717,Z2219,Z2219⟩,⟨(R u121 Z3039 121),Z7778,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z725,(R (R Z4671 u48 48) u112 112),Z725,Z725⟩,⟨(R u64 Z1619 64),Z6068,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2420,(R Z6935 u92 92),Z2420,Z2420⟩,Z3341⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3620,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5240 u48 48) u87 87) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1907 117),Z6330,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2737 117),Z7255,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5596,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u120 Z2059 120),Z6534,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2928 57),Z7477,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4420,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1511,(R (R Z5846 u48 48) u112 112),Z1511,Z1511⟩,⟨(R Z2266 u42 42),Z6787,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R Z754 u77 77),(R (R (R Z4930 u48 48) u87 87) u112 112),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R (R Z1658 u92 92) u128 128),Z6114,(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,⟨(R Z2451 u112 112),Z7002,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3386⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3689,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1093,Z5327,Z1093,Z1093⟩,⟨Z1951,Z6380,Z1951,Z1951⟩,⟨(R u53 Z2759 53),(R Z7302 u77 77),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3885,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1311,(R (R Z5636 u48 48) u112 112),Z1311,Z1311⟩,⟨(R u121 Z2126 121),Z6570,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2944 121),Z7674,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4490,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u78 Z1545 78),Z5970,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2319,(R Z6837 u92 92),Z2319,Z2319⟩,(R u64 Z3174 64)⟩,⟨⟨(R Z809 u112 112),(R (R Z5029 u48 48) u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u106 Z1752 106),Z6178,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2585,Z7078,Z2585,Z2585⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3469,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z845 65),(R (R Z5040 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z6196,Z1782,Z1782⟩,⟨Z2605,(R Z7123 u92 92),Z2605,Z2605⟩⟩,⟨⟨(R u68 Z170 68),Z3719,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1104,(R (R Z5345 u48 48) u112 112),Z1104,Z1104⟩,⟨Z1962,Z6402,Z1962,Z1962⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7339 u77 77),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z387,Z3923,Z387,Z387⟩,⟨(R Z1336 u92 92),Z5646,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u106 Z2167 106),Z6592,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2951 57),(R Z7692 u92 92),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4524,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1556,Z5982,Z1556,Z1556⟩,⟨Z2332,Z6860,Z2332,Z2332⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3527,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z911,Z5115,Z911,Z911⟩,⟨(R u4 Z1825 4),(R Z6253 u77 77),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,(R Z7191 u92 92),Z2666,Z2666⟩⟩,⟨⟨Z228,Z3756,Z228,Z228⟩,⟨Z1134,Z5411,Z1134,Z1134⟩,⟨Z1995,Z6453,Z1995,Z1995⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7400 u92 92),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4164 u48 48) u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1393 91),(R (R Z5732 u48 48) u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2190,Z6658,Z2190,Z2190⟩,⟨(R u57 Z3002 57),Z7737,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z714,(R (R Z4656 u48 48) u112 112),Z714,Z714⟩,⟨Z1595,(R Z6038 u77 77),Z1595,Z1595⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6917 u77 77),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3582,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5176 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1862 68),(R Z6306 u92 92),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2710 120),(R Z7239 u92 92),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z303,Z3806,Z303,Z303⟩,⟨(R u120 Z1221 120),Z5564,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2026,(R Z6500 u92 92),Z2026,Z2026⟩,⟨(R (R u120 Z2910 120) u128 128),Z7448,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4252 u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1496 u77 77),(R (R Z5820 u48 48) u112 112),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2224,Z6733,Z2224,Z2224⟩,⟨(R u64 Z3069 64),Z7792,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z737,Z4690,Z737,Z737⟩,⟨(R u64 Z1624 64),Z6080,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2440,Z6941,Z2440,Z2440⟩,Z3357⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3639,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5278 u48 48) u87 87) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),Z6350,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2742 117),Z7263,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3874,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5606,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u120 Z2072 120),Z6545,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2933 121),Z7531,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z612,(R (R Z4442 u48 48) u112 112),Z612,Z612⟩,⟨(R u78 Z1532 78),Z5855,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2278,Z6798,Z2278,Z2278⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z779 u14 14),(R (R Z4972 u48 48) u112 112),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1698 65),Z6130,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7019,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3473,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z875,(R (R (R Z5066 u48 48) u87 87) u112 112),Z875,Z875⟩,⟨Z1791,Z6210,Z1791,Z1791⟩,⟨Z2613,Z7142,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z174 68),Z3727,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1114,Z5365,Z1114,Z1114⟩,⟨Z1969,Z6409,Z1969,Z1969⟩,⟨(R u117 Z2784 117),(R Z7358 u77 77),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4072,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1340 u92 92),(R (R Z5688 u48 48) u112 112),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u106 Z2176 106),Z6610,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2974 121),(R Z7699 u92 92),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 (R Z702 u77 77) 78),Z4552,(R u78 (R Z702 u77 77) 78),(R u78 (R Z702 u77 77) 78)⟩,⟨Z1563,Z5990,Z1563,Z1563⟩,⟨(R Z2346 u77 77),Z6876,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z916,Z5135,Z916,Z916⟩,⟨(R u4 Z1833 4),(R Z6262 u77 77),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2692 u56 56),Z7196,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z253 u14 14),Z3778,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1146,Z5513,Z1146,Z1146⟩,⟨Z2004,Z6462,Z2004,Z2004⟩,⟨(R u117 Z2844 117),Z7407,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4198 u87 87),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1415 u27 27),Z5741,(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2198,Z6678,Z2198,Z2198⟩,⟨(R u121 Z3026 121),Z7754,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z718,(R (R Z4664 u48 48) u112 112),Z718,Z718⟩,⟨Z1609,Z6050,Z1609,Z1609⟩,⟨Z2413,(R Z6924 u77 77),Z2413,Z2413⟩,Z3321⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3589,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),Z5191,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1874 53),Z6312,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),Z7248,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z316,Z3830,Z316,Z316⟩,⟨(R u120 Z1226 120),(R (R Z5570 u48 48) u112 112),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z2030,(R Z6512 u92 92),Z2030,Z2030⟩,⟨(R u57 Z2917 57),Z7456,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4310,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1500,Z5837,Z1500,Z1500⟩,⟨Z2237,Z6754,Z2237,Z2237⟩,⟨Z3086,Z7806,Z3086,Z3086⟩⟩,⟨⟨Z741,Z4708,Z741,Z741⟩,⟨Z1635,Z6090,Z1635,Z1635⟩,⟨Z2444,Z6949,Z2444,Z2444⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3647,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5296 u48 48) u87 87) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1933,Z6362,Z1933,Z1933⟩,⟨(R u117 Z2747 117),Z7284,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3878,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1288,Z5624,Z1288,Z1288⟩,⟨(R u57 Z2102 57),Z6552,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2937 121),Z7558,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4458,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u78 Z1538 78),Z5868,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2295,Z6823,Z2295,Z2295⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z783 u48 48),(R (R Z4995 u48 48) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1734 u42 42),Z6146,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7043,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z888,Z5075,Z888,Z888⟩,⟨Z1808,Z6224,Z1808,Z1808⟩,⟨Z2639,(R (R Z7177 u77 77) u92 92),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z186 1),Z3733,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1121,(R (R Z5390 u48 48) u112 112),Z1121,Z1121⟩,⟨Z1974,Z6422,Z1974,Z1974⟩,⟨(R u117 Z2788 117),(R Z7367 u77 77),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z440,Z4104,Z440,Z440⟩,⟨(R u91 Z1384 91),Z5696,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2182 106),Z6622,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7708 u92 92),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z706,Z4618,Z706,Z706⟩,⟨Z1573,Z6006,Z1573,Z1573⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),(R Z6906 u92 92),(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3547,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z941 u27 27),Z5143,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1838 4),(R Z6278 u77 77),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2698 120),Z7205,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z264,Z3786,Z264,Z264⟩,⟨Z1182,(R (R Z5525 u48 48) u112 112),Z1182,Z1182⟩,⟨Z2009,Z6478,Z2009,Z2009⟩,⟨(R u120 Z2897 120),(R Z7434 u92 92),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z526,(R Z4212 u87 87),Z526,Z526⟩,⟨Z1447,Z5794,Z1447,Z1447⟩,⟨Z2212,Z6694,Z2212,Z2212⟩,⟨(R u121 Z3036 121),Z7761,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z722,(R (R Z4668 u48 48) u112 112),Z722,Z722⟩,⟨(R u64 Z1616 64),(R Z6060 u92 92),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2417,(R Z6928 u77 77),Z2417,Z2417⟩,Z3331⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3595,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z999 68),(R (R (R Z5228 u48 48) u87 87) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1900 117),Z6322,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2732 53),Z7252,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z330 u87 87),Z3839,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u57 Z1242 57),Z5585,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6524 u92 92),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z2922 57),Z7469,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4396 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1505,(R (R Z5842 u48 48) u112 112),Z1505,Z1505⟩,⟨Z2241,(R Z6775 u77 77),Z2241,Z2241⟩,⟨(R (R Z3101 u92 92) u128 128),Z7843,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z751,(R (R Z4914 u48 48) u112 112),Z751,Z751⟩,⟨(R (R Z1655 u92 92) u128 128),(R Z6106 u77 77),(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨(R Z2448 u112 112),(R Z6986 u92 92),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3683,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1087,(R Z5305 u87 87),Z1087,Z1087⟩,⟨Z1942,Z6372,Z1942,Z1942⟩,⟨(R u117 Z2751 117),(R Z7298 u77 77),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3882,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1302,(R (R Z5632 u48 48) u112 112),Z1302,Z1302⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6558,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2941 121),Z7657,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4472,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1542 78),Z5958,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2310,(R Z6834 u92 92),Z2310,Z2310⟩,(R u64 Z3171 64)⟩,⟨⟨Z790,(R (R Z5022 u48 48) u112 112),Z790,Z790⟩,⟨(R u106 Z1743 106),(R Z6170 u77 77),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2576,Z7073,Z2576,Z2576⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z5102,Z899,Z899⟩,⟨Z1816,(R Z6238 u77 77),Z1816,Z1816⟩,⟨Z2658,(R Z7181 u77 77),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z208 65),Z3739,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1126,(R (R Z5401 u48 48) u112 112),Z1126,Z1126⟩,⟨Z1978,Z6438,Z1978,Z1978⟩,⟨(R u53 Z2819 53),(R Z7384 u77 77),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4134,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R u91 Z1389 91) u92 92),Z5724,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨(R u106 Z2186 106),Z6642,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7721 u92 92),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z710,Z4648,Z710,Z710⟩,⟨(R u91 Z1586 91),Z6020,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6910,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3566,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z966 u87 87),(R (R Z5165 u48 48) u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1854 68),Z6294,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2705 120),Z7217,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z277,Z3799,Z277,Z277⟩,⟨Z1203,Z5536,Z1203,Z1203⟩,⟨Z2022,(R Z6493 u92 92),Z2022,Z2022⟩,⟨(R (R u120 Z2906 120) u128 128),(R Z7440 u92 92),(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4236 u87 87),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1471,(R (R Z5800 u48 48) u112 112),Z1471,Z1471⟩,⟨Z2220,Z6719,Z2220,Z2220⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7779,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z729,(R (R Z4672 u48 48) u112 112),Z729,Z729⟩,⟨Z1620,Z6069,Z1620,Z1620⟩,⟨Z2421,Z6936,Z2421,Z2421⟩,Z3351⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3632,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1012 68),(R Z5245 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1909 117),Z6334,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2738 117),Z7257,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3861,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),Z5597,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2060,Z6537,Z2060,Z2060⟩,⟨(R u57 Z2929 57),Z7483,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4422,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1513,(R (R Z5850 u48 48) u112 112),Z1513,Z1513⟩,⟨(R (R Z2268 u42 42) u48 48),Z6788,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3105⟩,⟨⟨(R Z755 u77 77),(R Z4936 u87 87),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨Z1659,Z6118,Z1659,Z1659⟩,⟨(R Z2452 u112 112),Z7003,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3388⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3690,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1098,Z5329,Z1098,Z1098⟩,⟨Z1952,Z6382,Z1952,Z1952⟩,⟨(R u53 Z2760 53),(R Z7303 u77 77),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3886,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1313,(R (R Z5637 u48 48) u112 112),Z1313,Z1313⟩,⟨(R u121 Z2128 121),Z6574,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2945 121),Z7682,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z694 78),Z4496,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u78 Z1546 78),Z5972,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2320,Z6848,Z2320,Z2320⟩,Z3183⟩,⟨⟨Z811,Z5035,Z811,Z811⟩,⟨(R u106 Z1755 106),Z6182,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2598,(R Z7084 u92 92),Z2598,Z2598⟩,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3470,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z854 65),(R (R Z5041 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,Z6200,Z1787,Z1787⟩,⟨Z2607,(R Z7126 u92 92),Z2607,Z2607⟩⟩,⟨⟨(R u68 Z171 68),Z3721,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1105,Z5351,Z1105,Z1105⟩,⟨Z1963,Z6404,Z1963,Z1963⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z7344 u77 77) u92 92),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z3927,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1337 u92 92),Z5652,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u106 Z2171 106),Z6594,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2953 57),(R Z7693 u92 92),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),(R (R Z4528 u48 48) u112 112),(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨Z1557,(R Z5986 u92 92),Z1557,Z1557⟩,⟨Z2342,Z6869,Z2342,Z2342⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z913,(R (R Z5120 u48 48) u112 112),Z913,Z913⟩,⟨(R u4 Z1827 4),(R Z6254 u77 77),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2668,Z7192,Z2668,Z2668⟩⟩,⟨⟨(R Z249 u14 14),Z3757,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1135,Z5416,Z1135,Z1135⟩,⟨Z1998,Z6454,Z1998,Z1998⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7402,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4182,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1407,(R (R Z5735 u48 48) u112 112),Z1407,Z1407⟩,⟨Z2194,Z6662,Z2194,Z2194⟩,⟨(R u57 Z3010 57),Z7739,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z715,(R (R Z4661 u48 48) u112 112),Z715,Z715⟩,⟨(R u91 Z1598 91),Z6042,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u78 Z2394 78),(R (R Z6921 u77 77) u92 92),(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R u64 (R (R Z3290 u48 48) u56 56) 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3583,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5177 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1863 68),(R Z6308 u92 92),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2716,(R Z7242 u92 92),Z2716,Z2716⟩⟩,⟨⟨Z304,Z3808,Z304,Z304⟩,⟨Z1222,(R (R Z5566 u48 48) u112 112),Z1222,Z1222⟩,⟨Z2027,(R Z6502 u92 92),Z2027,Z2027⟩,⟨(R (R u120 Z2911 120) u128 128),Z7449,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4258,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1497 u77 77),(R (R Z5821 u48 48) u112 112),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2225,Z6734,Z2225,Z2225⟩,⟨(R u64 Z3070 64),Z7797,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z738,Z4692,Z738,Z738⟩,⟨(R u64 Z1625 64),Z6082,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2441,Z6942,Z2441,Z2441⟩,Z3359⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3641,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z5285 u48 48) u87 87) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1924,Z6354,Z1924,Z1924⟩,⟨(R u117 Z2743 117),Z7268,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3875,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5617,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2078 u112 112),Z6546,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2934 121),Z7535,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z613,(R (R Z4444 u48 48) u112 112),Z613,Z613⟩,⟨(R u78 Z1534 78),Z5861,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u106 Z2282 106),Z6801,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4978,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u65 Z1700 65),Z6134,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7031,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3475,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R Z5071 u87 87),Z882,Z882⟩,⟨Z1796,Z6214,Z1796,Z1796⟩,⟨Z2623,Z7160,Z2623,Z2623⟩⟩,⟨⟨Z175,Z3729,Z175,Z175⟩,⟨Z1115,Z5368,Z1115,Z1115⟩,⟨Z1971,Z6410,Z1971,Z1971⟩,⟨(R u117 Z2785 117),(R Z7359 u77 77),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4080,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1378 91),(R (R Z5690 u48 48) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2177 106),Z6614,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7701 u92 92),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u78 (R Z703 u77 77) 78),(R (R Z4596 u48 48) u112 112),(R u78 (R Z703 u77 77) 78),(R u78 (R Z703 u77 77) 78)⟩,⟨Z1567,Z5994,Z1567,Z1567⟩,⟨(R Z2347 u77 77),Z6878,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3256⟩⟩,⟨⟨⟨Z35,Z3542,Z35,Z35⟩,⟨Z917,Z5136,Z917,Z917⟩,⟨(R u4 Z1834 4),(R Z6266 u77 77),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2693 120),Z7197,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R Z254 u14 14),Z3780,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1151,(R (R Z5514 u48 48) u112 112),Z1151,Z1151⟩,⟨Z2005,Z6466,Z2005,Z2005⟩,⟨(R u117 Z2846 117),Z7409,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z515,(R Z4202 u87 87),Z515,Z515⟩,⟨(R Z1418 u27 27),Z5745,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2204,Z6682,Z2204,Z2204⟩,⟨(R u121 Z3027 121),Z7756,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z719,(R (R Z4665 u48 48) u112 112),Z719,Z719⟩,⟨Z1611,Z6052,Z1611,Z1611⟩,⟨Z2414,(R Z6925 u77 77),Z2414,Z2414⟩,Z3323⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3591,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),Z5192,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1879 53),Z6314,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),Z7249,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z322,Z3833,Z322,Z322⟩,⟨(R u120 Z1228 120),(R (R Z5571 u48 48) u112 112),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z6514 u92 92),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u57 Z2918 57),Z7458,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4370,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1501,(R (R Z5838 u48 48) u112 112),Z1501,Z1501⟩,⟨Z2238,Z6755,Z2238,Z2238⟩,⟨Z3092,Z7812,Z3092,Z3092⟩⟩,⟨⟨Z748,Z4722,Z748,Z748⟩,⟨Z1640,Z6092,Z1640,Z1640⟩,⟨Z2445,Z6956,Z2445,Z2445⟩,Z3376⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3649,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5297 u48 48) u87 87) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1935,Z6366,Z1935,Z1935⟩,⟨(R u117 Z2748 117),Z7287,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3879,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1293,(R (R Z5625 u48 48) u112 112),Z1293,Z1293⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6553,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2938 121),Z7561,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z622 u14 14),Z4462,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1539,Z5872,Z1539,Z1539⟩,⟨Z2299,Z6825,Z2299,Z2299⟩,Z3158⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R Z5005 u48 48) u112 112),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1735,Z6154,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7049,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z891,Z5077,Z891,Z891⟩,⟨Z1813,Z6226,Z1813,Z1813⟩,⟨Z2645,(R Z7178 u77 77),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z188 1),Z3735,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1123,(R (R Z5397 u48 48) u112 112),Z1123,Z1123⟩,⟨Z1975,Z6426,Z1975,Z1975⟩,⟨(R u117 Z2789 117),(R Z7368 u77 77),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4118,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1386 91),(R (R Z5718 u48 48) u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2183 106),Z6630,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2979 121),(R Z7718 u92 92),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z707,Z4620,Z707,Z707⟩,⟨(R u91 Z1580 91),Z6010,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6907,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3548,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z945 91),Z5146,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1848 68),(R Z6282 u77 77),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2699 120),Z7209,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u78 Z268 78),Z3787,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1184,Z5530,Z1184,Z1184⟩,⟨Z2010,Z6482,Z2010,Z2010⟩,⟨(R u120 Z2898 120),(R Z7435 u92 92),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4220 u87 87),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1450,Z5795,Z1450,Z1450⟩,⟨Z2215,Z6702,Z2215,Z2215⟩,⟨(R u121 Z3037 121),Z7763,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z723,(R (R Z4669 u48 48) u112 112),Z723,Z723⟩,⟨Z1617,Z6061,Z1617,Z1617⟩,⟨Z2418,(R Z6929 u77 77),Z2418,Z2418⟩,Z3337⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3596,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1002 68),(R Z5233 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),Z6326,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),Z7253,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z332 u87 87),Z3840,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u57 Z1253 57),Z5586,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6526 u92 92),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z2926 57),Z7472,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4414,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1507,(R (R Z5844 u48 48) u112 112),Z1507,Z1507⟩,⟨Z2242,Z6779,Z2242,Z2242⟩,(R Z3102 u92 92)⟩,⟨⟨(R Z752 u77 77),(R Z4923 u87 87),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨(R Z1656 u128 128),Z6110,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2449 u112 112),(R Z6988 u92 92),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3384⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3684,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1088,(R Z5310 u87 87),Z1088,Z1088⟩,⟨Z1944,Z6374,Z1944,Z1944⟩,⟨(R u117 Z2752 117),(R Z7299 u77 77),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3883,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1305,(R (R Z5633 u48 48) u112 112),Z1305,Z1305⟩,⟨(R u121 Z2121 121),Z6561,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),Z7661,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4486 u48 48) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u78 Z1543 78),Z5962,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2316,(R Z6835 u92 92),Z2316,Z2316⟩,(R u64 Z3172 64)⟩,⟨⟨(R u78 Z796 78),Z5027,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u106 Z1746 106),Z6174,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2581,Z7076,Z2581,Z2581⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,Z5104,Z901,Z901⟩,⟨Z1817,(R Z6242 u77 77),Z1817,Z1817⟩,⟨Z2660,(R Z7182 u77 77),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z213 65),Z3741,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1127,(R (R Z5402 u48 48) u112 112),Z1127,Z1127⟩,⟨Z1984,Z6440,Z1984,Z1984⟩,⟨(R u53 Z2820 53),(R Z7389 u77 77),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4144,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R u91 Z1390 91) u92 92),(R (R Z5725 u48 48) u112 112),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨(R u106 Z2187 106),Z6644,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2999,(R Z7727 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z711,(R (R Z4650 u48 48) u112 112),Z711,Z711⟩,⟨Z1589,Z6022,Z1589,Z1589⟩,⟨(R u78 Z2383 78),Z6911,(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3568,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,Z5171,Z970,Z970⟩,⟨(R u68 Z1857 68),Z6296,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2706,Z7228,Z2706,Z2706⟩⟩,⟨⟨Z281,Z3800,Z281,Z281⟩,⟨(R Z1207 u56 56),Z5540,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2023,(R Z6494 u92 92),Z2023,Z2023⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z7441 u92 92),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z541,(R Z4246 u87 87),Z541,Z541⟩,⟨Z1472,(R (R Z5801 u48 48) u112 112),Z1472,Z1472⟩,⟨Z2221,Z6721,Z2221,Z2221⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7784,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z730,Z4674,Z730,Z730⟩,⟨(R u64 Z1621 64),Z6070,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R Z2423 u48 48),Z6937,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3352⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3633,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1015 68),(R Z5246 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1911 117),Z6338,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2739 117),Z7259,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3866,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),Z5599,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2062 120),Z6538,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2930 121),(R Z7512 u92 92),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4424,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1515,(R (R Z5851 u48 48) u112 112),Z1515,Z1515⟩,⟨(R u106 Z2270 106),Z6789,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z756,(R (R Z4945 u48 48) u112 112),Z756,Z756⟩,⟨(R u1 Z1663 1),Z6122,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,Z7004,Z2507,Z2507⟩,Z3390⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3691,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1100,(R (R Z5333 u48 48) u112 112),Z1100,Z1100⟩,⟨Z1954,Z6386,Z1954,Z1954⟩,⟨(R u53 Z2761 53),(R Z7304 u77 77),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3887,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1322,Z5638,Z1322,Z1322⟩,⟨(R u106 Z2163 106),Z6576,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u57 Z2947 57),(R Z7688 u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4508,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1548,Z5974,Z1548,Z1548⟩,⟨Z2321,Z6852,Z2321,Z2321⟩,(R Z3205 u128 128)⟩,⟨⟨(R u1 Z814 1),(R (R Z5036 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,Z6186,Z1761,Z1761⟩,⟨Z2600,Z7086,Z2600,Z2600⟩,Z3446⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29055 ok29055)
