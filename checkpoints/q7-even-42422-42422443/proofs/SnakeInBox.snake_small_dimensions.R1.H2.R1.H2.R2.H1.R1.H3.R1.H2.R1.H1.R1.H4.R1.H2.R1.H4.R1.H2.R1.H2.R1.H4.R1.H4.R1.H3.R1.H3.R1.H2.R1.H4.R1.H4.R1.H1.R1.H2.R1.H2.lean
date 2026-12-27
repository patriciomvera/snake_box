import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s39000 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244337) (lf 6789122477532624715798) (lf 90117)) (node (lf 7046766629) (lf 981902375437156438) (lf 999907975236386886) (lf 7046766629)) (node (lf 1486237360089219082) (lf 8412724202890844700724) (lf 1486237360089219082) (lf 1486237360089219082)) (node (lf 893027) (lf 1022439171941974048) (lf 893027) (lf 893027))) (node (node (lf 1384601) (lf 3293533) (lf 855780696558796826) (lf 1384601)) (node (lf 97318524477583) (lf 1144040757645852677) (lf 97318524477583) (lf 97318524477583)) (node (lf 14497235140) (lf 9150548933142830039098) (lf 14497235140) (lf 14497235140)) (node (lf 132506789224625) (lf 1022431477910601798) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 945853788618670227) (lf 810742494416699397) (lf 999887084515459104) (lf 945853788618670227)) (node (lf 101167217918116) (lf 8265105209906579554348) (lf 101167217918116) (lf 101167217918116)) (node (lf 104576584816600607743361050) (lf 9372026973210245202010) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 66527500640313) (lf 6124994650483552600078) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6509830169) (lf 1008905281503756340) (lf 999895880608219184) (lf 6509830169)) (node (lf 1564833) (lf 8265105211006091182126) (lf 1564833) (lf 1564833)) (node (lf 57731139018789) (lf 124804099702798) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195139) (lf 828744798566531092) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597573) (lf 3359035) (lf 7305658333195195957270) (lf 1597573)) (node (lf 3154485291) (lf 1008926172224684122) (lf 3154485291) (lf 3154485291)) (node (lf 16040730767) (lf 9298239976024551850036) (lf 16040730767) (lf 16040730767)) (node (lf 1958059) (lf 124805710315558) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 3539303) (lf 8191093047033168429088) (lf 1155085)) (node (lf 26941189365777) (lf 1135043454599921784) (lf 26941189365777) (lf 26941189365777)) (node (lf 119311441748167) (lf 8855464078357723643962) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007219) (lf 6493893502061884063756) (lf 2007219) (lf 2007219))) (node (node (lf 1677910037) (lf 1026915281966759980) (lf 7674674287159932289060) (lf 1677910037)) (node (lf 66524279136297) (lf 9150593961442522431532) (lf 66524279136297) (lf 66524279136297)) (node (lf 8523620447) (lf 9298276029010826690656) (lf 8523620447) (lf 8523620447)) (node (lf 16712016089) (lf 8191048001141289992206) (lf 16712016089) (lf 16712016089))) (node (node (lf 12013887651) (lf 1144013270459334708) (lf 104465953161272) (lf 12013887651)) (node (lf 11953940559313576148996) (lf 9298167915131978907694) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 6644269076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326217) (lf 1044923081459761172) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1351813) (lf 3342661) (lf 8191183113528157863958) (lf 1351813)) (node (lf 33538393350187) (lf 1026943869403299936) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396716473473078722576) (lf 1026938369496236086) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 15906676909) (lf 1044959919931719728) (lf 15906676909) (lf 15906676909))) (node (node (lf 783705509597364358) (lf 3391859) (lf 828750296393383968) (lf 783705509597364358)) (node (lf 16174686381) (lf 9297942734051098345516) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061472918) (lf 8855419057754612645974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566517) (lf 855771899526119436) (lf 8389566517) (lf 8389566517))) (node (node (lf 972878685320454294) (lf 95666437537838) (lf 7969786164642314584102) (lf 972878685320454294)) (node (lf 1531963) (lf 9372062976718496792620) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 9298276032309361573990) (lf 53332690051153) (lf 53332690051153)) (node (lf 68726792364093) (lf 855780695753490446) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 125906229502117) (lf 131950321729590) (lf 8560289150480558047288) (lf 125906229502117)) (node (lf 12027736550504451858438) (lf 9372080992216517935150) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66527500755045) (lf 124807321665558) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162391) (lf 96763197653012) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598033) (lf 3490135) (lf 8560181045397803286550) (lf 598033)) (node (lf 792728653582860428) (lf 1080989262411497479) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839151171) (lf 1117018059967332406) (lf 5839151171) (lf 5839151171)) (node (lf 16040911023) (lf 124808529051708) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 3391869) (lf 104464342810656) (lf 10805715085)) (node (lf 837768498751226002) (lf 1008900880973873196) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16711885015) (lf 9372081014206750490710) (lf 16711885015) (lf 16711885015)) (node (lf 8523800679) (lf 8191147079233580695564) (lf 8523800679) (lf 8523800679))) (node (node (lf 1310860) (lf 1116988374160179246) (lf 8560181054193896308774) (lf 1310860)) (node (lf 33539064504365) (lf 1026916379263418414) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321425) (lf 1022418279878557708) (lf 15101321425) (lf 15101321425)) (node (lf 17114718399) (lf 972881982646845454) (lf 17114718399) (lf 17114718399))) (node (node (lf 88859811120685952419553286) (lf 1008908580172857402) (lf 936857586895552582) (lf 88859811120685952419553286)) (node (lf 7047028805) (lf 9150422829054728552500) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404901) (lf 1130525562596212762) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260709) (lf 999906875724562452) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155655) (lf 3424565) (lf 7674566193072293806102) (lf 155655)) (node (lf 11342766245) (lf 1026938371710943318) (lf 999913472794525776) (lf 11342766245)) (node (lf 15906414733) (lf 9298167918430513791028) (lf 15906414733) (lf 15906414733)) (node (lf 909387) (lf 1022413883442593828) (lf 909387) (lf 909387))) (node (node (lf 1138699) (lf 3408225) (lf 104463939895322) (lf 1138699)) (node (lf 105015105904783) (lf 1117024657037197317) (lf 105015105904783) (lf 105015105904783)) (node (lf 16376332484) (lf 8486484160886587736122) (lf 16376332484) (lf 16376332484)) (node (lf 958547) (lf 1130522267685158992) (lf 958547) (lf 958547))) (node (node (lf 1243022085866012676) (lf 94566925910060) (lf 8191102056431446442020) (lf 1243022085866012676)) (node (lf 134152566751396) (lf 9298122878036193493036) (lf 134152566751396) (lf 134152566751396)) (node (lf 137453853434010) (lf 8486529217773582450784) (lf 137453853434010) (lf 137453853434010)) (node (lf 16712130793) (lf 855766402102116366) (lf 16712130793) (lf 16712130793))) (node (node (lf 15100813465) (lf 1035926879402246196) (lf 104465416552496) (lf 15100813465)) (node (lf 1450145) (lf 9371909855430677545006) (lf 1450145) (lf 1450145)) (node (lf 130307766132933) (lf 1022431474152505358) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326211) (lf 999881586956746772) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3506491) (lf 792716001816215574) (lf 1204363)) (node (lf 3959775243) (lf 1035947769988956250) (lf 3959775243) (lf 3959775243)) (node (lf 130856783577286) (lf 9372080995515052818484) (lf 130856783577286) (lf 130856783577286)) (node (lf 1941613) (lf 124805710577702) (lf 1941613) (lf 1941613))) (node (node (lf 1206988890464952324) (lf 3260777) (lf 7231871362397781671968) (lf 1206988890464952324)) (node (lf 62125695672361) (lf 1144050653854679160) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415303) (lf 9150620990736868098106) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 7674485122781442850828) (lf 2023603) (lf 2023603))) (node (node (lf 2214797333) (lf 1080958477495304236) (lf 936838887815741476) (lf 2214797333)) (node (lf 11511025036863824265240) (lf 8855464070661142249516) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 8523604055) (lf 9150621013826612281444) (lf 8523604055) (lf 8523604055)) (node (lf 9187586568371679461560) (lf 855771899660337166) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 29140078370853) (lf 117656804573238) (lf 1044936275599523896) (lf 29140078370853)) (node (lf 1614019) (lf 9150611976940543574062) (lf 1614019) (lf 1614019)) (node (lf 135805324288199) (lf 124808529051668) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260685) (lf 104464610787348) (lf 3260685) (lf 3260685)))) (node (node (node (lf 188423) (lf 3260743) (lf 82469546590230) (lf 188423)) (node (lf 33538393350157) (lf 1117015860944044037) (lf 33538393350157) (lf 33538393350157)) (node (lf 1974481) (lf 1026940568519524406) (lf 1974481) (lf 1974481)) (node (lf 1957999) (lf 1022425979412856888) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 3539315) (lf 7969822190140798730272) (lf 3288473615)) (node (lf 1466419) (lf 7896017206044386557996) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 8855446079352376918102) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712114357) (lf 6789140486433576091660) (lf 16712114357) (lf 16712114357))) (node (node (lf 12550627475) (lf 981880382318559237) (lf 855785095410679846) (lf 12550627475)) (node (lf 11585104750433446215706) (lf 8043591159733843034158) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 53332689952801) (lf 9372063014101892137072) (lf 53332689952801) (lf 53332689952801)) (node (lf 14020088513050138345532) (lf 8191147080333092323342) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8412526040113556504708) (lf 136347495350279) (lf 12751437884) (lf 8412526040113556504708)) (node (lf 14430036163) (lf 1008905279020384308) (lf 14430036163) (lf 14430036163)) (node (lf 62129454243881) (lf 124804636835862) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408159) (lf 936849882931986452) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605869320014184452) (lf 3227993) (lf 8560262110191096102934) (lf 79791760605869320014184452)) (node (lf 1062944631225090188) (lf 1135032459349426276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761491) (lf 1144040757645852726) (lf 1761491) (lf 1761491)) (node (lf 1974385) (lf 138003608223804) (lf 1974385) (lf 1974385))) (node (node (lf 14027071633) (lf 3506557) (lf 8191237162221244547104) (lf 14027071633)) (node (lf 33538661834789) (lf 1135001672419295276) (lf 33538661834789) (lf 33538661834789)) (node (lf 15101272217) (lf 9298167939321234718810) (lf 15101272217) (lf 15101272217)) (node (lf 7986798647) (lf 972854491232043020) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214780943) (lf 1144009971790233646) (lf 8560262118987189125158) (lf 2214780943)) (node (lf 1423171021246464044) (lf 1135002771930923054) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 15101272225) (lf 1022425976460066828) (lf 15101272225) (lf 15101272225)) (node (lf 17114800353) (lf 8191237152325639897102) (lf 17114800353) (lf 17114800353))) (node (node (lf 783718705347707014) (lf 1035930177802911802) (lf 999913479236993104) (lf 783718705347707014)) (node (lf 13490512069) (lf 8265105214304626065460) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803301) (lf 1022413883174158368) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227943) (lf 122052099670036) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286731) (lf 3424567) (lf 8560009908611962896406) (lf 286731)) (node (lf 11879653541) (lf 1080981567239487574) (lf 11879653541) (lf 11879653541)) (node (lf 15839395980) (lf 9150611980239078457396) (lf 15839395980) (lf 15839395980)) (node (lf 614443) (lf 124807321780260) (lf 614443) (lf 614443))) (node (node (lf 1812062219) (lf 3375461) (lf 999903581216423962) (lf 1812062219)) (node (lf 7010555477762724118670) (lf 1135039055815114757) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775720983) (lf 9371927876426256826426) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 1044959922079203408) (lf 974899) (lf 974899))) (node (node (lf 5838675991) (lf 963864884028997637) (lf 855780697229885476) (lf 5838675991)) (node (lf 11437512781245968695334) (lf 8486484153190006341676) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 191321466445914) (lf 9371972933313251541088) (lf 191321466445914) (lf 191321466445914)) (node (lf 136905775456441) (lf 7969669057857863204878) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1335331) (lf 1116991672560844852) (lf 7969885249331675054128) (lf 1335331)) (node (lf 5570601027) (lf 8855419035764380090414) (lf 5570601027) (lf 5570601027)) (node (lf 9003074085041039229124) (lf 1044959917650018318) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3514795) (lf 747685501624123412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3309885) (lf 7674638250666331865110) (lf 1597587)) (node (lf 11611234443) (lf 1080983766396960858) (lf 11611234443) (lf 11611234443)) (node (lf 130856783495310) (lf 1026922976333217846) (lf 130856783495310) (lf 130856783495310)) (node (lf 8389501029) (lf 96763667513392) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187981) (lf 3457387) (lf 6789194540624220913696) (lf 1187981)) (node (lf 11216124826914660876304) (lf 783720896786710572) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 118211661586583) (lf 9298239979323086733370) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859763) (lf 104463000043532) (lf 1859763) (lf 1859763))) (node (node (lf 5972959257) (lf 1116987274648551468) (lf 999903581887512612) (lf 5972959257)) (node (lf 12416622761) (lf 8855473077860397006892) (lf 12416622761) (lf 12416622761)) (node (lf 17114603743) (lf 9298240002412830916708) (lf 17114603743) (lf 17114603743)) (node (lf 1007675) (lf 720654011879129102) (lf 1007675) (lf 1007675))) (node (node (lf 88255274414891845003001860) (lf 123151745204231) (lf 8191237175415384080440) (lf 88255274414891845003001860)) (node (lf 15369576645) (lf 9150620984139798331438) (lf 15369576645) (lf 15369576645)) (node (lf 135805189808295) (lf 127558583386132) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244303) (lf 1044925280483049492) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1237127) (lf 3211601) (lf 972881983183716374) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 1135030260326170720) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16174948497) (lf 1144034160575987766) (lf 16174948497) (lf 16174948497)) (node (lf 8523735143) (lf 1130525564609478712) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957261) (lf 3424633) (lf 936836688792485920) (lf 5435957261)) (node (lf 3691405347) (lf 8486313016404165951532) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769369) (lf 9150611998930776129622) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007269) (lf 8191093036038052151308) (lf 2007269) (lf 2007269))) (node (node (lf 14698373275) (lf 1008901982968873006) (lf 91265639612454) (lf 14698373275)) (node (lf 105015911276699) (lf 8855247898978539700270) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287299617) (lf 1022395190134030348) (lf 53332287299617) (lf 53332287299617)) (node (lf 14093884496544902529118) (lf 8560117990604973473806) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 56628003282983) (lf 138546787041287) (lf 972891874627551292) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 1135006070465806388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227497) (lf 1022405086678351898) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211553) (lf 114354578489364) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646727) (lf 3359067) (lf 6493974574551758274586) (lf 1646727)) (node (lf 11142328842871013457958) (lf 1144039658134208519) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 14698602707) (lf 1135043453861691446) (lf 14698602707) (lf 14698602707)) (node (lf 13577312605488510795824) (lf 124808529952848) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1543675923) (lf 3408255) (lf 8560181050895361425440) (lf 1543675923)) (node (lf 31339638464533) (lf 8264979109117012951084) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 9298185953719744233562) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 675618010907705358) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375563287) (lf 98965106638900) (lf 8191183127821809025072) (lf 6375563287)) (node (lf 17114325179) (lf 8264979110216524578862) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 124804099375118) (lf 843875) (lf 843875)) (node (lf 2072825) (lf 8560226076996030562318) (lf 2072825) (lf 2072825))) (node (node (lf 1035923583015338118) (lf 1080966174210916410) (lf 1044953873557291096) (lf 1035923583015338118)) (node (lf 14027399365) (lf 9371909858729212428340) (lf 14027399365) (lf 14027399365)) (node (lf 136904835899561) (lf 124807321747488) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375405) (lf 6493947550754970746902) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 7674584207470803320854) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 1135024762768031830) (lf 15637815465) (lf 15637815465)) (node (lf 16040730823) (lf 9150620987438333214772) (lf 16040730823) (lf 16040730823)) (node (lf 2056429) (lf 1044959919126413348) (lf 2056429) (lf 2056429))) (node (node (lf 10403045515) (lf 3359079) (lf 6493992592248802672672) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 1144046255204073477) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151126) (lf 9150593969139103825978) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023669) (lf 127558583386204) (lf 2023669) (lf 2023669))) (node (node (lf 963853893275631750) (lf 1008900883457245228) (lf 8560081973902582349860) (lf 963853893275631750)) (node (lf 1515577) (lf 9371927868729675431980) (lf 1515577) (lf 1515577)) (node (lf 69825498701915) (lf 9371981940512506298464) (lf 69825498701915) (lf 69825498701915)) (node (lf 16712114361) (lf 5903651735997144842254) (lf 16712114361) (lf 16712114361))) (node (node (lf 11476967587) (lf 1135006070465789959) (lf 972874282710007856) (lf 11476967587)) (node (lf 14161600707) (lf 8412724199592309817390) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 124805575901204) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211529) (lf 104464342319124) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3195205) (lf 8560081966206000955414) (lf 172037)) (node (lf 12550758563) (lf 1135026961925505114) (lf 12550758563) (lf 12550758563)) (node (lf 1513271053890756680) (lf 1135009369000722486) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1974509) (lf 1022425978875985968) (lf 1974509) (lf 1974509))) (node (node (lf 3154239499) (lf 3441009) (lf 7969786161343779700768) (lf 3154239499)) (node (lf 11879702673) (lf 8264925065921484406828) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061571270) (lf 9372080998813587701818) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389599349) (lf 6789077436038792790028) (lf 8389599349) (lf 8389599349))) (node (node (lf 14563877015) (lf 1135001673158066220) (lf 8191327236412815376420) (lf 14563877015)) (node (lf 136901614280857) (lf 9150666019036560490540) (lf 136901614280857) (lf 136901614280857)) (node (lf 17114587351) (lf 9372081021903331885156) (lf 17114587351) (lf 17114587351)) (node (lf 2056379) (lf 8191093037137563779086) (lf 2056379) (lf 2056379))) (node (node (lf 125906229436579) (lf 125351036895239) (lf 8191327247407931654200) (lf 125906229436579)) (node (lf 56630687899719) (lf 9298239972726016966702) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 1022418280549646358) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227925) (lf 828759092217905172) (lf 3227925) (lf 3227925)))) (node (node (node (lf 204807) (lf 3342673) (lf 8191237156723686408214) (lf 204807)) (node (lf 97318390243469) (lf 1144037459110920199) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206673) (lf 1135030259721961526) (lf 15101206673) (lf 15101206673)) (node (lf 1974511) (lf 107758783856700) (lf 1974511) (lf 1974511))) (node (node (lf 9731956877) (lf 3539321) (lf 882809991307231264) (lf 9731956877)) (node (lf 12148170915) (lf 9371756731943835041836) (lf 12148170915) (lf 12148170915)) (node (lf 103972048137830297584074776) (lf 9298239994716249522262) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523817079) (lf 792710504258076684) (lf 8523817079) (lf 8523817079))) (node (node (lf 10738679948) (lf 1035923580867362862) (lf 104464745463846) (lf 10738679948)) (node (lf 1126004372998078618) (lf 837765192095285294) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12986944728738332016672) (lf 1022405085738827788) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 14093884496544902529118) (lf 999877188910546958) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 56628540203047) (lf 963872583899070522) (lf 1044953867785797692) (lf 56628540203047)) (node (lf 5973286983) (lf 8264979113515059462196) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642281) (lf 1022425977399590938) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522851) (lf 114361960628244) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1646725) (lf 3539291) (lf 8191075029336124031002) (lf 1646725)) (node (lf 11142328842320922066958) (lf 1080990363466727526) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14698569875) (lf 8265105217603160948794) (lf 14698569875) (lf 14698569875)) (node (lf 16175177961) (lf 122058542178398) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013723795) (lf 3539327) (lf 8560226086891635212320) (lf 12013723795)) (node (lf 93091568007182266614972436) (lf 9150422824656682041388) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 50033349713947) (lf 9298194960918998990938) (lf 50033349713947) (lf 50033349713947)) (node (lf 1144050661371723990) (lf 936826793187508238) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 1288081172622163982) (lf 963869285229969460) (lf 891809487940714544) (lf 1288081172622163982)) (node (lf 12819308705) (lf 9150422825756193669166) (lf 12819308705) (lf 12819308705)) (node (lf 1892579) (lf 1022408384407977998) (lf 1892579) (lf 1892579)) (node (lf 2040033) (lf 1044913185855602702) (lf 2040033) (lf 2040033))) (node (node (lf 3825541159) (lf 1135009369739460666) (lf 8560181070686570725444) (lf 3825541159)) (node (lf 15638077641) (lf 8855419039062914973748) (lf 15638077641) (lf 15638077641)) (node (lf 9150634525732254580904) (lf 1130517866417356832) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440943) (lf 8191048005539336503318) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155653) (lf 3260721) (lf 720658407778156566) (lf 155653)) (node (lf 3825606697) (lf 981902375571374166) (lf 1044943972181180486) (lf 3825606697)) (node (lf 15906513093) (lf 8486511179185817124916) (lf 15906513093) (lf 15906513093)) (node (lf 893003) (lf 1130525562998865952) (lf 893003) (lf 893003))) (node (node (lf 1646745) (lf 3342685) (lf 8191147086930162090010) (lf 1646745)) (node (lf 105015240155279) (lf 1144040758115811430) (lf 105015240155279) (lf 105015240155279)) (node (lf 16376332498) (lf 9298122885732774887482) (lf 16376332498) (lf 16376332498)) (node (lf 16174948529) (lf 124807858061382) (lf 16174948529) (lf 16174948529))) (node (node (lf 10182836929063844724740) (lf 810742499852582956) (lf 1044923081460252704) (lf 10182836929063844724740)) (node (lf 1098979476296319140) (lf 8412679162496524402732) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 104576584825607806998102042) (lf 9298276025712291807322) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496543863466164312) (lf 6493929531958414721038) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6509830161) (lf 1026919680013271092) (lf 1044931877553012784) (lf 6509830161)) (node (lf 12416589985) (lf 8855401021365870575662) (lf 12416589985) (lf 12416589985)) (node (lf 107598678076773038304280644) (lf 124807321600014) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260675) (lf 82467398795284) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1138823) (lf 3391803) (lf 7674593214670058078230) (lf 1138823)) (node (lf 3959791659) (lf 1008926172358901850) (lf 3959791659) (lf 3959791659)) (node (lf 14966907023) (lf 9372026952319524274228) (lf 14966907023) (lf 14966907023)) (node (lf 1859755) (lf 124807321796646) (lf 1859755) (lf 1859755))) (node (node (lf 9887652990688889487364) (lf 3178857) (lf 8560027928508030550048) (lf 9887652990688889487364)) (node (lf 62125695688749) (lf 1144050653250650117) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110881991) (lf 9298185936127558189114) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056439) (lf 6789041407241773760524) (lf 2056439) (lf 2056439))) (node (node (lf 2214797335) (lf 1026915279751708679) (lf 828752497564123172) (lf 2214797335)) (node (lf 66524279136281) (lf 9298167914032467279916) (lf 66524279136281) (lf 66524279136281)) (node (lf 69825364451415) (lf 9372063005305799114848) (lf 69825364451415) (lf 69825364451415)) (node (lf 16712016057) (lf 6493974567954688507918) (lf 16712016057) (lf 16712016057))) (node (node (lf 8338730055520019054755) (lf 102263507337270) (lf 936849882932019256) (lf 8338730055520019054755)) (node (lf 1459221259480481796) (lf 9371954891426951331886) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 108203214782563297027211302) (lf 15234203668) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178765) (lf 792723697592205332) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1613957) (lf 3162439) (lf 8560117995003019984918) (lf 1613957)) (node (lf 33538124898341) (lf 1035951068523839584) (lf 33538124898341) (lf 33538124898341)) (node (lf 12396716473473078722576) (lf 1080981565829988406) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2072813) (lf 101161714024504) (lf 2072813) (lf 2072813))) (node (node (lf 1187857) (lf 3424627) (lf 855785095008026656) (lf 1187857)) (node (lf 16174686377) (lf 9371729710346070769708) (lf 16174686377) (lf 16174686377)) (node (lf 9076798001593970114710) (lf 9150566962934502342742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 7674566187574735667212) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 837765197128482862) (lf 8191147093527231856678) (lf 1269787)) (node (lf 33539064487963) (lf 9372080991117006307372) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332690051105) (lf 9372063008604333998182) (lf 53332690051105) (lf 53332690051105)) (node (lf 14020088513050675347548) (lf 7674638246268285353998) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6641602578041397330052) (lf 131948911968263) (lf 108864402407484) (lf 6641602578041397330052)) (node (lf 12027736550504384708614) (lf 837768490630168628) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 57731273498697) (lf 1022425977131155478) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211543) (lf 999895880608120852) (lf 3211543) (lf 3211543)))) (node (node (node (lf 335897) (lf 3539287) (lf 8191291199919214952470) (lf 335897)) (node (lf 1062946280693907620) (lf 1080989263955099748) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5839151123) (lf 1135032458745249846) (lf 5839151123) (lf 5839151123)) (node (lf 2089199) (lf 118753900298300) (lf 2089199) (lf 2089199))) (node (node (lf 11879456909) (lf 3416479) (lf 999903581619077152) (lf 11879456909)) (node (lf 1482805) (lf 1026915279751790636) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 8486511200076538052698) (lf 14564384921) (lf 14564384921)) (node (lf 8523800663) (lf 8560081960708442816524) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214813719) (lf 1135002772535476270) (lf 8191291208715307974694) (lf 2214813719)) (node (lf 68723570860085) (lf 1035923578652377134) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321377) (lf 76972458213388) (lf 15101321377) (lf 15101321377)) (node (lf 17114587327) (lf 104463134851086) (lf 17114587327) (lf 17114587327))) (node (node (lf 96218610196643) (lf 1026922978548154426) (lf 999907981678854214) (lf 96218610196643)) (node (lf 5973352521) (lf 9297996781644673400884) (lf 5973352521) (lf 5973352521)) (node (lf 136904835916005) (lf 1044959918455324698) (lf 136904835916005) (lf 136904835916005)) (node (lf 3309861) (lf 999913472794427412) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286727) (lf 3473717) (lf 7969714098252183502870) (lf 286727)) (node (lf 11879653543) (lf 1026938371845161046) (lf 1044949469739319376) (lf 11879653543)) (node (lf 15839396036) (lf 9371954894725486215220) (lf 15839396036) (lf 15839396036)) (node (lf 909355) (lf 1022418281489170468) (lf 909355) (lf 909355))) (node (node (lf 1006739467) (lf 3473761) (lf 999883785980313626) (lf 1006739467)) (node (lf 105015105872015) (lf 1117024657909678192) (lf 105015105872015) (lf 105015105872015)) (node (lf 1761367) (lf 8855419042361449857082) (lf 1761367) (lf 1761367)) (node (lf 958515) (lf 124808529150032) (lf 958515) (lf 958515))) (node (node (lf 1243022086067363844) (lf 837764092583575557) (lf 8560036937906308562980) (lf 1243022086067363844)) (node (lf 134152768102564) (lf 9371909854331165917228) (lf 134152768102564) (lf 134152768102564)) (node (lf 137453652033690) (lf 8855464099248444571744) (lf 137453652033690) (lf 137453652033690)) (node (lf 16712130777) (lf 7231799294908138962958) (lf 16712130777) (lf 16712130777))) (node (node (lf 1319057) (lf 1080962875541815348) (lf 999903582692818992) (lf 1319057)) (node (lf 104465954111648) (lf 8265123225404600696878) (lf 104465954111648) (lf 104465954111648)) (node (lf 134705812644037) (lf 124804099964942) (lf 134705812644037) (lf 134705812644037)) (node (lf 3416479) (lf 1044917583901540372) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3522875) (lf 855780696290361366) (lf 1335435)) (node (lf 11745468587) (lf 1035947770123173978) (lf 11745468587) (lf 11745468587)) (node (lf 122059750949006) (lf 963872580610506806) (lf 122059750949006) (lf 122059750949006)) (node (lf 7584194661) (lf 1130525563401519142) (lf 7584194661) (lf 7584194661))) (node (node (lf 11610988683) (lf 3309929) (lf 7674593220167616217120) (lf 11610988683)) (node (lf 62125695672337) (lf 1144052852743716988) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441649815) (lf 9298194943326812946490) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 738667307118788620) (lf 2056403) (lf 2056403))) (node (node (lf 3825410069) (lf 1080958476085460999) (lf 972867685371576356) (lf 3825410069)) (node (lf 11511308765289750364184) (lf 9150611975841031946284) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 123710025195735) (lf 9298194966416557129828) (lf 123710025195735) (lf 123710025195735)) (node (lf 1024123) (lf 7231844330904412749838) (lf 1024123) (lf 1024123))) (node (node (lf 55528894341157) (lf 119855693643830) (lf 936853188446388280) (lf 55528894341157)) (node (lf 15369543875) (lf 9298185929530488422446) (lf 15369543875) (lf 15369543875)) (node (lf 135805324288167) (lf 138002668584980) (lf 135805324288167) (lf 135805324288167)) (node (lf 3326221) (lf 882795691481792532) (lf 3326221) (lf 3326221)))) (node (node (node (lf 319495) (lf 3293511) (lf 999881586957058070) (lf 319495)) (node (lf 33538124849165) (lf 1117015861816655968) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712273) (lf 1080983764853276726) (lf 1712273) (lf 1712273)) (node (lf 7584211047) (lf 1022431476971077688) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957263) (lf 3252619) (lf 8191183119025716002848) (lf 5435957263)) (node (lf 3691421747) (lf 8043591158634331406380) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882121) (lf 9150593984532266614870) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980549861) (lf 7231862344203410636812) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111123) (lf 981880385204600878) (lf 8191183122324250886182) (lf 14698111123)) (node (lf 94905178115550791936065562) (lf 8264952088618760306734) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555800657) (lf 9372081028500401651824) (lf 53332555800657) (lf 53332555800657)) (node (lf 114852565098911132447113276) (lf 8560081961807954444302) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412526040113757855876) (lf 136348502523958) (lf 122058542137404) (lf 8412526040113757855876)) (node (lf 15503777987) (lf 1026919677798301748) (lf 15503777987) (lf 15503777987)) (node (lf 66527500755017) (lf 1022439171270885398) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440927) (lf 999900278654697492) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1187975) (lf 3277145) (lf 999881586957320214) (lf 1187975)) (node (lf 1062946280693858444) (lf 1135032459483644004) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794259) (lf 1117024657037197366) (lf 1794259) (lf 1794259)) (node (lf 62129454063665) (lf 127550328954940) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14027202705) (lf 3539325) (lf 8560172043696106668064) (lf 14027202705)) (node (lf 33538930286629) (lf 1144008871808253996) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711885001) (lf 9371954915616207143002) (lf 16711885001) (lf 16711885001)) (node (lf 7986667575) (lf 999876089398919180) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375612439) (lf 1144009971319816199) (lf 1044926379995136038) (lf 6375612439)) (node (lf 1423205656064114732) (lf 1144009971319881774) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 15101206689) (lf 124803965747212) (lf 15101206689) (lf 15101206689)) (node (lf 2089209) (lf 8560172033800502018062) (lf 2089209) (lf 2089209))) (node (node (lf 8486285992611741450374) (lf 1035930175722176519) (lf 1044949475510779984) (lf 8486285992611741450374)) (node (lf 14027399367) (lf 8855401024664405458996) (lf 14027399367) (lf 14027399367)) (node (lf 132506789388489) (lf 1022418281220735008) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260711) (lf 127550328897556) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548875) (lf 3473719) (lf 6789140491931134230550) (lf 548875)) (node (lf 12416524453) (lf 1080981567373705302) (lf 12416524453) (lf 12416524453)) (node (lf 15839297676) (lf 9298185932829023305780) (lf 15839297676) (lf 15839297676)) (node (lf 109412288176133264657432618) (lf 1022425978070679588) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9597722763) (lf 3391845) (lf 1044939577490210842) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 1135039056419192944) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 8412724206189379584058) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 1130525566756962392) (lf 811059) (lf 811059))) (node (node (lf 5838921751) (lf 963864887317676076) (lf 7969786163542802956324) (lf 5838921751)) (node (lf 11437512781245968695318) (lf 8855419034664868462636) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 191323345518685) (lf 8855473106447699329120) (lf 191323345518685) (lf 191323345518685)) (node (lf 136905775325369) (lf 675618015605342222) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2617548835) (lf 1116991671687872519) (lf 7969930285327948841008) (lf 2617548835)) (node (lf 5033746499) (lf 9150566940944269787182) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229092) (lf 124804636262420) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3547567) (lf 792721498568917012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3350935) (lf 7969786155846221561878) (lf 1597603)) (node (lf 11745452195) (lf 1117012563415990362) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 1035930175722176566) (lf 1712209) (lf 1712209)) (node (lf 7315693613) (lf 124806381404208) (lf 7315693613) (lf 7315693613))) (node (node (lf 1417357) (lf 3285391) (lf 792721499374354464) (lf 1417357)) (node (lf 11879702701) (lf 6862972516317008347180) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068487) (lf 9372026955618059157562) (lf 135804653068487) (lf 135804653068487)) (node (lf 1728691) (lf 6051207673089068548108) (lf 1728691) (lf 1728691))) (node (node (lf 5973155865) (lf 1135001672419213317) (lf 1044939578161299492) (lf 5973155865)) (node (lf 12416622745) (lf 9150620983040286703660) (lf 12416622745) (lf 12416622745)) (node (lf 14967070935) (lf 9372026978707803340900) (lf 14967070935) (lf 14967070935)) (node (lf 2072827) (lf 8191075022739054264334) (lf 2072827) (lf 2072827))) (node (node (lf 99517145063587) (lf 123154362794038) (lf 7674737348549831868472) (lf 99517145063587)) (node (lf 15369576645) (lf 9298194936729743179822) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394310) (lf 1022405086409916438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293455) (lf 104464745021460) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1368199) (lf 3244369) (lf 104463671722006) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 1135030260460388448) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15101206729) (lf 1026943867054456886) (lf 15101206729) (lf 15101206729)) (node (lf 7449927727) (lf 1044959920468590648) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288604689) (lf 3449251) (lf 972865486348320800) (lf 3288604689)) (node (lf 3691405331) (lf 8855247897879028072492) (lf 3691405331) (lf 3691405331)) (node (lf 12691792317210438467608) (lf 9298185951520720978006) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443547829) (lf 855775198061051916) (lf 16443547829) (lf 16443547829))) (node (node (lf 981886983751221386) (lf 1008901983103090734) (lf 999890383050080294) (lf 981886983751221386)) (node (lf 105015911211163) (lf 9150395804158429397038) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738600517712) (lf 124803965157388) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1720444884832141422) (lf 104463134588942) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 56628540153895) (lf 138547525812278) (lf 114355383959612) (lf 56628540153895)) (node (lf 1646665) (lf 1144013269854765108) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 1022413882771505178) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244321) (lf 118753161871380) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187973) (lf 3391835) (lf 6789122479731647971354) (lf 1187973)) (node (lf 91277957880799342247591950) (lf 1144039658738401380) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14430134467) (lf 1144050653250650166) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488242360368) (lf 138002669486160) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1812111379) (lf 3441023) (lf 7969930276531855818784) (lf 1812111379)) (node (lf 33538661720085) (lf 8412553061706957799468) (lf 33538661720085) (lf 33538661720085)) (node (lf 52233044189211) (lf 9371972930014716657754) (lf 52233044189211) (lf 52233044189211)) (node (lf 17114783975) (lf 720654007852498958) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375563279) (lf 837768490630152197) (lf 8560118009296671146032) (lf 6375563279)) (node (lf 17114325167) (lf 8412553062806469427246) (lf 17114325167) (lf 17114325167)) (node (lf 811075) (lf 1022399588314824718) (lf 811075) (lf 811075)) (node (lf 2072817) (lf 8191327224318187470862) (lf 2072817) (lf 2072817))) (node (node (lf 1384489) (lf 1116994971095728186) (lf 122058542137436) (lf 1384489)) (node (lf 14564270277) (lf 8265123228703135580212) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579048063176) (lf 138001461280800) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457325) (lf 6789095455934860443670) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3227961) (lf 8191093041535610290198) (lf 1138821)) (node (lf 15637881001) (lf 1135024762902249558) (lf 15637881001) (lf 15637881001)) (node (lf 14027382927) (lf 9298194940028278063156) (lf 14027382927) (lf 14027382927)) (node (lf 1941675) (lf 1022413883576811558) (lf 1941675) (lf 1941675))) (node (node (lf 11476787339) (lf 3408231) (lf 6789140497428692369440) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1144046255673950320) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215052822) (lf 9298167921729048674362) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056437) (lf 1044959923018727518) (lf 2056437) (lf 2056437))) (node (node (lf 117657945956486) (lf 1008900880973791239) (lf 828752495416639524) (lf 117657945956486)) (node (lf 31339772813353) (lf 8412724198492798189612) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338139) (lf 9150666047623862812768) (lf 6510338139) (lf 6510338139)) (node (lf 136905641238745) (lf 6789095451536813932558) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013838499) (lf 1144013269854748677) (lf 8191327243009885143088) (lf 12013838499)) (node (lf 1017928977795809475) (lf 8486511175887282241582) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 1892455) (lf 124805710135316) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 882793492458504212) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3227973) (lf 828744798835245078) (lf 303109)) (node (lf 12550758539) (lf 1144034161046044762) (lf 12550758539) (lf 12550758539)) (node (lf 1513262256791027728) (lf 1144016568389681206) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16175177901) (lf 1022431476434206768) (lf 16175177901) (lf 16175177901))) (node (node (lf 9961448974183116652550) (lf 3457393) (lf 792721501521838112) (lf 9961448974183116652550)) (node (lf 16174686383) (lf 8412499018511429255212) (lf 16174686383) (lf 16174686383)) (node (lf 8191327264458147414166) (lf 8265123247394833252438) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131109) (lf 855766401967898636) (lf 8121131109) (lf 8121131109))) (node (node (lf 12416458905) (lf 1144008872278605868) (lf 1044925280483508260) (lf 12416458905)) (node (lf 16711622825) (lf 9298239971626505338924) (lf 16711622825) (lf 16711622825)) (node (lf 1144037465621479638) (lf 9150666050922397696102) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2072701) (lf 855775198195269646) (lf 2072701) (lf 2072701))) (node (node (lf 99517413531813) (lf 125353386082358) (lf 8560262128882793775160) (lf 99517413531813)) (node (lf 12027664485213765386246) (lf 9372026949020989390894) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9076870067985174806694) (lf 82470016352278) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277077) (lf 96761050169364) (lf 3277077) (lf 3277077)))) (node (node (node (lf 335879) (lf 3359063) (lf 7674737329858134196246) (lf 335879)) (node (lf 130304007577765) (lf 1144037459715145824) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948497) (lf 1144037459110920246) (lf 16174948497) (lf 16174948497)) (node (lf 16175194287) (lf 108858295500860) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715087) (lf 3187075) (lf 891817190561988640) (lf 10805715087)) (node (lf 12148170899) (lf 837764092583657516) (lf 12148170899) (lf 12148170899)) (node (lf 12691900407449987383320) (lf 9372026971011221946454) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8121147495) (lf 7674638245168773726220) (lf 8121147495) (lf 8121147495))) (node (node (lf 1310874) (lf 1080959577006932014) (lf 999903582021730342) (lf 1310874)) (node (lf 1126004372998013082) (lf 963865983540707374) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025179345) (lf 1022407284762116108) (lf 123710025179345) (lf 123710025179345)) (node (lf 17114783967) (lf 882809990099271694) (lf 17114783967) (lf 17114783967))) (node (node (lf 88858040197222780681601030) (lf 981886979388424199) (lf 122052099670076) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 8412553066105004310580) (lf 7047028807) (lf 7047028807)) (node (lf 108807456308923179341512744) (lf 1022431474957811738) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178789) (lf 12751437844) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253521) (lf 3195229) (lf 747682204565684250) (lf 1253521)) (node (lf 97318524510375) (lf 1117019160485757030) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564352197) (lf 8412679170193105797178) (lf 14564352197) (lf 14564352197)) (node (lf 16175177905) (lf 124809469476958) (lf 16175177905) (lf 16175177905))) (node (node (lf 14161207443) (lf 117656804573189) (lf 972865486616985632) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 9297996777246626889772) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825608357357961290) (lf 9371981937213971415130) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2039929) (lf 999877188910219278) (lf 2039929) (lf 2039929))) (node (node (lf 1288081172622131214) (lf 981883683739484212) (lf 936845484885508144) (lf 1288081172622131214)) (node (lf 1564857) (lf 9297996778346138517550) (lf 1564857) (lf 1564857)) (node (lf 1859779) (lf 1022413881966198798) (lf 1859779) (lf 1859779)) (node (lf 1974497) (lf 8560289127390813863950) (lf 1974497) (lf 1974497))) (node (node (lf 7046766631) (lf 1144016568860000314) (lf 7969930297422576746566) (lf 7046766631)) (node (lf 15638143177) (lf 9150566944242804670516) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579047833768) (lf 1022435873407041568) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3457327) (lf 6051252714582900473878) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 855771900197208086) (lf 548869)) (node (lf 7046832169) (lf 1008923973201428566) (lf 972891874896052304) (lf 7046832169)) (node (lf 14027366541) (lf 8855446060660679245876) (lf 14027366541) (lf 14027366541)) (node (lf 892971) (lf 1044959918857977888) (lf 892971) (lf 892971))) (node (node (lf 1646761) (lf 3318163) (lf 855785094605373466) (lf 1646761)) (node (lf 131403519221903) (lf 1144040757645852679) (lf 131403519221903) (lf 131403519221903)) (node (lf 134154915823812) (lf 8265123232001670463546) (lf 134154915823812) (lf 134154915823812)) (node (lf 8892402629997261095088) (lf 1022439174492110918) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1243006692703223812) (lf 810742494416699399) (lf 8560289137286418513952) (lf 1243006692703223812)) (node (lf 134152768102578) (lf 8855401020266358947884) (lf 134152768102578) (lf 134152768102578)) (node (lf 122610245066907) (lf 9372063002007264231514) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496543863466164280) (lf 6789077437138304417806) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1297089471455625232) (lf 1026919680147488820) (lf 936853187909517360) (lf 1297089471455625232)) (node (lf 1515697) (lf 9150548926545760272430) (lf 1515697) (lf 1515697)) (node (lf 107598678076773038304280612) (lf 138001461133326) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293443) (lf 104463671148564) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204359) (lf 3440955) (lf 8191102048734865047574) (lf 1204359)) (node (lf 3959808043) (lf 1026940570734198874) (lf 3959808043) (lf 3959808043)) (node (lf 16040648847) (lf 9298276004821570879540) (lf 16040648847) (lf 16040648847)) (node (lf 2056363) (lf 1022425978204897318) (lf 2056363) (lf 2056363))) (node (node (lf 1206973497100812292) (lf 3211625) (lf 6494001599448057430048) (lf 1206973497100812292)) (node (lf 62125695688745) (lf 1144050653720461432) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804653084887) (lf 9371972912422530613306) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 639588116927201292) (lf 2023651) (lf 2023651))) (node (node (lf 3825410071) (lf 1026915282100977708) (lf 8191183121224739258404) (lf 3825410071)) (node (lf 66524279119913) (lf 9371954890327439704108) (lf 66524279119913) (lf 66524279119913)) (node (lf 6376087639) (lf 9372081019704308629600) (lf 6376087639) (lf 6376087639)) (node (lf 16711884985) (lf 6789122473134578204686) (lf 16711884985) (lf 16711884985))) (node (node (lf 1351717) (lf 102263641554998) (lf 101161244262456) (lf 1351717)) (node (lf 1459221259681832964) (lf 8486529190285791756334) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 131407277777095) (lf 15235268628) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195149) (lf 828752495148040212) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3211591) (lf 104463671459862) (lf 1105927)) (node (lf 33538393350181) (lf 1035951068658057312) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712329) (lf 1117010363385823286) (lf 1712329) (lf 1712329)) (node (lf 16980484269) (lf 124806918275128) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973581) (lf 3473779) (lf 7231952427191074488352) (lf 1140973581)) (node (lf 16174686353) (lf 810742494550982700) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 9298140915524447191126) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 8191075021639542636556) (lf 16712114405) (lf 16712114405))) (node (node (lf 3959644171) (lf 963865986695086126) (lf 8560081975002093977638) (lf 3959644171)) (node (lf 11585104750433446281258) (lf 810743594062610478) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332690018385) (lf 9372081023002843512934) (lf 53332690018385) (lf 53332690018385)) (node (lf 14020088513050675347516) (lf 7969786151448175050766) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412490009117514285188) (lf 131950455947318) (lf 114361960628284) (lf 8412490009117514285188)) (node (lf 13490512067) (lf 963869282075590708) (lf 13490512067) (lf 13490512067)) (node (lf 66528037642343) (lf 1022431474689376278) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227927) (lf 1044931877552914452) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598041) (lf 3178841) (lf 8560226081394077073430) (lf 598041)) (node (lf 8707655931444491223180) (lf 1117018060839911524) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586627) (lf 1144039658134208566) (lf 6107586627) (lf 6107586627)) (node (lf 17114718383) (lf 6644531260) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 3441021) (lf 1044939577892864032) (lf 14026940557)) (node (lf 33538930286643) (lf 1080958476085542956) (lf 33538930286643) (lf 33538930286643)) (node (lf 15101272265) (lf 8855446081551400173658) (lf 15101272265) (lf 15101272265)) (node (lf 8523800631) (lf 7231952416195958210572) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214813711) (lf 1135002772669693998) (lf 8560226090190170095654) (lf 2214813711)) (node (lf 68723570860077) (lf 1080959575597170734) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272273) (lf 124803965485068) (lf 15101272273) (lf 15101272273)) (node (lf 9408965512754617893054) (lf 999903580411117582) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127004935774371) (lf 1026922978682372154) (lf 972891881472720976) (lf 127004935774371)) (node (lf 7047094345) (lf 9371783757939645825076) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404841) (lf 1022407286104293408) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162407) (lf 1044949469739221012) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548871) (lf 3359031) (lf 720658409925640214) (lf 548871)) (node (lf 12416524455) (lf 1035945570965700694) (lf 999917870841036888) (lf 12416524455)) (node (lf 13960249484) (lf 8486529193584326639668) (lf 13960249484) (lf 13960249484)) (node (lf 811083) (lf 90166597746724) (lf 811083) (lf 811083))) (node (node (lf 1812045835) (lf 3490145) (lf 972881983452151834) (lf 1812045835)) (node (lf 131404458746023) (lf 1117024657037197319) (lf 131404458746023) (lf 131404458746023)) (node (lf 48934106587207) (lf 9150566947541339553850) (lf 48934106587207) (lf 48934106587207)) (node (lf 974947) (lf 1022439175163199568) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 837764097616855084) (lf 6789194542823244169252) (lf 1237015)) (node (lf 31339772796967) (lf 8265123224305089069100) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967331868826) (lf 9150612004428334268512) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16712130745) (lf 7305586271203111387150) (lf 16712130745) (lf 16712130745))) (node (node (lf 15100813457) (lf 1080962875676033076) (lf 8191237171017337569328) (lf 15100813457)) (node (lf 4765294659) (lf 8412697177994545545262) (lf 4765294659) (lf 4765294659)) (node (lf 134705812644005) (lf 1022439170734014478) (lf 134705812644005) (lf 134705812644005)) (node (lf 3449251) (lf 999883785980035092) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3195197) (lf 7231916392896497319958) (lf 1597579)) (node (lf 11611234467) (lf 1080983764853276677) (lf 11611234467) (lf 11611234467)) (node (lf 130855843971214) (lf 981886979388424246) (lf 130855843971214) (lf 130855843971214)) (node (lf 8389533805) (lf 1044959919260631078) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155211) (lf 3342697) (lf 8191102054232423186464) (lf 1155211)) (node (lf 11215841098488869093392) (lf 1144052852877934716) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415255) (lf 9371981919621785370682) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056371) (lf 792710503452540940) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 1080958477629521964) (lf 999889283538452516) (lf 5972893717)) (node (lf 11511308765289750265880) (lf 9298185928430976794668) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101321435) (lf 9371981942711529554020) (lf 15101321435) (lf 15101321435)) (node (lf 1040507) (lf 7674566188674247294990) (lf 1040507) (lf 1040507))) (node (node (lf 88253503491431971867082756) (lf 119855827861558) (lf 999903583229689912) (lf 88253503491431971867082756)) (node (lf 15369543875) (lf 9371972905825460846638) (lf 15369543875) (lf 15369543875)) (node (lf 128108608413863) (lf 15234465812) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162383) (lf 936838887815544852) (lf 3162383) (lf 3162383)))) (node (node (node (lf 581639) (lf 3342663) (lf 882809990636142614) (lf 581639)) (node (lf 90673421238059478307651620) (lf 1117015860944044039) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16174948553) (lf 1117012562409111606) (lf 16174948553) (lf 16174948553)) (node (lf 8523751535) (lf 1130517868027969592) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731789) (lf 3375481) (lf 8560118000500578123808) (lf 2214731789)) (node (lf 3959857203) (lf 8264952087519248678956) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882073) (lf 9298167937122211463254) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072821) (lf 7305649320498383061004) (lf 2072821) (lf 2072821))) (node (node (lf 12550627467) (lf 981880382318559239) (lf 8560118003799113007142) (lf 12550627467)) (node (lf 11585104749883086422042) (lf 8412526041208705155118) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332555800609) (lf 9372081032898448162936) (lf 53332555800609) (lf 53332555800609)) (node (lf 139105000128748) (lf 855785093800067086) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1368103) (lf 138546787041285) (lf 127556100358204) (lf 1368103)) (node (lf 127008023044291) (lf 1080962874132054068) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642341) (lf 1130525562327777302) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 1044936275599491092) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1253511) (lf 3293529) (lf 1044917583902113814) (lf 1253511)) (node (lf 1433647) (lf 1144039658134208517) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 1135039055815114806) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992464) (lf 127558583386172) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7674638256168252850316) (lf 3359103) (lf 7674737335355692335136) (lf 7674638256168252850316)) (node (lf 33538930286613) (lf 7896044227642150830124) (lf 33538930286613) (lf 33538930286613)) (node (lf 16711884953) (lf 8855464095949909688410) (lf 16711884953) (lf 16711884953)) (node (lf 17114800375) (lf 999903580276899852) (lf 17114800375) (lf 17114800375))) (node (node (lf 6375612431) (lf 1144009971924451374) (lf 828759092486406192) (lf 6375612431)) (node (lf 1423205656064065580) (lf 7896044228741662457902) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1013431976446263456) (lf 1022439170599796748) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2089201) (lf 8560181040999756775438) (lf 2089201) (lf 2089201))) (node (node (lf 1035920284480454790) (lf 1035930177937129530) (lf 118760007237720) (lf 1035920284480454790)) (node (lf 14564270279) (lf 9150548929844295155764) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388457) (lf 87967574491168) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309863) (lf 1044957166320730132) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3506487) (lf 738672806287671318) (lf 548883)) (node (lf 15637749925) (lf 1117010363385823237) (lf 15637749925) (lf 15637749925)) (node (lf 129756332327052) (lf 9371972909123995729972) (lf 129756332327052) (lf 129756332327052)) (node (lf 1958125) (lf 1022431475628900388) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 3424613) (lf 8191327230915257237530) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 1135039055815114759) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232641372183) (lf 8486511182484352008250) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 124809468690524) (lf 679987) (lf 679987))) (node (node (lf 84023517546404981246148614) (lf 981879282806915079) (lf 792723700545093668) (lf 84023517546404981246148614)) (node (lf 11437512781245968597014) (lf 9150566939844758159404) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1826911) (lf 9150621011627589025888) (lf 1826911) (lf 1826911)) (node (lf 16712114409) (lf 8191029986742780477454) (lf 16712114409) (lf 16712114409))) (node (node (lf 87650737709102135901454371) (lf 1116991672695062580) (lf 936845485690978352) (lf 87650737709102135901454371)) (node (lf 5570650179) (lf 9298140893534214635566) (lf 5570650179) (lf 5570650179)) (node (lf 8707908163813707907236) (lf 124804904730644) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3383707) (lf 828750296124751892) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 792716003963699222) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 1135026961791287386) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192777) (lf 1080966172666970166) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389500973) (lf 138000520937520) (lf 8389500973) (lf 8389500973))) (node (node (lf 1171471) (lf 3375473) (lf 855780696961450016) (lf 1171471)) (node (lf 132503030849709) (lf 7895990184446622285868) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 9298276008120105762874) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 6124994649384040972300) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780631) (lf 1135001673023848492) (lf 7674728330355460833316) (lf 10805780631)) (node (lf 16711622837) (lf 9298194935630231552044) (lf 16711622837) (lf 16711622837)) (node (lf 140202699612375) (lf 9298276031209849946212) (lf 140202699612375) (lf 140202699612375)) (node (lf 2089211) (lf 8560009904213916385294) (lf 2089211) (lf 2089211))) (node (node (lf 99517413499043) (lf 125351036895237) (lf 8191291218610912624696) (lf 99517413499043)) (node (lf 1876165) (lf 9371981913024715604014) (lf 1876165) (lf 1876165)) (node (lf 9076870068535266394278) (lf 1022408384944848918) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178773) (lf 999890383049900052) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1630343) (lf 3260753) (lf 999903580947988502) (lf 1630343)) (node (lf 97318390292645) (lf 1144037459110920197) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948553) (lf 1080987063388209206) (lf 16174948553) (lf 16174948553)) (node (lf 8523735087) (lf 12751495228) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436088337) (lf 3473785) (lf 87967104729120) (lf 5436088337)) (node (lf 3959840803) (lf 9150395803058917769260) (lf 3959840803) (lf 3959840803)) (node (lf 12691900407449987498008) (lf 8855473100950141190230) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2007221) (lf 8191102043237306908684) (lf 2007221) (lf 2007221))) (node (node (lf 10805797005) (lf 1026916381478387758) (lf 1044926379994873894) (lf 10805797005)) (node (lf 102816351084699) (lf 9297969756748374245422) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738600517664) (lf 1022399588180606988) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1720444884832141406) (lf 936826793187835918) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 30239724199971) (lf 139646903238710) (lf 999913472794427452) (lf 30239724199971)) (node (lf 4899528773) (lf 7896044232040197341236) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738601) (lf 84669039607834) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277089) (lf 122052099407892) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253509) (lf 3440987) (lf 720660606801412122) (lf 1253509)) (node (lf 11142328842871013457934) (lf 1080990363332509798) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14430134419) (lf 1144052852273938486) (lf 14430134419) (lf 14430134419)) (node (lf 13577312604388730732592) (lf 124809066823768) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812127763) (lf 3473791) (lf 936836689597956128) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 8486340038001930223660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133398278219) (lf 8855473103149164445786) (lf 51133398278219) (lf 51133398278219)) (node (lf 17114783959) (lf 792711602964168718) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375530511) (lf 837768495663366196) (lf 104465416290352) (lf 6375530511)) (node (lf 140200551866543) (lf 8486340039101441851438) (lf 140200551866543) (lf 140200551866543)) (node (lf 811043) (lf 1022405085873045518) (lf 811043) (lf 811043)) (node (lf 2072801) (lf 8560262105793049591822) (lf 2072801) (lf 2072801))) (node (node (lf 2751782949) (lf 1116994971229945914) (lf 127556100358236) (lf 2751782949)) (node (lf 15638012101) (lf 8412697181293080428596) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063144) (lf 1022425977802244128) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522861) (lf 693636810013884438) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 747680005542428694) (lf 1204357)) (node (lf 8560118009301034123428) (lf 1144031962022789206) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16040845521) (lf 9371981916323250487348) (lf 16040845521) (lf 16040845521)) (node (lf 1958115) (lf 1022418281623388198) (lf 1958115) (lf 1958115))) (node (node (lf 11476885643) (lf 3424615) (lf 738678303845810208) (lf 11476885643)) (node (lf 1450033) (lf 1144046255808168048) (lf 1450033) (lf 1450033)) (node (lf 103367511432038389123694614) (lf 9371954898024021098554) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007267) (lf 639588114242846732) (lf 2007267) (lf 2007267))) (node (node (lf 117657878806662) (lf 1008900883591462956) (lf 855785095276462116) (lf 117657878806662)) (node (lf 31339772813337) (lf 8486511174787770613804) (lf 31339772813337) (lf 31339772813337)) (node (lf 69825498701911) (lf 9298240000213807661152) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905641238713) (lf 693632411967373326) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11476983971) (lf 1144013270325116980) (lf 8560262124484747264048) (lf 11476983971)) (node (lf 1613893) (lf 8855446057362144362542) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 124806381305876) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260681) (lf 936836688792256532) (lf 3260681) (lf 3260681)))) (node (node (node (lf 565253) (lf 3260741) (lf 855785094336938006) (lf 565253)) (node (lf 6862972516324592599178) (lf 1144034161180262490) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1513271052884049936) (lf 981902372551442486) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16980484325) (lf 124806381666352) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745239183) (lf 3482023) (lf 8191147090228696973344) (lf 11745239183)) (node (lf 11879686313) (lf 8855220876281263800364) (lf 11879686313) (lf 11879686313)) (node (lf 9076798002144061571222) (lf 8412697199984778100822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131061) (lf 8191029985643268849676) (lf 8121131061) (lf 8121131061))) (node (node (lf 14563942553) (lf 1144008872412823596) (lf 6789194543922755797030) (lf 14563942553)) (node (lf 16711622809) (lf 9372026947921477763116) (lf 16711622809) (lf 16711622809)) (node (lf 1843297) (lf 9298240003512342544486) (lf 1843297) (lf 1843297)) (node (lf 68727329366109) (lf 8191102044336818536462) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125905692598437) (lf 126452897726518) (lf 999900278654992440) (lf 125905692598437)) (node (lf 12027736542807803314182) (lf 9298276001523035996206) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1908841) (lf 124804636573718) (lf 1908841) (lf 1908841)) (node (lf 3293461) (lf 104465416192020) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598023) (lf 3408215) (lf 891795195766030358) (lf 598023)) (node (lf 130304007577741) (lf 1035953267681312868) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 1035953265466703926) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 124807857881148) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456911) (lf 3219847) (lf 936853186835775520) (lf 11879456911)) (node (lf 12550824099) (lf 963864884029079596) (lf 12550824099) (lf 12550824099)) (node (lf 15101272279) (lf 9298276023513268551766) (lf 15101272279) (lf 15101272279)) (node (lf 8121147479) (lf 7969786150348663422988) (lf 8121147479) (lf 8121147479))) (node (node (lf 10738679948) (lf 1080959577141149742) (lf 1044939578295517222) (lf 10738679948)) (node (lf 1126002723126591642) (lf 981880382318624814) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321433) (lf 1022408384273760268) (lf 15101321433) (lf 15101321433)) (node (lf 17114783935) (lf 891817189354029070) (lf 17114783935) (lf 17114783935))) (node (node (lf 88859811084653856798556166) (lf 981886982408585274) (lf 1044957166320730172) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 8486340042399976734772) (lf 5436416069) (lf 5436416069)) (node (lf 108807751456828358694338600) (lf 124804905271322) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195173) (lf 122058542137364) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384593) (lf 3244381) (lf 8191102050933888303130) (lf 1384593)) (node (lf 97318524510351) (lf 1135033558861054054) (lf 97318524510351) (lf 97318524510351)) (node (lf 16443449541) (lf 8486466146488078221370) (lf 16443449541) (lf 16443449541)) (node (lf 16175145169) (lf 138003609010270) (lf 16175145169) (lf 16175145169))) (node (node (lf 12013756563) (lf 139647037456389) (lf 8191327234213792120864) (lf 12013756563)) (node (lf 101716973740197) (lf 9371783753541599313964) (lf 101716973740197) (lf 101716973740197)) (node (lf 104576584825608357357961242) (lf 9150666044325327929434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440295481) (lf 5682272792713718054926) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1288081172219478030) (lf 981883680853491719) (lf 972874282441343024) (lf 1288081172219478030)) (node (lf 12819243169) (lf 9371783754641110941742) (lf 12819243169) (lf 12819243169)) (node (lf 1859747) (lf 1022418280012775438) (lf 1859747) (lf 1859747)) (node (lf 1144052860462170336) (lf 720658405899026452) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 3288670245) (lf 1144016568389681159) (lf 936857580318883910) (lf 3288670245)) (node (lf 6107521091) (lf 9298140896832749518900) (lf 6107521091) (lf 6107521091)) (node (lf 9150666052578913616040) (lf 124805307924512) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522863) (lf 6125039690877872898070) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 90119) (lf 3375413) (lf 7231844335302459260950) (lf 90119)) (node (lf 7046897705) (lf 1008923973335646294) (lf 8191327260602071187536) (lf 7046897705)) (node (lf 15906513037) (lf 9150593965840568942644) (lf 15906513037) (lf 15906513037)) (node (lf 909411) (lf 1022408385884373028) (lf 909411) (lf 909411))) (node (node (lf 7379454317793767374980) (lf 3375457) (lf 8191183115727181119514) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 1144040758250029158) (lf 96218744414351) (lf 96218744414351)) (node (lf 16376283332) (lf 8412697184591615311930) (lf 16376283332) (lf 16376283332)) (node (lf 974965) (lf 1044959921408114758) (lf 974965) (lf 974965))) (node (node (lf 10182836929063844724740) (lf 810742499986800684) (lf 747687702123823140) (lf 10182836929063844724740)) (node (lf 1098979476296319140) (lf 9150548925446248644652) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 137453853434066) (lf 9372081016405773746266) (lf 137453853434066) (lf 137453853434066)) (node (lf 13872496543863466033208) (lf 675618013457858574) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1319065) (lf 1035926879268028468) (lf 972881984928546864) (lf 1319065)) (node (lf 1515681) (lf 9298122879135705120814) (lf 1515681) (lf 1515681)) (node (lf 107598678076771388835266596) (lf 1022425976594284558) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3318163) (lf 936831191234035732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 3473723) (lf 6789194535126662774806) (lf 1335431)) (node (lf 3959775267) (lf 1026940570868416602) (lf 3959775267) (lf 3959775267)) (node (lf 16040845455) (lf 9372062981116543303732) (lf 16040845455) (lf 16040845455)) (node (lf 1126030764565872810) (lf 1022431475763118118) (lf 1126030764565872810) (lf 1126030764565872810))) (node (node (lf 1206988890263601156) (lf 3228009) (lf 855775199403229216) (lf 1206988890263601156)) (node (lf 62125695688721) (lf 1144050653250650119) (lf 62125695688721) (lf 62125695688721)) (node (lf 122610110881943) (lf 8855473085556978401338) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 855762003921321996) (lf 2023635) (lf 2023635))) (node (node (lf 5972893719) (lf 1035922481355735084) (lf 104464610983972) (lf 5972893719)) (node (lf 66524279119897) (lf 8486529189186280128556) (lf 66524279119897) (lf 66524279119897)) (node (lf 8523604059) (lf 8855473108646722584676) (lf 8523604059) (lf 8523604059)) (node (lf 136904835801273) (lf 720654009731645454) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 29140078338083) (lf 117656670355510) (lf 999900278654730296) (lf 29140078338083)) (node (lf 13490495683) (lf 8855464071760653877294) (lf 13490495683) (lf 13490495683)) (node (lf 131407277777063) (lf 124807857881108) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244301) (lf 90163980304404) (lf 3244301) (lf 3244301)))) (node (node (node (lf 122887) (lf 3227975) (lf 972859988790181910) (lf 122887)) (node (lf 26941055082509) (lf 1080987064931844192) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843409) (lf 1008926169741606966) (lf 1843409) (lf 1843409)) (node (lf 1941677) (lf 124807321944120) (lf 1941677) (lf 1941677))) (node (node (lf 2214731791) (lf 3506547) (lf 7674674284960909033504) (lf 2214731791)) (node (lf 8855234388183685070992) (lf 6862999537914772619308) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526963769431) (lf 9371927891819419615318) (lf 66526963769431) (lf 66526963769431)) (node (lf 2040053) (lf 8560009903114404757516) (lf 2040053) (lf 2040053))) (node (node (lf 6107389979) (lf 963865986829303854) (lf 828753594928267302) (lf 6107389979)) (node (lf 11585104750433446281242) (lf 6862999539014284247086) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332690018337) (lf 9298276037806919712880) (lf 53332690018337) (lf 53332690018337)) (node (lf 14020088513050675216444) (lf 792711605917188110) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8412526037914533249156) (lf 136348368306230) (lf 118760007204924) (lf 8412526037914533249156)) (node (lf 14430052551) (lf 981883680853508148) (lf 14430052551) (lf 14430052551)) (node (lf 62129454243913) (lf 1130517865746268182) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277079) (lf 104465953128468) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598057) (lf 3211609) (lf 8191327228716233981974) (lf 598057)) (node (lf 1062946280693907596) (lf 1117018060974129252) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107586579) (lf 1080990361923141686) (lf 6107586579) (lf 6107586579)) (node (lf 1958063) (lf 122052435230780) (lf 1958063) (lf 1958063))) (node (node (lf 11879587985) (lf 3473789) (lf 7674728328156437577760) (lf 11879587985)) (node (lf 31339638579237) (lf 1116987273641377836) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711950553) (lf 9150593986731289870426) (lf 16711950553) (lf 16711950553)) (node (lf 7986798679) (lf 8191183108030599725068) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375612443) (lf 1144009971319816197) (lf 8191327237512327004198) (lf 6375612443)) (node (lf 68723570810925) (lf 1116988373153005614) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709622460577) (lf 124807321583628) (lf 123709622460577) (lf 123709622460577)) (node (lf 2089213) (lf 1044939576684904462) (lf 2089213) (lf 2089213))) (node (node (lf 127005338427555) (lf 1035930175722176517) (lf 114361960726608) (lf 127005338427555)) (node (lf 7047159881) (lf 8043744285419708792884) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915945) (lf 1022408385615937568) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211559) (lf 1044953867785797652) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3408183) (lf 8191075027137100775446) (lf 155659)) (node (lf 15637749927) (lf 1035945571099918422) (lf 8560289168072744091736) (lf 15637749927)) (node (lf 129756332327052) (lf 8855464075059188760628) (lf 129756332327052) (lf 129756332327052)) (node (lf 811051) (lf 124805576097828) (lf 811051) (lf 811051))) (node (node (lf 5033271307) (lf 3514795) (lf 104463940157466) (lf 5033271307)) (node (lf 131404458745999) (lf 1117024658043895920) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232775721031) (lf 9298140900131284402234) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 1130525566220091472) (lf 974931) (lf 974931))) (node (node (lf 3691192343) (lf 837764092583575559) (lf 792723698397610020) (lf 3691192343)) (node (lf 31339772698647) (lf 8412697176895033917484) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057755) (lf 9298185957018279116896) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775456473) (lf 7674521152677973508110) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1843361) (lf 1116991671687872517) (lf 7674737344151785357360) (lf 1843361)) (node (lf 5033730115) (lf 8486484154289517969454) (lf 5033730115) (lf 5033730115)) (node (lf 128108474179749) (lf 1130525561790906382) (lf 128108474179749) (lf 128108474179749)) (node (lf 3482023) (lf 738678302235164692) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3244349) (lf 7305703369191469744150) (lf 1335443)) (node (lf 12550774955) (lf 1080983764853276679) (lf 12550774955) (lf 12550774955)) (node (lf 130856783577230) (lf 1008908577555300406) (lf 130856783577230) (lf 130856783577230)) (node (lf 7584194605) (lf 1022418282294476848) (lf 7584194605) (lf 7584194605))) (node (node (lf 11611021453) (lf 3391851) (lf 8560036935707285307424) (lf 11611021453)) (node (lf 11216124826914795094032) (lf 6641611587432091074604) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609976631495) (lf 9150666026733141884986) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 76969840640012) (lf 1859795) (lf 1859795))) (node (node (lf 3825475609) (lf 1116987274514333740) (lf 936853187104210980) (lf 3825475609)) (node (lf 11511308765289616048152) (lf 9371972904725949218860) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101321431) (lf 9150666049822886068324) (lf 15101321431) (lf 15101321431)) (node (lf 1007707) (lf 7969714093854136991758) (lf 1007707) (lf 1007707))) (node (node (lf 88255274378863047984037892) (lf 123154228576310) (lf 1044939579503476792) (lf 88255274378863047984037892)) (node (lf 1646789) (lf 8855473078959908634670) (lf 1646789) (lf 1646789)) (node (lf 131407143297191) (lf 124809468690452) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211535) (lf 999889283538255892) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1171591) (lf 3195211) (lf 936853186164686870) (lf 1171591)) (node (lf 90673421184014633310388236) (lf 1117015861950873696) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15101206673) (lf 1135026961187029046) (lf 15101206673) (lf 15101206673)) (node (lf 7584210991) (lf 124806918537272) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473613) (lf 3408249) (lf 104464342548512) (lf 3288473613)) (node (lf 3959873587) (lf 8412526040109193527340) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 9371954913417183887446) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980549813) (lf 7969732107153134878732) (lf 16980549813) (lf 16980549813))) (node (node (lf 14698111115) (lf 981880385338818606) (lf 104464745201702) (lf 14698111115)) (node (lf 105015911276715) (lf 8486313017503677579310) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332555735073) (lf 16845135932) (lf 53332555735073) (lf 53332555735073)) (node (lf 2089087) (lf 8191183109130111352846) (lf 2089087) (lf 2089087))) (node (node (lf 30239724216359) (lf 138547391594550) (lf 108857825738812) (lf 30239724216359)) (node (lf 15503909063) (lf 1116991671687888948) (lf 15503909063) (lf 15503909063)) (node (lf 62129454227529) (lf 1044959918186889238) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522847) (lf 12751175700) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1384583) (lf 3342681) (lf 8560289131788860375062) (lf 1384583)) (node (lf 26941189316623) (lf 1144039658604183652) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728659) (lf 1144046255204073526) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992432) (lf 124807858864198) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1204243) (lf 3383707) (lf 891800693324169248) (lf 1204243)) (node (lf 64325524332597) (lf 8043618180232095678508) (lf 64325524332597) (lf 64325524332597)) (node (lf 9150593986187843141784) (lf 9150612001129799385178) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130791) (lf 8191237151226128269324) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127759) (lf 98964972421172) (lf 7231952435987167510576) (lf 1812127759)) (node (lf 12819325103) (lf 8043618181331607306286) (lf 12819325103) (lf 12819325103)) (node (lf 827491) (lf 1044959917515800588) (lf 827491) (lf 827491)) (node (lf 2089185) (lf 8191291195521168441358) (lf 2089185) (lf 2089185))) (node (node (lf 1035923583082487942) (lf 1080966174076698682) (lf 999917877283504216) (lf 1035923583082487942)) (node (lf 15638012103) (lf 9298122882434240004148) (lf 15638012103) (lf 15638012103)) (node (lf 136904835899593) (lf 124805307662368) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326247) (lf 5903651740395191353366) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548899) (lf 3522871) (lf 855774099220496406) (lf 548899)) (node (lf 12416589993) (lf 1117010363385823239) (lf 12416589993) (lf 12416589993)) (node (lf 14966988999) (lf 8855473082258443518004) (lf 14966988999) (lf 14966988999)) (node (lf 1941731) (lf 124805576359972) (lf 1941731) (lf 1941731))) (node (node (lf 11476770955) (lf 3457381) (lf 999883785980575770) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 1135039056553410672) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038939215151174) (lf 8855446063959214129210) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111830139851395718072385586) (lf 138003608223836) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83573018345606) (lf 1008900880973791237) (lf 8191147092427720228900) (lf 83573018345606)) (node (lf 11437512780695877238806) (lf 9298140892434703007788) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034775) (lf 9298194964217533874272) (lf 53332690034775) (lf 53332690034775)) (node (lf 16712114393) (lf 8559964868217642598414) (lf 16712114393) (lf 16712114393))) (node (node (lf 11208532131) (lf 1135006071070359604) (lf 8191291214212866113584) (lf 11208532131)) (node (lf 13356277955) (lf 9371927869829187059758) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 124805307432980) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178761) (lf 87964957016084) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3178821) (lf 8191147084731138834454) (lf 106501)) (node (lf 11745452171) (lf 1135026961187028999) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192721) (lf 1116994970222805046) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177957) (lf 124807321878576) (lf 16175177957) (lf 16175177957))) (node (node (lf 3154255887) (lf 3408241) (lf 7674638256163890004000) (lf 3154255887)) (node (lf 11879702697) (lf 8043564137036567134252) (lf 11879702697) (lf 11879702697)) (node (lf 135804653068439) (lf 9372062984415078187066) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 6493929530858903093260) (lf 2007157) (lf 2007157))) (node (node (lf 12416393367) (lf 1135001672419213319) (lf 8560226089090658467876) (lf 12416393367)) (node (lf 136901614280873) (lf 9371981911925203976236) (lf 136901614280873) (lf 136901614280873)) (node (lf 17114587355) (lf 9372063007504822370404) (lf 17114587355) (lf 17114587355)) (node (lf 2056411) (lf 855774098683625486) (lf 2056411) (lf 2056411))) (node (node (lf 125905692565667) (lf 125353251864630) (lf 8560226100085774745656) (lf 125905692565667)) (node (lf 1630279) (lf 9150666020136072118318) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 1022413882503069718) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3195157) (lf 1044926379994693652) (lf 3195157) (lf 3195157)))) (node (node (node (lf 139271) (lf 3293521) (lf 1044939577221775382) (lf 139271)) (node (lf 95119232770189) (lf 1144037459580928096) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 1117015860944044086) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 15235268668) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436219409) (lf 3506553) (lf 999887084515196960) (lf 5436219409)) (node (lf 12550840499) (lf 9297969755648862617644) (lf 12550840499) (lf 12550840499)) (node (lf 12691900403601495359512) (lf 9150666042126304673878) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2023543) (lf 6789194529629104635916) (lf 2023543) (lf 2023543))) (node (node (lf 10738679948) (lf 1026916381612605486) (lf 936853187238428710) (lf 10738679948)) (node (lf 1126004372998078634) (lf 9371756733043346669614) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12986944728738600452128) (lf 1022401787203895308) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1720444884832075870) (lf 78071500079118) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 56628540137507) (lf 139647037456438) (lf 118753430536252) (lf 56628540137507)) (node (lf 5436416071) (lf 8043618184630142189620) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642313) (lf 124804905009178) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326241) (lf 127550328635412) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384581) (lf 3490139) (lf 855771900465643546) (lf 1384581)) (node (lf 11142328842871013425166) (lf 1080990361923141639) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 14698569923) (lf 8043744288718243676218) (lf 14698569923) (lf 14698569923)) (node (lf 16175194321) (lf 16845881436) (lf 16175194321) (lf 16175194321))) (node (node (lf 10403111059) (lf 3506559) (lf 8191291205416773091360) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 8855274919476792344620) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398212635) (lf 9150621008329054142554) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577781975) (lf 104463134261262) (lf 16577781975) (lf 16577781975))) (node (node (lf 1288081172622163990) (lf 837768490630152199) (lf 882802288551755824) (lf 1288081172622163990)) (node (lf 139650796044462) (lf 8855274920576303972398) (lf 139650796044462) (lf 139650796044462)) (node (lf 1876195) (lf 1022407284896333838) (lf 1876195) (lf 1876195)) (node (lf 2040049) (lf 999877188910809102) (lf 2040049) (lf 2040049))) (node (node (lf 3288670247) (lf 1135009369605242938) (lf 1044957172092174430) (lf 3288670247)) (node (lf 14564335817) (lf 8486484157588052852788) (lf 14564335817) (lf 14564335817)) (node (lf 8855486620552901755048) (lf 1022431475360464928) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359023) (lf 855768601662275606) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3309881) (lf 855775198732140566) (lf 1335429)) (node (lf 1400875) (lf 1144031962157006934) (lf 1400875) (lf 1400875)) (node (lf 14966988943) (lf 9150666023434607001652) (lf 14966988943) (lf 14966988943)) (node (lf 2056431) (lf 91266109374502) (lf 2056431) (lf 2056431))) (node (node (lf 765696608578928779) (lf 3457383) (lf 855774099891585056) (lf 765696608578928779)) (node (lf 26941189365801) (lf 1135043454465704056) (lf 26941189365801) (lf 26941189365801)) (node (lf 122610110882003) (lf 8486529196882861523002) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007251) (lf 5903597691702104670220) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 1026915279751708677) (lf 7231952429390097743908) (lf 1253401)) (node (lf 66524279136309) (lf 8855446056262632734764) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510338135) (lf 9372026976508780085344) (lf 6510338135) (lf 6510338135)) (node (lf 136905641107641) (lf 855768601125404686) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013854883) (lf 1144013269854748679) (lf 999895880608481328) (lf 12013854883)) (node (lf 1459205866317692932) (lf 9150593962542034059310) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 108203214782563847118798918) (lf 124806918242324) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293449) (lf 999887084514967572) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3293509) (lf 7969822184643240591382) (lf 1155205)) (node (lf 1417261) (lf 1026943869269082208) (lf 1417261) (lf 1417261)) (node (lf 1513271053890756624) (lf 1008923970718318646) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1941733) (lf 999895880944042032) (lf 1941733) (lf 1941733))) (node (node (lf 11745222795) (lf 3359091) (lf 8560081971703559094304) (lf 11745222795)) (node (lf 11879686289) (lf 9150368781461153497132) (lf 11879686289) (lf 11879686289)) (node (lf 9076770979996205891734) (lf 8486484176279750525014) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566565) (lf 6493974566855176880140) (lf 8389566565) (lf 8389566565))) (node (node (lf 14564139161) (lf 810743599364210734) (lf 792724797909237798) (lf 14564139161)) (node (lf 1116994424494424216) (lf 9298276000423524368428) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332690051161) (lf 9372026979807314968678) (lf 53332690051161) (lf 53332690051161)) (node (lf 68727329235005) (lf 792711603769704462) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 125906229469349) (lf 131948911968261) (lf 1044936275599786040) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 9372062977818008420398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243941) (lf 104463671779350) (lf 62129454243941) (lf 62129454243941)) (node (lf 3326229) (lf 936845484885409812) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335889) (lf 3424599) (lf 8191246163922941165590) (lf 335889)) (node (lf 130303739076749) (lf 1080989263820882020) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 1080989262411497526) (lf 6107619411) (lf 6107619411)) (node (lf 1958119) (lf 114355853721660) (lf 1958119) (lf 1958119))) (node (node (lf 14026940559) (lf 3375485) (lf 972881983854805024) (lf 14026940559)) (node (lf 12550824083) (lf 981879282806997036) (lf 12550824083) (lf 12550824083)) (node (lf 14564384969) (lf 9372062999808240975958) (lf 14564384969) (lf 14564384969)) (node (lf 8121147447) (lf 792710506405560332) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261708) (lf 1116988374025961518) (lf 8191246172719034187814) (lf 1261708)) (node (lf 9224227823600260169882) (lf 1008901980485500974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025179297) (lf 1022413881831981068) (lf 123710025179297) (lf 123710025179297)) (node (lf 17114718431) (lf 936853185627815950) (lf 17114718431) (lf 17114718431))) (node (node (lf 88859811120682653817520134) (lf 1008908577555300359) (lf 936856487383924804) (lf 88859811120682653817520134)) (node (lf 5973286981) (lf 8855274923874838855732) (lf 5973286981) (lf 5973286981)) (node (lf 108807751488355205487591464) (lf 1022439171539320858) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227941) (lf 127556100358164) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646737) (lf 3277149) (lf 792718200839471130) (lf 1646737)) (node (lf 105015240155303) (lf 1135033558995271782) (lf 105015240155303) (lf 105015240155303)) (node (lf 134154915823812) (lf 8855401027962940342330) (lf 134154915823812) (lf 134154915823812)) (node (lf 16175145137) (lf 127558584090728) (lf 16175145137) (lf 16175145137))) (node (node (lf 14161240211) (lf 783720902088310828) (lf 8560262115688654241824) (lf 14161240211)) (node (lf 134702591025317) (lf 8043744281021662281772) (lf 134702591025317) (lf 134702591025317)) (node (lf 104576584825608357357895706) (lf 9298239996915272777818) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528305946681) (lf 5903633721598635327502) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1318945) (lf 981883683873701940) (lf 96763197751344) (lf 1318945)) (node (lf 1564849) (lf 8043744282121173909550) (lf 1564849) (lf 1564849)) (node (lf 1876069) (lf 78071969841166) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 792716001010696212) (lf 3162371) (lf 3162371))) (node (node (lf 3825541157) (lf 1144016568994218042) (lf 8191291226307494019142) (lf 3825541157)) (node (lf 6107521035) (lf 9371927873127721943092) (lf 6107521035) (lf 6107521035)) (node (lf 909421) (lf 137999447457824) (lf 909421) (lf 909421)) (node (lf 3211569) (lf 6493974572352735019030) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p39000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x309a965c61d0c2a4b2a967c659183d4b3623885068ea31cb43a852cb8d96164a964c871258f23bc46f52c5917a1fea961c7fb117a23d2960c1e90cc207b295fc05303d2198493f52bd865a01a440e92bb91661e72185c0410412065c0e3430186021a8418552b980a6082c13f81e8a56f1edc95ac8dd0fa14ace16b8356a5631aa435984b8893f127c25286b4a55f4abc87f83e521e54abe1f383e321f14ab62bc85af0c4d4aae3698304a553065c0e252a78daa0c12952c36524654a8e029822b045a07aa950d0db07b6439294dc20b0412098a875d29b21d60f7487c529f8c7e18e42fb529d9bea0f5c6fb529b87ca0f848735299a52e0f4420b839708154a5e1f483eb08154a5639c822f0c4d4a4e32f8626a52307dc10290aea51f08141009098a51b014c1068086a517080c19452818456191c313400183fa00440008245035a4a0415644b391ba1ffa257c4b3095e1ad2944c05507de021a943c5790e6a1bcc35a528586f60e1485a528387f21c8c33e85faa5031ffc3eec8dd0fb949f6029927ca4ff0824029819703d9210e13f8842a4fb07b400f80869087014c10581ee9047236c421445388a6021a3e4c34d02fa208c47187c8a4f71cac41088290f2a1e4446f887709fa13fc34486030e9549e619d833d010d49de39686e50eb149d61fc8086a4e7230c4698824a4e311ac39b852d0a0d49be3338430a4db23bc410526b8e5a0b3c372834d24aa1d4a2fac5f50a1948f639c923ca45f15bc3618633245d49a616b8308a4cf15dc2c8526586b20d6c350861b0e99498e0a1815aa45b1cdc28552178e6e48b21a1c3431a7634fc90b87711a7949860a3834ca4bf4884443525985ae0c1291bc11302ed485e290872d242e329c91b879511be497c478878b1046496434586b70d821afc60b8d2724c248cc1a281430446057c0598b30a4c30d9459881c1066a0c2a92cca7914ea4964363836506c62cc460b864701660cd4209816106160ebc0c581870376021a92fc72d0eaa1d5c34386e30bfe33543a1850f19ea496e39b84710a66141a91bc72d104223b43aa87570d221b8c3058cd5069a050c0a38cf5243f1cdc23885330a19485e290872d243e237c3ca88ed242d487e91b872d24b6487a929c1c1249f15dc1da8598a43f1cb490f92530286497c34386890eaa23c40a8878b19ea21cc27e521f8e720d741178b31243e143c927525f8e5a050c92987430bfe180c3ab88f102a21e2c67a887309fd496e16b8351069e305c36092431662496c3a1862901664976133837d02b9496e39c850f242633d2921c6c10c6a496a91bc72d246e08d41178baf1662195431a875711da1e5446f924305ae305c360925b86ce1d12921c73906b2494c90f52378e721cb41ad835705ae485c60b88f10d821e2c4399253246e490c67a52538a1e494a92cc7450c5218c431a8d271662495e05983b5082549263969256a4671cb4919879511be4924411878b11e2495e3aa87570d0e17fc3a25249868e1a2c924525591e249064718822a4671cb441088ed068e1a443aa4c67859a0d121a1d2411a7a0d0c35d8d270c7a1adc92843438686329c9208d3d0e66319c60b82d70d9e495430d835706ba48cc9295255a48234f4928c7330e99319e69f85210db21cb43aa88ed0f2a23349208d3d24a21c1c18f8c66a4a7054467a525191da1e544488733098a131c66a86cd08d21d3423f86290c7a19141ce8d271662492e2b7922f8356161a1a1cd3f0a421b64396875511e21e2c41192411a7a1ccc1a1924b02860d241a38223059a2cc460b8645245d492e69f85210db21cb43aa88f10f16208c9208d3d24a2492c1a352518e66051c927ccf5249b11ac28543439a7e148436c872d0eaa23c43c588c1248234f4399924d02860d0c0a38cf5249e1d3431e850b1a4e11742b78696a49f1ccc34f850aa49b34fc29086d90e5a1d54478878b1046490469e8733249a305c1b08b310c8a4862926c6cf0e6634fc396874d0c8a2cc4111834d24970b3c63352419a7e1b64290872d0d7249042878cf50e6e11ac285814302a2329c3aa88ed11e21e543c5888711be208c924836506c62cc460b864701661b54208848302c210cc262817f0ab149261a486050e89490669f86d90a421cb492088df0f2a23b43aa52478e720d5a920c6b91a7e1bec39687430e8e18a431886351a4e2cc42bb9241194e0d8c60b80b30da6070413585930b320af41fa85faa4831ce4920822f19ea49160a89212a4871ce40a8835aa47f1cb491f52418d7234fc36c85210e5a48cc2879237247f21c443987950f16237c47887430bfe1d4291bc7390e5a48dc476879511be1d0c301863509fe2cc40a1923d845e0d6a91bc72d242d48ce69f872d0a421b643aa88f10f16208c439923d246e2ebc91a9233194d48d60a38225246a13f2919c53d246548f6287923b9a7a48e63999230a46f34fc29086d90e5a1d54478878b10e6208c1b78ca7028e13fc27e8611246b1a541a652338df61ce43be92318c864862917c6cf0e9948b6238850ca4571cb432a82210ea648a630988f1244f238c457522585ba07b2911c72f028e0d22910c8ef11d9487e31a87430d6e1b0435c8c171a76487619a8304a4371ce430d92198d9a1d3290bcc67242b1b943aa52138a161acc1ae52118a1617d623b8479006917ce2f980850be9) (ReplayFast.packedGroup 6 0x484639c921124254cf631f83b50b22102c2de8433089219b460f533ba57601a2908c739047208ec90853398fa6206e465881aa66f08542fd533390da207e442881ea65f117c24c52d18b5a17e2470c64d03c522c632687508c2722c4309478b82a21e2a05fc0bf17f6054405f8bfb0f171ce428444f78f16238205fc0bf02864b4427b80b3031e057227bc0bf028638fc968899509ee18540c7933502ba111c21780ad0162030271fc7390c461ac41ae48af8f2a237c3a244f7a5a22b5405f8143260213dc3bd8c1f266a2d4c151919f06fe47ca27bd2d10eea02fc27b932f184e4ccc0a1872f25a24c0461286350ef6307c99a8b53054608843ab88f10f1622bc3098e7906fe38fa99ac739046a0dbc1ad53338e72192432a8b53266308d4313532f8ede4b42995c739046a0dd433287650d520d7a992c3b50815078e3979315264a4b3a05fd2d10ede309c3bd8c1f0c9a4c040f192d1017e05fc995932d888e15b2995c8f30f1a217c05f817f25a21dbc6139301132a131426e856502c22fb405680b10dc6117c24b83b7085210ac33380c0a6074c0c42f40bfa5a21dbc05f53298e7208d41ba866506ae1aa43b241798c8e05e205fc0bf184d4c9e26284828f2308bc0bcc0b304cd02fe39792d126021dec60f864d017e063c85690e30eae0dbc1bf88f716a642f43c8826f0f9a05e2992c8710ea21e5434388df0e854c8e4778870a59f1cbc27f84fd0c124b3a990c65524ed4c7e3968756a5a34b4439c9230a4cb1ce4932531782fe056a968d31725a24c761c0815aa62f4b446128c0726021ce41ac86b30a1a2fec28791f2a5a34c046128143180e4c640a88bfb262a1cac98b86490eae4b4298bd301184a050c603931902a22fec98a93170e561ce44ca8bcf242a309c3b286f517da4c4c98dc11320a94c5639588ed11e21e543c588df10e64c52446c79111194c6628784c0a62f050c612872b26020dc4613836f16a619543ab88ed11e21e543c588df10e605445fd931589fe13f430186890e854c4e07b811ca61f1b3424152f58c6a4bd43a8530d88da11bc01a5301a61e2fb4980852517f54c0628a873926264c549808c270a2a1ce4353930ca62b4c04968531382a21432988c73926194c3e9808c270dea145439c8663261b0dc43b2530b8ede301a260c15117f512ee26086a709754c2632a93078e5a1b943a953058cb2189a981c8d311e54c06293852117f649c460352ff8e5a1d0c12192fd8e5a1b8432887528b4715c42d152f9839a076497c8c18a5f715e432f92f9879e1bdc2dd52f789ba15b297ac2430e914bce10782090b254bc62bc857d03d54bbe914875090ef1e4443b52e989d2021a972c8e310e54b862df85a0a5ab4bac47952cf8d1e1d4226ac57b0afa00d2146c6430c7e30949748c1083c74b943a840bf851a02fc60c857903c64b3c117823515aa4b5426a86d70dc616cc1e78bec89ab073426a52d596a60a8c32681cd0b7a1ff2967c5790c9a1cb439c81e3039a4b54967835705921aa45e786e50ea623b447987950f1a22d4408866f062e16f497052cf8c9a0a7439c8357179e1b941ad8143033e1acc35482c90af21cb40f181cd132a1d4c47988f70f1a1e4440887cd062e0c4408692cf063216cc1c5820f02fe07a414b80b5022605e45f6851509854ba635f8744a5c34b3c2d952d58c52189a967c3cf02262fb2965c66f2537238447188b6a44b081c100911c851b4b94146489da44222d23fec62f25ce19bc3fb88ef11690a3605f8c190af219340f181cd04e623d43c787fb051a1e4e3239294851b0a3456a478782261272146d2e7051902fe370827311e61e3444e80be84e71934120c72d0ea502fe05f86e10ae219340e685a10b4616fc1db8c1103c6090456a862f0c9a1cb43a988ed11ea1e543c788b50ff609cc146c36f16a502fe370859b0c9a1cb40f181cd132a26443c386b10d6648940cf82df051a082c11a8297017e00d43c9878d11e61d4a3c9c571113a16842d185bf076e30441d6839a8f0f1b8439c81cd06ae1356326872d043e08bc11a8ad516a60a8c9708752851b067c0f8427383c607341208ad504420a8c3388273086602d421642418aee190494a41e38c2a4b5410481e3184a082c31082410c6a2b54059826484874b1c47642418c2a187496a820f0412078c61287930cc6309c972872b041607cc32486210c3e07343a988ed11e223cc3ca878b0f1a237c45788c110221d143a1826315aa0d945f092d3182215bc14682c90d661a5c5e78311062e0494197881f0f0e21b41208bfb02a2142a120c72b09ea143c22f8613180e2fb426a824104861374889428d8c2a187430f862125aa083c10481e3184a1cac3c986490cc6309c972875311da1e5446f87450416098c56a836517c223d43c787fb039a0d5c1468b5325ce4b3a3c9c6b70d7e164c60841e58f261ff20f1c1e3132a197c33381f083c74b3c96a81e316a62f3c0f28c190dd2082410792cb182215bc32481cd25d24a6c2d092ed8ff24bae469889ca5374b5432486210c2a0734973929b15a94b9e11082a304e14b5697392d4a5d316f42df92cb1821489e9138612a5cf09b44ca865f03dd4b963728bcea5c71d64970d2c304e14b7e1608262a5bb02cc13452db8cbe306296cc2cf06894b5e11282cf06994b563338b52a5a71b442c952d18cc6)) (q (ReplayFast.packedGroup 6 0xf423b2c7350ec907be02981ee838b01040e2435f8e720d7a286c7370a19141e39b8506a59f1cdc96741a38afa068a1cdc57b073516ee2bc85ba8233014408c411d80a2047208dc0510235030602780c0822f014408b45938aee164a2cbc5770b2d16e62bc85b88b6f15e42db45b58af216d22d9c5790b65070e02081c2839701040e541c78082071a0e4c04103910d6639c835886b71ce41ad435d8e720d72921c72b248516562bb85948b3315dc2cc53b78e564eda9d8c72b2761493639b924ca74b01049d245918c6e16429c7c63b271d1fee39b87faa5e3014c97853cb86ca051c93d9222a7930e7420553c782c615523bfc77f00314f1606980d7218d4f0e060809b0c4d040e03481030f4a1e629e0c623047608e435a93bf88e611d401a409f8c46027c26a53bda27e45b41879028a77719442d053b9809e014c14a53b78e5e1cc464752c3a58609e29dac633035609329d9c5210a4e33a29d8c72f0e5a341a9d7c05509751d6632986e10eb14eb62348484a6fb1b1c9be53ab87da0fcc1cd53a98cb210ba9d3c6c708d61ad29d2c06f004e071a410c72b10414e8e9108890a74315c432986e903b216829cfc6550ea71cac3a9539980864e62976d2ed04e14e760ec914ea7371afc31887458e561d12408c11311a620441895107a236405418791068fe722f43f9539989ce120220ac03f0086115c20a53978082368c70782f11c894e5618c8300a58f1b2493447478e561d1a633c22518cd1d4e3a292c70ea522be2918750904322bc410538180824e029c9c731044a0d129c8c2c104d54e36020938c912f0104934480b85ea225c45e880aa71f00fc02082b5045609929c6c33506014e2e96288269187234c22e88c2a4e749cc34b47f791de1fda9c4c1ab1c1d4e1e0fa8e2ca6d701a49b580a8a70b195c2da5383946a17a623584868b2315dc36285e90b214e0619a8306a6ff22f444b52f58a1e146497a537d89ce12129bdc6510b3d1e6e465879b00d14d169a28068a6f30edc2165377912a234c4725375826e021a13fc27f03d51f0646d87c09183238c4608696a6e727b41b189888f3b1e7403447b790ce1e9646e87b689671e9425982b0a6e30d8c578536f95b20d8c57e536d87be136a9b5d3550f3121a643488cb26d31f4c0c253678272045a9b2c81b10014d8e674852319994ad695a87a4a6c30b341678bd0a6bf234c408535d8d864d6e46988c391861a5a9acc8cb10d11eb646d87aca6af0d5c413535591ba1e9295ec30f25794d4e09e80e7010d4d46027934f80aa10b29a6c36506c6240a9a5c0e9010d4d260578266944f289c5128086a68f28fc52080868f3b1e7408288b30f754aee03492bb10d54d163cd88cb10a51f7e46587dea68729bc5398086a683037c043533f827e021a99ec2c50586021a98cc22306ca0d2297cc65b052d4866092813309311cce399921889130d2497c85028903120434f84888a131cdc284450b8ff6142c313847908ee08c41168034a6170e641cb847ea6031cbc167814724c213f497cc82b106a21e296dc73124291fc637587f090bf234c42f52d981d6021a476c8351055227e15982928eaf0acc14b461990260d5e45e889e851b1cc496c40bfa5b602fc613828d0c32149c5fd428d817e309c326872d0eae02fc613835717c21cb431488ed11de237c3238643051a2b541b28c248ea723b4410872d0ea61a441a252d38dc614a43a8461988d61864283852d25a64b6e31c8c1ea5a702fc33486430ef902fe05f8bfb0a6e02fc5fd8619259f11ac283474da4da237a05fc0bf17c21d343b38c25259e237c47788210c8e2b541b2822324454b3e39886290e861d2435f83651822190456a521388be145c27d48718e62051c28d84fe8e9b1dbc603850f242502fe967874d184a2fec05f850f261502fe30d80bf0ec61864438814306b521c63a68bfb017e14e45f6845f259e309439593010c5213f443888ef11be1d0c35f863f18214b3e1ab8767184d49160a893348e9b02fc1ab8537184d0d5e1ab874c89831b84328875086af13045a9836f046a1ce44ca8991029205341ab86a10d660b74918c03524370ea424347fb8d5e142a3f8c113062d1e5698a92ce8f1f1a8416e847f075200d23c6c6670c4d1d36260933516a5156e39c924489831d3426087390ab648c46124787889210b22adc55b0e9a050c32a93010e5a4c543ab455b8e9a195439680bf2602156c30a8795184a4c6460384470c72191c60f8ad504420a8c3ab88f311ea14bc3c6878f17da217c3fd86e308be09d405a842d076e1e1c5e747958c86156e39c855b243230922add3010e9a4c646038447132226540a4814d09aa156c32a872d0e721d5c47687950fe222d490d9305183d486e208862d0e7202840598ad504420a8c337824f0b7a06949698c110c4e16fc96d455b8e9a02fc4ca89910c3608e411d921b184a4c64603930d029200d41d4840b0ab612023a6c7390e9a309490c874d2427190c612474da4262fec3a6850f180e49760c7815a9c7f0fd4043474d8caa1cb498087390eae23b43ca88b511be1d346128e3f15aa08bc32380b324ba0d6a71fc72d1c7e18d43a186b70d7e4cf4608474da4261ce4321874d0d3a1a841ae8621045e2b543ba872d0caa4c043ab88f50f1e1fec3a780bf0a761dcc60f92e725f22f3a909c9951322) (q (ReplayFast.packedGroup 6 0xc64383541da68a1dc463653ffa8664d1621e8515138a270439d853718de1df4926846b028605440a7814b186a48cc1b18bcd066a48c41824b65845e491a4e1c2d70d6910f65b2843d287a14543b78c6f0a5e507c621443d96ca312c62a843d0a1e507221ecb65283a2d9439d843d137f1b1c3be443d8a2a2d9435b93ff119e222462a89bf13861dac635853918861b7426385550aa61c1c381818103060f94103934508792d965b2876f0ac2158c2ae85150a5e310c3bc943d18d631bc4e289c10d7250bca0c8ae5287e23c427b874524860d945e68c3505ae12040b08305075e02c41998331010d50fe3718754a87b1dd463654318db21ae4a0b4b659896145462a94310a762d94287943896cb312c5b29439a47231b25b2c46918de315439d877d09c250e40a18147186a50bc99a847f16ca0ed432a8c5f263e1afca1dc8f109ee1d0aa1ccc6f0f2a4c5443b84c111d20d0ca108c5f286f18c435f8742a86b190c9285431a86250ce3b38c6ca863315462585150a1e1dac63586b90a72310c22f86dd098e50bc3a188e511be23a442f9323111a4f1e24c93c709f950be31486310c6a317c92b8ae4a85b08bc959542b847250a611d930ca84f1c8424054258dee0f3c23484dd0971502e377940aa8470f3c21454218bc64bd2a0fc6e30d6e111c36886d52832317c5e68ae50c620d9c0d5924311ce237c9bf87f32442161c3a8839d0c1610340508252a83b1b34636541b86de4f52a0cc647016610429e9c8f109ee23cc44a885f0d72125c3818707076e16f418c85b325ea1aa462f856f0c624d6c3a282e527a5505e91f84fb0c0618243a182430ea150569818498a817178c2d985b90c2a1984979940b03d1504e2628702a823090c3a2540f8336070aa06c1512421502e0cb8592a81311aca03c3b5090d48c616c9230a80b1d143a683468fb321843ec54038cba1bcc1f683fb0b65500632e86f30b7616cc10785fca7ff13dc3a186310da2317a9fec20f03d14fee4748742a7f3067c0f453f7873e210403453f58d76160a9f9c8e308594fc638193ef913223329f6c8c111e14fae18c8302a7d3026406053e789ee233a9f2c0f727c704dc08b53e1843617da9efc6bb0b821c129eec22f06b94f6e10d85faa7b320143cc482b905621ca97ac63f25e949862939260a7af1e6440282aea7ab08d492353d3860a2f329e8c46b076a11fa9e7c3b508d21374368847ea79b111c9e5c63f26494f0e2238428a7770ae415b8086a74f0b341a653198c7e4c62964d2c90e854e460b28556a6f708642fb42bf857e0af4043536b81ee045a98cc6d125eb0ed493352e78f322014158524f8da2493a971c4bb097211d408b52dd898e1c0a94cc22506994a1610c85faa4c349c46255215872e0f42909c77f0f111e3e16f878e9f2f00dc9b5450b8e6e142a244c7310911319e39692e28f931cc43e448ef84464f2a471c04f2785237639592f48ffb0a8c3fe45f58e6e17d246dc0552531234e398926091a315c49dd47598e5a1d62465c737274d23263988c66918f15c49bd48c58c764e4213fc05304fd22fe3989318917b1cbc90948bb8c9e4b9a459c64725b922b63969214915305547cb48a7870e4a121a4c7310691160e2b785828b3f15c42cf41af807606ba0d8c03b036106b601d81ac874700f41d1439f807a0e7a1d0c03d0741029e01b80a6814700dc05140a5806e0292054c037015104560248114820f00e408340bb808e02ea0eec04b03b9077e02581de83b7012c0ed410b8072042a1d2c03d0749078602581e0821300e40844105807204121dec04d07790efe02683be877701341dd43c3809a0f0a1e0c04d07811d5639687548b4315c42d0489391c6224a3cfc8ef0f3d2266477889890b723bc42d480d91de20323c1c8b30f0520f6459883c8fd722cc3f547e191661f823d4c8b30f51223e45988a8900722cc401485591662152424c8b31091211e46588a69077232c41d47e991961fa23e2c8cb0f891ee646587b8906b232c4234195906a065240bc835102d1fd641a87f48f9f20d43e74861911e21823e6c88f0f99184e45e8612915722f445d489591a62342404c8d31011220e4698894906720cc441484190662102442c833115921be419886e90b320cc42c484d9066213243dc885115520c64428830900b221440247ed910a1fb23f1c8850fc5100646e84008f0323743c0484f91ba21ea41cc8dd107120b646e882c8eff236c3bf47e591b61f9234bc8c90d2d1f6646386968f43231434b479f917e1a5a200c84f080106563ec819480d31e8403447998f3e01a23cbc79900d11e263cb806880331e2400c47838f0600623c2c78500311e063c08018905720ac41a88f90ea14b86325857125c121ce2938147068e1a5439683490c221a44305875111e2238c4398502868b1cc41a2434d8e620d321a3c731068d0d2e398834a8e871cac3a1474b8e561d2a3a4c72b0e9113fe39784fe8a071cbc28144fb8e5e13ea27ec72f09f9140639785008b0b15bc2c245878ade161a9d5c57b27554d9e0289366a7031b249c053858af24e129d4c44927511e463238790882b18e420a52cd8e6e4b3295fc209257d4b0602992c0a5e715dc979531380a24c4a959c73925654aa610492a8a507086c94141e980a607a20f5c05303d507b602981ec83e3014c0f843d180aa) (ReplayFast.packedGroup 6 0x547e03280611f3204143dd951d8f5202a2a8dc07d048e53fc86f84b100ca01847cc80a30f4e1ee408582e305e2430ca8cc727067d545e3ef87a70145545603280611f32028ca648104a9ff53fc1ec90db07c64374a8783d921b60f8c86e841721c612c40b9936b20ed544e0798104aa230184033826f011607740519509a6aa1f9aa7cc7330ef912c61e9808129f2437c1f383e321ca4374258950909061b1ca7d54ff87b2436c1f190dd29fe4012a84d4f921be0f8c86e83d921b6105c20d90e31e525424a7c90df07b2436c1f390e52a2216b485383df21b2163c84f81930afe04dc86195031f315446a7c90df07be43641e983e321ba0f9c872808108920ed42fb44b189624014a7c90df07b2436c1f194ff21b9543e20d8f28896353e486f83d921b612c4a86c0fb0239540e1789502aa17438ca84c1752009541e3d28104aa07019403381b12a0a042aa7cd50309c653e486e83dd21b20f5c86d921507ca43942d690a7027240147cc80f1027e430c040806500ce0f4c27685fd0afe163c84f82f10326041c0d895058fc61ef2a81c13f218604e480284e329f243741ee90d907ae436c90a83e521ca16b4853830f0cbe166c1e5847d0b523e64078806d00ea020403280671be237cc2f0847b0c721ad420886270342025c01a82db038e427c08281930f6a1f940ef5501861e064c0ef54f982724014a7c92a129ff105c20d90e302ea3ca2a7ecf9900ca01842028ec101160414a6480a4a9f313b409c900501020f4c33e85fd0c7e0ed4368859921b253e41ea8f2921b6105c0ba90e2a9f719f42fe54f987a6112420d90db25420f542fe858f21b153de04580baa9eb0184033824905591a4e39084ee8d1b1a3434994f3848253c692a8344a9df08440e352cba5961d0aa76c6d5060a0c2410981c4a9d7143c28c9464a9d3064c0d881df0afe166c2fc4e3f808638fa00ad33b00d21f1c4268115002a0eeaa73c47109793e9e7dd8fa7048e3abaa72c8950e0950c62919430892f1b742638517092d538e35d86d90e0a2354466937f2442160ca70c5ff0481537e3cf88cca9bb4ddc2c146918d220d12a6dc0c9018e42daa6cc0d501963c8a7d5c039007a00ec7d544398872018421f54d78dc24bf496a88c6a9ab089413a521587d24852a69c89511e5096612c81c4a9a30edc24e54cf826a046aa66c16f1e51532e40482f6a9931ea43dd54c78db21d52a62c0f70231530e34794c18c1213eaa5fc2cb062552f60898312a977089491154a7a94e1e52a5cc6d9291152de36a86b4a94f21e443b88ed11ee529a633c65518cd52d618c8304a967197c37b83cf0b6552c61fd85fca95f06ac3618584a95b0b2c9ad54ab8c220d32a54c8f12482234aa53d31f0eaa182c348834c91930d8c46454a58caa4c7aa51c36d10621e12a50c6db26b5527e11288d2a93b089443c88ed11a5526e1158266a93308ac14b5497819a02a2a4ac1470695524e0d582f4a92318c431a8b28a91f19941ba8764a91b10cc216548b83b21fc2a44c74304861d529e0d3c106b9521e2bc86f70d69508e32f9422a90b1b4c933540b8d8a502aa41c60d09f551ae360863528d550ce3329432a90318d43a1547f8dd21b7c69d547d8dde16eaa2dc36f28b551ee0e08300a7a70b3c9e954798dd61b7c66b54778d8248fc3ca547585ae0d72a39c1c10b2551c696a93a0a8df1bdc2da546d8dd207649d086198c320c42a35c3670e9551a6364833524b1519e16b8358a8cb4c543aa54638daa1212a30c23b06b5517e2de85b4a8bb0b3c0a3834d0c2221c2929c6d124a5516e11a92b2a8b3044c828545784460d941465455912a1c1aa29c0b30c8e08ac1598266905f20bc3dc8106a8a3047498980f906b1513e3cf88dea89b0a743c85449859e1fc2a22c7d9093151060c58086a7a70b2c5ef536582264cba90ec6c92439498608986eb265d3fa616783469cf749ec1a34e798272046a21ed2390879310e36a8482979b11a4241443d9fd21dbc63792611fd249c46368fe90ede31bc3bc8c6b0db21d5447884f7087a1a8436886d518be2f349cd8363248630d45728791045e0dfc923443d9fd21dbc6378c4b18da1de463586d90eaa23c427b88f3031e1ae421e872b138a27049b29441188639f473d8e7921c6117c9ad82c928921ad437c872b0d721b6422f875511e639e49ad82c9288a1cac4e289c106b2491c0a681490c4208e49e98035098a512e1d4847ea89311bc08e905502d2058c7b2909101324c340a994478472491aa20c37b06fe5104a22cc35028e4a94572944381660582a20c79115ca490c92c8bcca6cb1374996525d828649727f4c43d259e3154636843d1896146c28793650efa1bec8f9837b06fe0e048de919f2202476c069820303020cb440c881d0f4a200c158836702163fa29b2cc4b18aa146c636850f087a4d948f9543f8cc61d929b2c50f0a360dec1bf838106e246f48cf910123b630d4069820303020d941b1832926ca0ac27b9d06702d23dcaa1ec135022d50ce1b98764a83b1e943cb53ff8c8216622adc371285910f621e852d0ab64ffc36386cd0ef94ffe29b843ca68b0544916455ba68a31b421e851527fe31bc235941d18d61b64399861b0c7a1914916855b18be2b940a18c350d76088c3aa88f311e222549208349069a0d841648bcd09060c14a17c4c5283f)))) (q (q (ReplayFast.packedGroup 6 0x225445c5597a9a60902acac2150395564e165879eab23088c1a2558f853a19baac6c3b50b21562e0cb81e8aac7193436c85cd2ac60902a14c6b32a9a50a41ae52538c8e494aac4c3a907354fae47a88f326fe22542c28705034a4faaac3c6a9060555aeab588f4ab0b163c2425583838219041315581912622daa72d4e511e555fe2e685852afb55dc38252f5876a4bd4240848707f655ee23484eeaaf317342c155779126233aabad221048155ce16d83048bdf18fc205841324ce03942f885ef010d55c61358267036a08c401a556f88d6310aab6c5bf0b0555ae455866eaad31b041b18744aacf22743a8556582a24932a39c64128e5558e44e866c86870d0c6895561a7420764aafc8a1102e0c5a9fcc5e727f216eaaaec0f901f61c3e38d870f0d69556e17881acaab34a4c1e8555781f603e435a55558cce4a02aa9c0cb014a1e9c41a83baaaa303c4083554f8bee51f42fe554d85ba08e41ae554b820e0ca4aa4c81f0f79551e1ea838d020a543c1cf483f8fc620faaa2c59d03b9550e06a8853087555062ce81dd078221343f7553f806e03443c4553d8806189aa9dc5a909520f42a9cc0cd006e0124078879caa6f186c208553580ce018c02f953390d2134aa98c38d073d417e026804920bd54be32e8764aa37546c3ed47ab873e21043d5552d8bf654ae04084eeaa5301ec2775525aa1e0412a91c663085d547e34c86a70905545630a8410aa1f21043df5509827a13ba965c62d259553fe1ed879aa9fb0cc41c554f98c8a4e963679250a543101c3134df383fe00ec024812526751a4e10d83fb0e4e17f2258c12d01e2124c08a44a189de1b1c37786b4887f11ec23e86b48323018403284b1032242d421f80eb01ba038c86e8f291d820f5c04590db1f32128405287a70f72041407780f10232401221fc191216a12c41e9843f21b20f841ea83dd21ca436c86e82190d024a2401f84190836104c30d929f0c8e16b414d82c6887f064485a84b1008610fc86e83d707ca436c8728219251110fe0218191216a12c41e9843f0432021c028804f200a3ca47cc80f129f910fe9508191216a0f4c02184b100aa021c108909f042e430ca848ec100ca01847cc82f102161eec3d480a50116543a0c8c43f21b60f5c86e81911d820f549d245a585b60cfa21fcdf31be253fc86f94f921ba0f7486c847b08fa06447609509087e137490a85a90d6a16941cb80550d265452a8dc7e503b95456871803f1be237cc204842f0c4e024c0d0803501fa03e4a88d0770f8b05c48024693a9fe157486f443fa9fe437c0c88ec12a1212c41e9843f09461a4a21fd4ff21be53e486e90e103223b04a84803f09620f4c8718541087e086c393928909de03642508f28887f53e486e81911d825424a7f90df21861c84a7f90df2a1212c41e984ef091612ac1e7900507ba43647cc80f100ca01841e983b50be617e4334820f087e429c429830f0f8a0452a7cc1911d825424a7f90df09620f4c20384170832106c9d484470e4213bc25487650e4253e2a84d0e507ca0f8486e93a5880a43620c8d51b213e010414e84b107a60644017802501de4e9410a80872a123ca406f90dd07ba43642c7951f047e0712a84c02507a601042588215010e03bc05080b501da542486d83d529fa4362a84c46f29fe437c25883d31be237cc2509508aa1703f435a5509804a010410a8087005e00c41e885a9089e13bc38d85e30d6a0b6c0e353a5832203bc87292a107ca437420d8f290116545412490ce8323546c84f819121ca4a841f290dd274a0824a8790a725423e64258806500c2022c250826f01761ec408c87b9200a53d60788104a74b4a8487283e521ba015402084b107a6112c04344a1a9fe437c25184ab2a150646a8d909f008253fc86f84b107a60854250871b0da211f436a85f921b24e940e581c70616166c1ee8087047e064485390dd01be5442250d51b213e08547cc94ff21be12c4032806100ce0f4c6f88df30942436c1eb83d521ba436423d858f29ea1ad40cd81c7038a0b8c17e823f0216430c3dd87bd1006207c1589525065d53d638785fd0bf21bdc22b84ee894353fc86f84a10d4e16a42549215090d1286a8d909f042a12c402092892a120b8ca9190d907ba437406f8f29094253d4136826f03d2429aa7ac2e31f32019486794f502161ee4400552380aa08547cc804129fe437c03280611be237cc23d858f072e1ad4085819b0f76071401a87a9047e02240515509aa36427c10a94ff21be37c46f9950921b211ec2c786b50336071aa84d51b213e0854258804125123e641ee90dd01be3ca425081c3047e022ca7f90df0962019403080a30f4e1ee4a9144a18116546c84f94ff21be018403383d31be237cc0198191032e066c85386b504de12841e8859b014a54240ee55278b1a071aa92c66907a61bec2eb90e5042a54762c785fcaa373e64a92951b048e12c4a93951d21b60f5486c8e3f00a2013c8028f2901e2022ca8a551daa3654942588055048e549c1e98087003a53fc86f80652a3a1eeca91d52302095446a888f28aa3b0184a8e552780ca019c107821b214e430c0c982f1021654140d65525848e018495095250f4e02a2a92d4ff21be3e6425880650f720414077952381e240142558118aa37546c87283e508964372a90c5a90bf1546e123951b001e) (q (ReplayFast.packedGroup 6 0x71ca939584ad8312dc81481f32d820b8ca8c917d092607cca8c917d00ce018c02f80ef2d8a1becb63c4d72a0e219ab62d51922fa0cfc09d90b32a6615348bf56c1896e40a4033806303e603bc08387b52d8245dc2d281d322f916961fa8e35027e1c9cb5c847d2a32169418495cb2d87163c2fc56c181de018c08387bb107a12dc814806703e638d41c696bb074245f42bf813f0e4e5ae41fd95190bf21694ae556bb8926018caa887b510465aeaa8cc13f2a315afe2d681ecad7b15442a3917b082e4602b5dc067071a0eeab5cc13f07f657beb4684eeabbb070caf781c68b1b46042118f3e896f03e407d81f30b1a45b409b84b7067e0e1c7198e3506f65772b4dc48b023516360f9802f1c6638d40fc81ff040e44fc887918303da16acaab86d50b191b2638f9556896f04dc36480fb1c6638d425b913f03ea443c17f86f7023557b6b4d8f3e896f04dc25b91830d9216b48bc859b05c63eec033806301de046c24583c12bda211225bc0f720fe03ec7198e350402081c887916d05fe12dcb4ac38721651b260f9802f0d92460c0fd96b48d930b8c7dd806700c607cc0778e331c6a5a54aab86d30d925ae42fc569585c63eec07b907f01f207cc012801d0d320c1409b96bb010e12dc0c590b2896f04dc0b39695096e4602b5dc06700c603bcb5cc3ef07ea45e48bb81070f7620f4a9856b781f600bcaab82ff2a4d074e0f987c1104603bc0178493022a0f042cd81d32d6b07b489f56b3825a03bc08287a50fa2017c0c2855122f6107cb58cf3f2d5f05a40b2902901ee41fab53c7012d4d5ab606880a4ad57023405256a98dea14e4a1f56a7870e45b2b52c3d707755a8e10d8086ad0b5a14b50c38122e95a7e8bd969d88363cfab4dc28b22e95a6608287bb0f525a1e04580c501495a167dd90b32d0a4604b43917f02b659c4814816901e23cfc2119179083e45ec2a783d7020a1ee4aa15697884645e2b4ac163023640a2b49c13f25195a4620f8f3ead1b5a342ae9180ad1f1f440c2568d89ba15a4b4290b2ad1708549445689883645e2b42c16702d65a12b43c1291f755a16814966520fd159e1fb856709dd5a0e02694fead0300740128086acff066c170567d8036008c04342ff85fe0bf435a567b87ae10ea945c12b05da4a2caa4d549021559e637886ef07a159de90a96758cbe16d2b39c1292a2559c62539664acdf00e40c287d10fa61e94004c79b00120412999c4db26660cbaaf4c2092bd159b6040811a8f3b00e43ce566b807204b41f1879cacd30e342ce83bcaccf022c051566582725312b31c4690985038601f80e1010d59861cf88391089597e21584292a2a5976333962ca91f14e4a47565b884a189a13ec27d050a189ab2cc0f32a8d595e3da8104acab03cc1788106aa3b0fd4a8e458d8b1a0c2ab29c7992ca3207c194564f81e61ede09681050f6e134ab26c0f726cd592e01580c0ac9307d40c981b0ac8f11a427086c709090016424933b000a0eeab22c639082549d60759274ac8700f41ef933a91371614449889a9ceb39d42a88e70ac83026426a563d8c4658f2705ce0f1c1639141798d9eac7f031c6c4563d84d258a4133563b8cd637dab1cc6450d3a4942b1bc0d1015158d6176812b020d58962bb8579181a30442e28c0ea70f58949c38e18ac6719fc2f956318f760412b17c0d92c5b024c060562b808200fc13456298aee15f4a77561bac363062707ce0f1b460bac6cc4e0f85da0bc470756279c420bb46cd5625840207ec70356238f2e1e940855621ac3e39040fb8e2cac3f08140fd8e1aac1b0fb4b06561d84de3642ab1c62b2ac5586e2df8c1eac0b15dc2be96049a27586c68485cd1a25586e2e085c51a15586641e87c6ac2f01340248dc2ac2b034c97356138aee15f410a81c6ac23145c22f84fcac1f21ec3cc560d8af215ec25183d0ac1738646d882f11ca54f669ec82acac130c2c1495607a7721352b02c213038d580e09481fb2a7158066f58de505e2365aaffc5770af2020c04085f6abfb1b2c92855fb829e052c01a55f98c9a1b6412054738da651caafbc5230a3231e2afacc770a3a3212968c3ef25a14aee95d84d2abe7185430d8296abe3067c17055ef8c82499a968c20f25a157b63d28106abd708340f655e9832e070a24bc45f092d579e36086bf169957960e3830b042a16d2a23c2dd288d578e2dd93fd0b6557862cc821524cd577e31f83ab0b3155e63238268a25b1aecabc4eeb9dd644b41239180abbb0e2caedc70d0e321ad2341c6830715576606d93e8abaf1acc28645f5847208ec2fa55d588be140aa2ad45511e5574e089906aaba31124a1155cf8a1e1d0aae6c6310b824faaae5c5790dee52de23494b6ab931b8c22f95c4ab8f50443a855c58a1e505aae1c1350231570636e850f098e4f9e3a193e70e0556fe16586eb0f3d56f62cf8703076e131425c55bb879e52ccad784c30b764d9c107802f03d156e629a8764ab6f0edc2198428ab6b04dc08d55b39132237aad8c07b022d4de69bc849cab5f0f3c37b84b8915f1b8c45753698f364da2ad6c4330b7a19b2ad5c5cd0e0556a61758584a52715e494955a7873a160aad2c8f3112a1c0aad1d2210981568647688f9048155deabb85848a5714ac28347ff819e0ab405193550ffd567eabb8702ab3b0b6c184559b8482182c1a255998e0a) (ReplayFast.packedGroup 6 0x12c638984ad2bdd113e3d596ac81c33eec096917d025242cc032811f04d6460c012802f01c20fb41f9917922ee0e34b30838d2cd20ef489f859b03d909ae7dd802504d6113c094812d216612dc8be444f84d6113c8878fbb004a007425884d722fa0fec25b90b30b16021c06c96b08b17009425b90b307f6074c077802f027204fc8b682f1020e1ed43dd87e50fc245d42c581e905165ac22c5d13f277a53a226bc4b104d61f0c7dd81d301de007408287b50f761f9441e858b09ae45dc1ef96432a620e941cf91790afe005c1f7928925a217e489f859b03be554409a813b2779162e0e980ef01860394b35917a89af03bc08287bf10de1f0c0e98025080a45fc8bd966b07c6032c2a580c301aa3cfc2698e3f216604d4814849109265a5c8c044b1889e1bec39180ef1f7604143de881f221e074c8b682f1065d09ae25887151f761f0c76c84b109ae45f4096871b01de04143dd81d30b5209acb35964322f645dc2c594fa84d75a048be812d00c2033406880c5216645ec1358f3e8e37074c07783d307f252643ce45a981de04b408287bb0f86074c061966b2c8645ec8bb858b08b617f226bc7c303a603bc012801d07f61c6c23e917709ae40a409085a9010e57bc061879d07aa0f748bc917b09465774af691808b5304840e9813d2c3242cc8bc83d52a71135e1fd87c303a603bc012801d0272021c06184d70f3a0f548bc85a7895657ba26bc0f720fe023400e83fb004a04e40438065025204ac859916d2bba036cb5c917b1e7e122c2559179071a554a258cfbb1c6638d42588121025a04ac814917d22da5574b33955689633b647dd80ef004a007408285a90186018406680d1018a42cc8bd8f3f07f25774043917d04d704d409d968920520fe43df886f0f6a1f04014802f1c6638d424984b104d6135c9de838d0df603042d382872a7a45da2d4ced91f76113c88787c301de074c3ce83d3020a1eec3f087a9004a00740188e331c6a02940088013011a022c83f8f3f01ee03fc07e90290d6a16a48be870f2a7645e41eb917b01be021c09f916d05e206c42bf94fa8b5303bc0e981052cd609acb44917a8b4b207c19744b787f616c2135c3d90b510986130861b04d5113e7dd84b720525a143e192ab216604d422781d301de00742d2879d22ee030c944954722f15a167198e35025a04ac8be916d2aba5adcb33c4ad2d711f0e01787c28b4b12dc81492ab216604d42278fbb03a603bc0128e331c6a169471f917901864c5e026879ca55712dc81480f7262d1f0e026804b22f25afc89f458d81aa04a40e980ef0f3a013402381670b1a45e2227c4b7205203e407d80311c6638d41e987c322f216948bb83df07ba45f48bd813909565a041e8844f094112de7198e35096e45e42d2917725560f7c8be83dd22f6105c8c083ef2bba57b60b590b2abbb04f40749680a55712dc8bc83ef1f760484024803903a6009401780312bba54ecb42807b01861e6c3d3968d2bda42cc07080db1db23cfcb33823f0386071416d92aaad1b00a4012801d005e38cc71a87272d724efc17f833ead0b00749449619827a42ccaf6c16b2302108cb5855dd9c6a38cc25b91790b4a1202ac2c0c30f39554685980d52a43031cb4f45a587de00a4012801d005e163c98681c705b61b5495386b50e22548225bcfbb0052009400e802f0f8612dc8be85a522ee163c9868c43038d5266068917a8b4b124c090802f071a16a4aa882e3038e15fc1d085a5106d16a624987b50b4b208c1dd44b78f8612dc7dd802f07f616948bb9585293216a40e35585821a009400e802f0186021c09f813d277a42cc0f480c72bd952662bf838d0242012401c81d300d221041d047c387b20f548be85a522ed12de7dd8121009200e40e984b722fa0fec2d29177071a526424a91812b0a01a442087c30afe0e823e1c02f0f86071aac2c025003a030c043813d2166549e06a80c72d2245eaa4cc38d01de549a3e1cfbb096e45f42d4c2db07f600a4012801d005e38cc71a930d0daa1c3c18296b92b9617e22d2c02f0b1e071c16d85a5254d12de09080ef005e12c43e187a5096e45dc2c781c705c6041a25bc4b10f861e9409094992aa215fc17181c683a700bc0f98067096e40a40e9916d03fe081c88791830b520fbc1fd83f522f245f48bb8fbb2d760b8c18d81c70afe5262a93c1150f8e21241dd5499871a12c4b0c83a08b6304f407045a983a616a42d5c2db254d16a6012801d005e00a49868fbb03a645b4103918303fe443c0fc913f03e6071ca93858f090a07b4b4681d322da07fc88782072306163c8bb857f004a00740178029261a07e489f80671c6638d42cd85ad0b56178c8bc86b5071a03f41d0907f106e210441187bf077e59cc24595092165169e2d381eb0cb617ea0e9cfbb0b52460c100910f005e07cc0e981c3038e19040fd913f03d208ac13392c10da257741d985b1293204ec859917d096e40a4b59816b23015266b4080d906f652622d8c1f303a604fc392833e83a707cc01785a9230607ec89f81ed0402443c012801d00524c3403180ef1c6638d417182db05fe572c7dd85b1020e45e43da81d32a335a148be41d3896e40a4033806303a516a6012801d005e00a498681f3006238cc71a8fbb2d8245e41f796bf227e07d488795190daa0bfc2d487112a7656142fc5519aa32))) (q (ReplayFast.packedGroup 6 0x48dc3e784b791f249da1ddc529077512c692f8558889f11c429a8506877722b491b87cd11ed078615d92f883a718b4ab440fb8d72571a070c22524d5019609094f4802f03549b4400d801a005c24584b72cda40a200bc0651f7600e400681d301de005c8bc80e101f6460c10782150436078489f910f22da45f402582f1020e1eec3df933b10de113c1dd84d281f703ec8be801722f203840328fbb007200340e980ef020a5b1c3dd87bf0e0221bc8b684d3041a44fc025933b089e0eee8c0853f22fd03ee00b9179096e40a40068081010a00c47198e35095657bcb3c86c72aad038625b902901f200340408085006238cc71a80e123060f9c1f0917d22ee12acaf79679087d038601884b7205203ec07c80e122f601840328fbb01ee41fc00680ef042a086c887916d05e207848be81070f761ea4b5583df1db210148bb41e1896e40a407c80fb001a02040428e331c6a1c3c2d34017896e40a407c80fb001a02040428e331c6a005c1ec83d507b645f48bb91830e1e11f4af784ad2aad005e25b90291f76019400681e1227e0824887820d22da03dc83f96551f76074c03287bb0f7a207c3f087b5104600340f0913f041a45b4104910f05e2083c8c183c10776005c0d885c1065d07860268065096e40a47dd8039001a020403e81d301de00a426b8f3f018209b438f916d0962107c8bd87c3221e08548c1859d0782211442588230f4a1fb443d88650f12041c0f0831f0bbe046c21b84a709b245f23e1c04d09621c7c8b680651f76074c07782f1020e1eec00295270f8512c638f916d00ca12dc8148fbb01ee41fc00684b1042a443cb2a800d09ae3cfc03e80290182199c1db8e331c6a1ed441183bb071a45dc8ba82892a7a10a2258d1830b3a12c41e0536d81de041238fc4d71e7e00a4006807d018209b40e982130436443c8c181932a81135e0268065096e40a47dd803901ee41fc00681d309620f041dd859d071a460c8bb82150436443c8b684d726761eecb2a44d7819603148bd84051db112c60328fbb01de541c4224065896e40a47dd80f720fe0034040807d010a074c0148e331c6a0194096812b22fa45b410684d70962084c10d913f22f2555c887918303261c7caf7848b094e460438d81731e7d1c6e060826d2a8112de38d84b68b1b583c2ee44b7896e122c2c69518a5a359d41e840ff81fe542a2c6c4b70092074c249849122f246042278423082e3cfc8bd83e325a241fc7dd80390f361e9cb57858d21654b4625b84912302124c8bc842302de3cfa927c0c51db120f631f924e896f12dc3e1d6a121651c6e0908fba8b1b055476c808b014912de024810d001a01f40e980ef0062048c0b1907f01fe03f47dd8039096e45ec06a80e126761e243e38823022a05acb57918122ea3cfc9f4828b084644fc9de917904360f042ce918284d700f41ee933a831b0fb404340e187a60f941eb918322f238cc71a83dd07c645dc8be847d2a761ad2006c7c30e3604d42c6826b230606348be83e701c23eec0e980ef004a00743ce8105009a011c00687bb22f23cfc41e80db010e0fa41cf91768e3716341359183031a45f41f380e11f76074c859871b22f61544b3752ab90b210ea38dcfbb0b1a09ac8c1818d22fa0f9c07081d301de1e7402680472d3a45e22c6c58d22f2030c3e1826b230606348be83e701c23eec0778025003a1c6c0438137026a45b4859870101aa031cb63917b1e7e123c20f91808e3709ac8c1818d22fa0f9c0708fbb01de1c6c8bd80d5216645fc2a581050f7e21bcb5384da8e37020c2c6917904d6460c0c6917d07ce03847dd80ef005e0fc48bb838d2cae208c955871b077d4aaeb4d87c28b1b03847dd80ef020a030c3e1826b230606348be83e701c2009400e87bf10de16348bb83e9010e04dc09a916d21661c04b5e84da8b1b1f0c07b907f04d6460c0c6917d07ce3eec95590b30b1a5482955c7bf10de1eec41e88550f86113c8c080c304d6460c0c6917d07ce038409a968107d645ec2a2936d074a173421c47c384d6460c0c6917d07ce03847dd81d301de40a4024879d0f8612442499181089e45e23e1c1050f7e21bc1f396c709a61c040c1969522d91eae42680688e37166c2ce96b48b530a2c9f4444f882e108c8bd80cb1e7d063613591830b5245ec1f2818d2166113c8bc83ed01c23eec3d5902902725a0438d96b08f5703540e980ef00921e7238dc0d92166108c8c0816b20521b2607b81568b53113c8bc841b031a5ac4859444f831a42cc227917b07ee16a481481392d02037cb5845a9831a42cc227917b096f05acb5796912301113e070826b23063eec0e9818d216603541ed804d089d128638b870b2aad06360708fbb004a007409e818d22f2510407783f32a8e45da227c0ef0f3906360c69029027a009400e80311c6638d41f6808701b63cfc0b7907f01fe03f422781752301113e1f6813d0946157c25083d0831b04f4012801d006238cc71a80fb01f2113c8bc83ed0956021c1e8818d0941113e13591830b1645ec1f2813d01c23eec0e980ef004a0074026844f22ee0fccac28086889f03dcb2c907e81c33eec08f806502520484096812b216640a48be916d01ee41fc0708ed9011a12dc8bb84d722f20e34227917b0b170fdcaee44d79c6638d41f684ab09621b24af744b781f238cc71a83f3087e) (q (ReplayFast.packedGroup 6 0xf3caf152298ca248a2baed0b5205605a47a0575b876e10c2bacc6552ccd0d7e1af86a90ec94f0637b93c0aeaf1784a594cbb8a5232eabaac65908921a12346c72d0d195d4e32a8240aea34884afc559b8c9a18b4b335575aaea237a346c68d0d2e4d6c47688f32b351a36307868cae9f4ecc692574d8cb64cc2ba5cb250a4e2c32ba0c639008600fcba057498e6a1994998574782a2519a9d4d7450a6e58bc9d457458c7211242085743816202b4060842cae831124207573f856a5cf61158178ae771124a0c573985ae21bab9bd6c52bc52cc659485c116615cd60bf8158ae670dd49ea55938dbe564ab98c65d0b655cbe46a8702963b010c020859889731bd425c40159602005458e572d8b7a52ca23cc479245952862b894a0ae571b9c9705729886615b2b93c66b23ed5c9637894e6ae470f943cd57218cce10bab8fc3e508755c761e5971b8dde16ca13bc04b008e09dab8cc16f1eed5c5ea398ceeae2b014c02a85baadbf192cb6f571383b222eab88c64b0b8a1b6c2d0570f88665062b86c5c50db61c12b85cb6d29662dd2b84c52d0a1154de059953702f10eae01983ab2d750d26280861106914e9632193a4ae0f199c2145705810602042fe5703a25a5c06ac0866cadff18349ad56f7a58a22ac138866f28bf0734a2f418981660624b7b56fd8cba1bcc2da56fb8cc65b72b7cc73110ea21e49ad88ed0c1e0d320c4c18928855bde32386212a2a55e4b1581bb08a55bd68828f3502ea4042b79c041007e0982b78c1cd0b695bbe0b68f40addb00c40a956eb81fe054aa56c6df29595ba637b9384a0e342f483881711ffd09a60da82689e573cac0ba90069e5f402c0ba8f2ea5f33c9c801817521ad3cc6798900d02ea44027acd2f902d605a47ac55539e0a432c80081751e493c16aa9904102da3c12b73c1bb04c15b9683990cb02e24002779cf7d1f3e05d477956e382da3c0ab70c1d92d795b7e2e2866eadbb111c21756dba2e205ac81355d7846a0d6a2fac5f52bae0d7283fd18102ce41fab6ccd471a62170469e56d78b9a3502b6ac4090c4d5b4e0bf8160aaff18acabf479f8f3e2242b68c61508155b3e1ce912cad9b193c33756cb8bc65b2637785b49eaf3d5c86a816920914aae9558068ad8f16f40d285928b1b0f942c656c580aa0f3401a56c3841a07aab60c5bf1a89226644c88b4ad7f199c14953f38c42188c9f941e78b8a34b20d1c66103ce068caca85b4a5634ac49b384c2ad7b1b6c32585c50b424fbc38256bb8b3257840e156b9844a0b3c0ec831104e24b1440955878d32561ab5bd37f11561614122866ead6b16f433756b3ab6a0c12b58c6310d7e161223bc4772bf6142223bc4770a0d5abe05996ad8c8e104ab53c2d727b9114e22c8452ad431d143a6828cad3f1734b4ed4e52bf14bb60ec92ed2cb155ae326862b2bf21734ab5461983b21864b4bc5c127415a5632d822b056a18ec149830b04c5550646f860b2a8112262938147263e1d5430586090d1e1222b48c44728315a363a2824311595a26921824329495a1636185cd2cad14ae238852aa9df191cabc94ef04cd5666acc866eacf31734b37489b8c5616fc44d9658acdf595cb36d4d32bf159a61b382210546490c9da87f58fea23aab33d4110481598631686c10db257e42e688f511e623c49bf889509ee161438282eb0e895976ab4874d119159662df93a0ab230b341b09590acaf0c7c36f8704acab04a4b37533382664cca2f7c6c50bdd000e0248002a7831ce49e0478f8d661e3a914c72d245150ee316943aaaa318b4aa854e9843253a2b28c1ff2ca157de09696c6800b0134002554b8256552a9fcc6a927f14bd636892f4a46b1cc491a55858dca561207dc6d901f5135e29484d6abeb57dcafa52378a5248daa9cc1232a7154b61fd952caac31ba4ab0468d8c0e1a32a04c6d1281120ae293882a8ffb193c3fe563d859e5642aaec65d2ab958663269306a93304aca4c4e3580a238d2afec12b2ca957be0948104aa8b07ecaa2555b83fe556aaf6c52111594f7e36d93de832b15d40ca5521842a5482a85c2152a15159e09e8566aa3b0854a8e55df841e5afaa47c6f5291d44b6315912cabbb185cb1e553b87f654eaa7bc0c529ed09661088258a9b7032ca6d54d981ae5362a10c6c5284152463169490a7a31b449e848d18dc22342463c6e1118d09fe105827ea5af1cc496b55a181b25972ac5c2092b1554be379952ea57f065c95f52a980824aa2ac2d5a10519557637995e2a45315c491492fcaaa705a40b58f4ea87750ec983517985b645e2aa8d411260d142e0a1850aaa8349b41a241c18da6070445995df046208b4ace8034aa7b17fc30294f2a67f085c99f55318422070aa94c2190bf9549e3688596aa430fd4b6147c78cce030200ac6f70b71000e00a800500061f1c08a5485838652140e255198cce10b2a85c58f038d541e079812d020953ee06e93e8a9eb188421854e98d0220f42fe549985e2042a95ad2b503095106a0085f29007200c3ea5275843249d29a5c09d0c4d4be6825816d1e0d4a5604880baa2f30b6401a5177a6a6058289fc6591db318e43134e35826a4d2a4e1c739138521be9ee929510cb05340a484d4853301fca9442918532188414847c38c9e09d238fc63d2bf91b3e95986cf0c364942387c8f9263d169e1c0943e89af) (ReplayFast.packedGroup 6 0x246e16795f911e249041a682230c224b9491c891b0d121af42818ad70a465f74584491b859e57e44789241069a088c91c8933044e08a4307834701c21b7c479935f123e2254398935b08ce119448d8785063e595c3f6970d062217640ee491b9266246a48fc04b00920c5a48dc9372945246642683bc91871b44243848307664ba2190c015031e246ca2186b90642498c36895f911e2490447986df059e1cc41a6860f26b61174a0343218c5a57e447884f72ad25ffc35c88f326be23d49bf86df059e1cc448c86d52fba230c581815b123e248c3f881432bf223c492088f3112a1b7c167873101c20d343078229044e4d6c22e8c43098a118c23087070e061e1419085c50fda077248ccacf120a246248dc0152d22063c91c92632bf223c492082cf069a088c9388b1692331ae4a1d95f911e6225447a937f0dbe55acb4f9563225a56ac06b83230642590c43f8510894757e4479889511ea4dfc36f82cf0e6215bc35d956b2d3e558c89695ab26b6035c191832107be117c95d4015a9525ffc00a84a3163e514c0598b9d122f5f1c0af44a3ad2252a400a818f2fb20d8cbff86b90dbe0b3c3988ad32fba2c140ad814324e2128c58947db87b64da200ad73b295200543bd82cf0dbe1ae427897d906c65ffc3a78731122e246c56686d5028e5d2c96d946511ea23cc478874126fe225492088d30c1e08a4113935b08ba119c2328483090e1dfc262839d076a1f6c3838b1b064206b42c344f9859e1cc4ba980e111ea13e447944a388be148cbcc96f908ef52ac2814015a9525f641b1877b002a11dc5f9973f0daa288c16096f317160384ba781430316061c0af80ab094606ec0da8087261a5fc462144a3870e0c0223bc77b002a0b04b79863b08d611dc32d822b2772099c05587370f1a48b40a584d488ef52a4bec836308d61ae43a786df06820ddc23b86d52ade121c262839d07e65fbc12088f511e64dfc44a87070e060c642de8301071651cc0d281bb0316061c9a386310b0d11de5a581bf844a5f5a00ad4a92fb20d8cbff86b90dbe1bec586891d12322b3423586d52ade121c26283f32ff623d4479937f112a1c0c38385bd06320c0418281a505b211dcc02818b030e5424043848b094606fc10480150b822c6ac02c46b0daa121c1ce8919123a056cafd9797075a18142c38b1aaff70904bf7c60b2fad52a691c82cf295234749388cff031e5d3c5dc97fb11e24904bf7945316755d3e93180e0a95348e43bd94a9300e5d3cc0254a9a4721decc0282cf1646088ca54574f828e0382a54d4a909e21d3cba792daaff316f4be644f9a6b613e4bfc5805a47260143bd8ce90dbe2c8c2359801300f514c5d05805844648e436f877b2fae33a2285c6210a160382c01c3e709a560061129796afff0d94bec48c3912a230abfec2cf0446234abfdc52725b55fe63988655044a184a461c56f0d76230cbf957f78a424b6abfac6bd2cad4fde39882230c5e184a1c8d5f911ea4dfc47986df059e1cc42b786bb2ad65a7cab1912d26b6035c1918321086a0e449fb57f3a25a56ac1ce84c508fd56ae35d95aaad6f1aecb5b57f187e6121a9a4c2bf26915fbe111926306995fb6aef8294afd72c5cac88bfcafd30b3c1a692d72fcf088c56057e582262c22bf1c39d090d5f8611582628913122443957df8a523312244c8ed11f21222beec46909ba310abedc8ed11f220a443b845f0a461d443048502af3323b447c882508be148cbcc935aafb31b7c35c97baaa37064ca8d81b0afaf11acbcb57d5abf24b6c28c8b12afa74c9c38357d1879e130abddc2cf2a7a1d14bdd97bcaf9f08ac14a57cd8dee19842da57cb80fa01ec19f57c984aa096c31357c78286038632a80e0a84b14bca1257298e0619b42629728af8b02b420842978c4a0a5abe1c7f3049d5f0627b976eae130544b8457bf8b8a231aa5fc31f297d5ef6a9e9666af77237c305926d05195ee62e281d90ff95ede11082a3049d5bc637b96f0af230b3c1a6575f8dee5d7aabac0f902391806bc886010c0e55d43a157038b9a5c0aaa8c64d2aa111e608e931308f15ade2e696b6af6b08b4a8557b390120bd2bd8caf124862f623abc6650ead5ebe3168742af5b49a419881c4af5701ec16357a985821e42a27c56f289e50dabd3c3c907355e96021803f0825532ea6588e48033213400c577faefe57e2bcbc2cf0a0e48b428a81432f2e1d52bd1c2232b095e860ec882526be0c42a41c8e511be4d6c9919482a6af4b5c9ab93a0af3f0d9cb33543b8c9a50eabcec4710a6656bc90f579ba4fe0a4abccc6070ea1567e2e6959f22595e5e92a834cab5f1bdc1e795af2c9a130abcac60b06995e4e0ec9710a4e71844306927311a55e4639588c126b623c447294e0af1f0b3c0a396f8af1b17142cf578b8db222c2bc4c64d115d5e1e1518e40a9e7195411294f2af0b0a8cab542e78b0a0b9c3825783a4da2242bc0c1470e62527cb7c88252dfe140abbfc8f124825642bbecb2506ce302abbdc62104cd5de632a80faaeef18dc93354e1a9c21d0a5c0c52917015dd632885a2a73f0d941118635273d4b0e96182409a131734684577382b6058404a8152aee3082c163576fa9221d0abb6c0df27d15dae37a86b4aed3088cb50576782a2487abb2c04106115d8e29b943eab731bd4adc5761879e1bdc32f95e2aebf))))) (q (q (q (ReplayFast.packedGroup 6 0x1d44656447fafd23254287942711ca225446f93232b1a4884473937f0a365fac64f847f194e18e43b68cad294a19642248b750576498a23fd7e9192a143ca1388e5112a237c991958d2442239c9bf873b0a3613c433497d7195a14ec3be94a508d213843638b75188611fca298bdd24962bd2bebd7e9192a1dac29c8ca918fa5f5cae057ebafd23254287942711d2223428d863f076a102c2198553098a1202ac6d7e9192a143c28d86030c5a18c427d8ca7193e1174344868f2b1a183c6545427a86e327c98c83b5284e1d0ca40862d15ea329c059867d0819509e35c942719515fa64f589e70a7a1dd43b787790ef632ac6568ca9194e18b432686d90d725fa4bc588f511e622ac44a97d70cda1c0c382866f07c6080c09980d725555fa63b78cad0a4e5fa2925c39d076a492c64f56a387f25a8abf4d27119115f5e2de85cd2fad5f8628e97d98dc622c2bebd319193d5ece47388e526fe2254bd957d58da2164abe8c637076a5d32be6c50f286d5f1e0d082e0af675fcc3078c9eaf4311a427084bcaf331a243a157978416067413d81e8af2b046c08b86f12aad5dd61f98043009e037499f574f835644c2ba6c44908155d2e36a8308ae6351ac1b381ab2f662392a3ac14328e95be636a92588f1b08d43c656edad624ddca1b565781e21e72ac1c5bd2fe90ad611582b52b05546e0fa951aac871ce4ba652818e6e4a021d5c63f07553b6639b8ed8ab931464ae456078dc25dd2a57c633295d573635f95cca7d71aec9f552318d4248c238dc1fb0e3552ae19894aaaba30accbf0480b8c6652bc0d5880aab67191439955a782521e72a70c5c11a65537e16797a1173953560f981dca96b1bccb9854ab842a0c02a54c14302ad528e3b19066a8cb0d845a154138a6e141a9efc16529a94ee62e285c1181d22f697288bc8c7b18f458e53958bc21652996c64b0cd94c9e86f81691ec14ba6a1b95b32d2d45de1b996a883cb079413c4b9d859e4e4a499c18f096314bc99644a38ade537cad544778dee5f4222ac3e725750e469bb8742844f0734be641bfa4824b9423b4015a472005429e8227037e128c16788f124820e4411181bf08aa089c00a853d24721b7c46988f124821bec39897eb126618cc2584b118cb210b2258c6bb096124cebf586d319e10e464789241037e11541139239162e0e440a397e8872311541139239037e2c5c47988950dbe0b3c3988391165a15bc35d935b08ba117c584893306320c7c56b86d506020c1495482d9038a0854be68b350b824c9c38149338d7622549af86df27be0c443828b35039a5fe21c8c455044e48e400a88f3112a14f437d93190da616f4bfa8ad6837f1b7c0df82232fad06fe113923908aa0e4436f81bf15810e4600a97f70e620b3c4798b110ade1b7c35d935b08ba4d7c48f87370722196c15d922d2f2e5d040a7814b043e581c76c439188ba1154113801524721b7cbcb822312660e4459d4b118e6e115411392390dbe1becbeb821f04462cb42bb863f107a4f4498c8627042a0fec32d86610bf5241e326866c8c03107431344a3a7664b6a22ad73b002a14f491c874f0df61df2016c02d2dd9089e11380150946502435c97ff08aa1b7c167873108d655bc92692cf0daa5e5c24384c5029e052c28a860500864b6c47984b1112a249438392312969115639b97d906c65ffc35c86df059e240c4838acf0c6211541908ad308d64934bcb814f0296087c11284d51db2196c55744a3844e005429e86fb09461804369c6d3076a4bd42438481027e1acc1824601afb20d8cbff86b90dbe2b2c28c850f2b8a2e7422e860e8947089cbff84a30c0a17fc318926b028e2c3a251c6df002a1ae4bff97d906c6089c8bb8601059e1cc42518b0f09624b6c97e85150a3a2c44ae88afe89631b542b788f511e64dfc44a935b08ba310c24384c5073a12c28bbcacf22ee2b2a300d7ff0d721b7cbea949111e2128c27b8b0f16260c843a144558c021174a4487430a2a237c286922124da1152931c685081616f4ad351778c62128a5cec8cf119a13dc91094e0922f496c2774911912a183e3689319076a16f4a09847e844f119411344558482050cbca4227844e1b7c00a86b9122218c4251860f08a912c62c38707034a4e5222ac0b302c2057c0bf818b030e050c07084552ade4b3ca0c84c50a2a10cc25892da88ab02cca29894b1722253c16088c52a6e06ec22a80869223089c35c80150dbe2e7436a86df122e11acab78487098a010c1f99797043e182c112824111e622544884917a8a602cc48b8b8c844f183cbec83630d72005436f82270c62128c8bb80e102864934b9d8bf8a2ef514c5a88b49058211ac0bc821f2f2d128e28c850f2911089e5ce82272f8e128a5cec14729d524de0a1891b8166057a488c70706320c040dd9453016605e44ab91768c1f005437d874f247214f4334877c894749345fa4465876a5aba190d5f911e62254ab1854b2b55089ea298b4c802b1bec3a79239002a19a43be8321028e5a4416780152bf223c4920834d0446183c302832109ee23cc36f873112361ae4ab4935b08be089c48097dd1221089e39882cf2bf223cc30786df26b6117c23284670446089c114860526be247c251878110ce24dc2de9319159e5f745814937abf223cc44a88f51156193436f866d0e065a741f1832309a5) (ReplayFast.packedGroup 6 0xd7466596b30c4208ec29481130bc2346c31782a3117619c43378275039a07540e783e50b7a177405c85b7079621ec1db8035093a03bc23087848bc30c2416b835d0476188430d8a4b149e1b54aa693350bc2164c933958b270a16dc3538397020200d2bafc309266a2e7c32a939d11e213dc0da8b212ebe1dcc9218d20aebf0c2462b82cb266a2e7c32a939d11e64d7c47a88ab258a15fc2cd86e5036a2c84110954d149a292468d862f054622ec13a81cf016e197cbaf8ccb02260c4c18e86710b1a19baa08d54d06b20d6c35086a905be186c310823b2d76578c1cb8034a5870c2462b86e5266a2e7c32a81b5164208840e692c2a73b0c2462b92770a52149c665921f19cd0c26184815119cd4d2612390168d9f3d4c867816920890eae68a81f127390c261848d230ece34841b88a4f149605240a69447006a511c5278a4b261a0ea424386d50da26072184c5270d9e06d45908d210c6a292c5278149029a135439c83ab06a60d449a48c070daa0dbc62b8b9f0dca08843aa88f50fe65be41bc830902c20694050824f054644fc68d5349836a2c84690863506ce1b04a08889e875706d43678d21029a05245278a4b288e00d49a486a105ae0eacc0e5349949e292c0a4814d288e00d49a4930d0da2607e1d68486a6931b3c9a48d20b03b3434a2381b51642301c0e483670356449a9a4d3d5173e511c0da8b212d1253b460346cf8e3e34340a4814d0d9e5d3c60386c3113e23cc0da8b210c6615bc397836f18ae2e7c37282cb24564d6c27a9348ae9f0decb7c46cf8e9e13c4c0e8891149e292ca238035036a2c8438f86cf1a1a301c31981ab0d865d3c2c3853b073a4efcbd3581da442227aba7c2e3036a2c8468681c92e9d4d2644f88f125ca050c3ca88b3a472348244fc8ad18ad06d60da84651a190e9e332889e836b191c0da822f1166069460386c30e725ea4a298c571a362e7c44d92931a2906d63238a4f14965a9c0a6814905ae1b5411796f9061206d40dd8035261a121c62183a7027e4d24043581b812a00d2b96c1cd2e5a1ff2aa0c6950d12182c2ff8821068954f6a9e97bd2a821d12bd6c6d500820c1a619c6d52f5a55ca2dac5bb186616d2c0cc74d2725517e327862d0e86239c96282a31176517c965581786e25aa23efc1fd055a20043ef879b001606b2c0ac147292a1a5427e5813a6fe5ac2c08c45f028e140ac05d80b0a05603e1b288bf301b1d349cd580b90f21f3c0be580991be4e6a96ec6dd25b9601e329859eab7b1b6cade58058c72102ab36c6d92cd9599e1b29666afff323c00a8c4eacdb59b4ad557fb8cb210a2129c253019e0932bfcc1ff2d6131b6636801519615fa65c3942517655eee1e48428af6704bc0c2933906515d0e36c978b29a656aab9cd4b308fd5b4e29092db294a2d9ab21c521294956ee121931ea9cb0d94bdd52278442489a348d31f0eaa182c348544582a214329f3d453160d4ea6326931ea65b0884969c2a30f8532b611183652d4132ae39882cf02261baca224ca982261f22653c5bf2659327e37297ba992b14dc2864c89a64649b491a4c7d8cb63b620c4c647031130ce1f782150bf92f7632f95ba83130624b9c4b758c72590a57ac6db0c5a17149f349ed824a594a4f5c6d929ca5e2a4f4c18f0715279e2e285bf1a69235eb0785de8a6b193496944a58de21ca223fc47f19125fa464a89eb13ce129435b86d10daa1b1c3668c9f17ba32a46558631259e145429a8cad0db2496c63e84c711ae5abc57a81ab24860d9cb4488e711ca03ec9bf87f3112a182c32694af04a61c1c12685d3019e0c9cbfc48d7afd2325425286c7195211fc644925b18fa131c29a8cad0db249343688c9f0d6e1a7439b89e913da0e741d492152b3e57ec653913f2e8a112432c82332e8514d623f8c89094a4b3c28a86cd19565fa464a86c719521b545ee86b70a6a31f426386dd16ea233c46b84f7111a490c57a9419016610ccb69855896eb1c1c18f8c32894b11fc644846b13d227b42528af516ea08b491695fb24970ea4b574b75894a2bd423f8c890e6e27a44f692cf249a5064323814b029e135430044a588fe3224235873713d227b4926814f029613545ba8ca70c5e48e465597e924961ad436b92cf27522f74ab784a5090e487418283af066613ba9d4c47f19124b3c28a846b0d82490c46f97b3244232a445897faa49711fc644924d029e052c23589e913da48c45ee86c12486239c9bf924b090d2dd623f8c890e6e27a44f6924d0296053c26a8b75227d486e160817896eb11fc644924d13d227b45ba96af045a0ea4afd4b7588fe32243b98cab275232b490d924d029e4b3c28a8b7515ea08f4b44819903420c245ee53a988fe32249d4921b88fe32244f489ed0cb611ac926814b029e135476c8233243657eabfdc76b19595fe69eb8203040a1c12b75d34b2dd55fdea648064a7f74c543ca94eb263e21dc34385ff27f55fbe35c86d9284f18b4a44447fafd2325491c8cab0a1e146c23f9427070247caa13c4f12fd2325428d92391956143c23f9101284e3ddc0b28169212e41acbf5c0f72ee5509ebf48c950a3648e4655847f0a1e509c46f932302b6050c3ca84fd195a117c63e81610dea50ccb1757d781ee563604c815288ff5fa464a851b0a1e509c46f9323244211fc34486870d7213ec65486090ed6)) (q (ReplayFast.packedGroup 6 0x5214a3186f52a59292e13a850f1a92292448cd315028612da477cd4703822ce413a850f11dd090e6a48a490486292a0e0c1c102865a9c0a38cae838307046a3468f8cc61e4a0e0ccad04ea143c5478a8b0166070469786bf123213f4347845f29d6335c6a486f50a72169c0b0491984ea143c964427584ea31aa304c363091112deb7c946706f2056a13ac0b904ea335c0c780b90963137425842a1825e4da213ac0b924e233f413a8bb70542050c0a39335195d0a8608980b924e233f422f907b0a4e0a840be980b0f9e182425b42a1817249c467e845f20f6149c05a82a10a0621dc47b8a48854309d45db8667022602e49388cfd08be41ec37285270c1249dc479844710be4de213ac113017249c467e845f20f61b942938a8d151219543aa88f311e223dc42f92e50f9a4d9424e83d9243207640e7827509ae140c0be80c702620ff448c806884eb02e49388cfd20f6149c372845f02261d54479885f093a0edc90c81d91a76197c0e685bb0d52073c9b283d911ee1f3447a92c50caa2a345448143028e32bc9ee8b390442495c05a817b04ea04c41509368a4af02e491ec4470859486683d86e5017249c467e85270eaa23cc9af88f5258a1954136811309162a345449449062e32bc16482cb183e1b5490c9475043e08e413c92672d66063c0b28ffca433044c37285270eaa23cc9af831705a60b4422f885f062a486424e936507b223dc3e688f125ca195426b850302fa031c30883fd07fe319c3bf82030f1141ee05c876f1a91348e98990549a43557c2d14cad951e2a2c3188cac8613194c1844d1b86ca088c32a87529a2b1b8cbed4d0d842e0b1a673c6352f3d32b60e08d2e94971d245258746993303049f4946098af335c0898ff7028e32bc91e94671672307c822926506ce351a603c1651ec92e7e089826d044a0b3c18b880f26be490447988d32da633f41208d489643198c2184a4b8d82307c35f8d2f0c6a494c59c4a49915a31aa305c52308be5f6c0df834d11e2182c3a846d3828619943b2851502a233f428784fd08be5aa466b450ba5fa4b5446844f9a4aa22fa1d3c68b0e8909062359412817302e469082410da6339c525941281731b4c67380b9180e53e41d38b208173292405c8c992b2223b447c850b0da613e46734a4b8da611ac67348b38c6a32b2369c6d31165227e41294948da71b4c5258c0728a6227c5cf46d3817232640a380b91932315c1678b210c6a0d94111834b11da23ac05c8c992ad24e6c60386d31a192086410834a9997237c3a14a4faade54240b04a4b8166191c5278a4b082610440b083af0896061c15f96e7010d30ce2bc85770bf1227e05c8c9906c61b0462b965d0c5a346c44f876d1a45227e05c8c9f19311a3699c8184874f0e9c47688f909f2142e3b38d2289f3227c294925b19950e9e62b80b91932088c167834d02864932120c2410c6a2c843188d0d0c52495a120c0b9193209041b18365180e2c849c28d2320f6346c1208c570dca02e464c8365164234342b786bf2e7e0e9c5cf84f919cd0e9e31d80b91932293c525973f2436142c5cf42b5a6fe52ba120d07b1a36348c05c8c990482182c32895411a2a315c16786e5051a1a3447686bf11d623e468692492eae0e9a120d07b1a36348c05c8c990ea60ad446f92211866090215ac0b91932088c5908225173e55a415a47538ea64b0c34594f0a58709043438752a0f7348c62b864d0172326439882cf0dca090447988f1248213dc0e98c0728ae2c849618ce7270a34342b786bf26b61174c00907aa70b293c52581c0a58702e464c864d0dca0904478924128ae2c8405c8c990c9a1b9412088f109ee074c603862d149e292c0e08d0d0ade1afc27c907ba8a62e7a619c6e518ad2926ad98b20875718b43a242b5980e0ad49cd8d0c874f14a46654309973a07649c58270836b08ac1d340b9949e292c0da8b2106124cd4aa68b9f18ae02e469183710ece0d6469082d7303a301ca088367075502e60da8b2106124cd45cf822118ae195405c8d1503b2292416b835d0c424e7447a92c506ae09e445d9607016a346c1db878694930c2462b8c0705964cd45cf80b91a2a0764aa681f10dca19540da8b21044230cc9af8317273a23d49628279117605bc68d8a4920f530ce1849335173e1954479939c94931dcc1b38d208bc3086c19f40b98612315c3729335173e1954aa68a4f149602e49ce88f511e64dfc9af85e1180e1b5416b93c106ba332c3108a4924ce578c2db86a71865499e36a958b03d208341814c338612315c08982d706ba08ec36a81b516423434319954d149e292c2de8a4d06060c64189868b0b060e741cd8c330069293610a81c494930c2462b85e1180e0b5c5258a4f0daa4f0466581130a524cd45cf8655273a23cc42f935f0dca0edc24e869506260c6492c45e186124cd45cf8655273a23d49bf88f3036a2c8405c8d0d0ade315c372872d149e292c16586c3295e4d6c2de85e12cea1bdc665845f2422339a2f0c0b91a1a1b0c0da8b210c660c2499a8b9f0caa4e7447a937f0356161ca5783e118ae0b2c479935f258a166c372954d149a29240e681e9258622ec18b831103e602dc2ef81252c1d02e62bf859b0612315c3729335173e19540da8b21044255345278a4b149a29249ce88f511e64b14455885f2ebe301c36a82d72782) (q (ReplayFast.packedGroup 6 0x15dca1881e70ee64b7c70e8e23040e0dfc1c08e1b1bce3884069812f1502172c5518d37154e35342e192e68b9717042e58a6d14e24b9c69c4a8183ce15dc2bc8a81150a34b46a18d450ba64b9e1b292e6a5bf315c2bb857903b234b46a286312cba4ac692b8c1c98af15dc2bc93f106f651d472b8e2325620cf4199960518ae36941798e10a5630dec72b946128ce07642bc861d070a188c9f8837b05261ac4923947928ea4b7ca188d3f0ee20cd4958836324694b7e1bd85790c3a0e1431193f105261ac4923946128ce0764a3c93dd2782185c34287731a8a0d941b18b37183a4b7c2269324a8cf51d42bb857918ca31a42e085bf18e61ddc6375461a8ea18741c2862327e20dec14985770af2519c5da8bad0eee1704a30547988fe07645be547586f64f0473f546ba562352aa33c5770af22ed45dd85bf175951866a18c7303b22efaa22ce011b5e35b4a9c8dcaa82350446fa543183ce15dc2bc824329c234faa08cde70b3a38129f8c5790afa57aa9eec9d7150e07644b652b18aee15e495852c38c461ac496153c998ea2f4c1b18c3aa7831c8c2bc821b0aee17e49c7808307f60cfc3579462a73b52bcbc195909a5f15dc2be8d2ea4cf4dbc9338c28a6df4e749b752df8c46185c96f539d86ce0d945f2538f8aee15e410d938e90df1874358861717ca26844378ad8a71f0fd42fc486592d225b4432538ba71e24ea9c2cd591bd2091c6f2537984ce07129a0c8e524854ce630b862304c6390434e86b10606394c70c8e6d05d6091456c53298406034c15853258082188c30b82670376039404352fd9d06153c74052d58af215ec25583d0a5930d9c9c452c390ca0d72958d6c11a714a1e35897ad0c4615dc30b857d0d3a0c0cab98a4d09aa02ac13352679a7206ac5a15265aa920ca291ac5770af248d292bc6b10d3a0c1269dc57d0af634ea91acc150b7e30721c8c3910b05489e06997b2a4330364043507b859a0d8c17a4d49841e4bc26a3c5770af201fc03e85f683cf15e40f34d3babf61fea0f3c1e70b9a16fc6a141e78aee15e40f38d369a5f08440e24d239c0a58ec6f44cfd801e57ba66bc2672ae602ac26a4caf81ee59022d0c6db0d7617049f885a0995b58747164ca985960c42635c3f91865315e6138c150b82307260fc3f726812ede30a842e973f117ca18488b973e2bbc92d8aed0a52222a5cfc52711171dbc57e45538aa627844458055009e2bd6223842a91271ae457a45538aa648e44fc45538aa6277444592ce910f01540278b208aa7222c02a804f0aa6146459089fe8aa7143c4458055009e131421584330862154c331865f110e2edc4ff488b898a15744f08b9f13f2224c44589dc9673130423f488b8a1e145402a804f0f0e27c43168c1f085a10cc2a9888b111222ac97284f70e861a24a608b38983f143c28a86150cc6197c20e89ff08fe130447884f7286e4c944f24893973e27e428a85330a6e27644ff86e30f0e27c431688b10c9a23d447888ab1672185432f841d081611fc1da89e50b7e224a59cc78713e20154029804f085a10cc33685bd263216dc59c89e4976f568c23f4b9f973e1574038806d0ee213ba5cfc77313e21c7c4f28515098a14e44ff974309c227d23c3c65900aa013c3c348938c621afc44993c90b052ce62df847e951f19743799714951b197c2164a4f8c6a489a525c0412d1509e652797671496293c13c8a8d0a5214846644a8dae12293a13cc515153a2a6c13c4a8b8d524ac2544c4470819293e5258cb324b614a463f4a4b94961dbc64b851f24b631fa525c37114961454a1f86a72889292e52596a918fd292e28f8a498ede325a13ec27d11c523be3aa92552531063602a818c8f93186cbd246d381b65f2c1c545f587525e9a121c243195e070467e8a8f1516503213cc1510be909d610196148487070467e925b04ea351c12188f12482070467e846b0e6619149168b390286088c1a682cf18d509d60e08cfd08d609d429e824311e213dc13c836306ca307c59c86d52ade121c1f980b3149d09e60e08cfd27365024697424384f2352413a8cd70a3a090a13cc279028629222d1c5370a1109e60e08cfd0a6e09e2238c2cf195109e652488ef176e198c3698c6b038233f411292d7104e4b141ab84711a7651fc13c447188e256ba13cc65303b209e42d180b52eb51b4e66b8a4904ea1f243698c6a8f9309d466b851f11de2edc524822506fe31ac98982cf28f2044c5cf87c904de40da524ca49149523be0e08cfd11de14dc525c1c10a1233f2524c1c10a6e33f2477c665038233f413a853718d60dccadc8cd70da7147c0898d228d1f04dca624243a5b631aa0e0c1c10d9a50d40e0c2750a36351c0e08c1f04862ce43478d4904ea143c52488f109ee50dc2328d2e8d1f1b4c1b1868e8da71b4c347ccaf045e0dc492386b10d1d1b4e13a850f059a051c73d42438382307c6a382750a1e0d9c12182750a1e51ac46f926d26460d9c3698caf04466052369c8ef176e0dcc13a850f28d6237c991933526521d6c36948ef84ea143ca3588df24da4c8c1b38243149648d4657837111dd292e93693232d520dc491a8cae91df335c22f84fd028631aca288c56838309d46a3853d151e2a2c0e088ef195e292c16b837106b205240a69447006a4acc311861b0daa5be4a76942b24d20cc41d689c3250e) (ReplayFast.packedGroup 6 0x9bc3408cad03d608341048e531c3252646d84681880a0edc35785790afa1a741ed82050f2e1a0405d812b0906057c6a18db52d8636e26a1c61d2ce210c2340c5790afa07c46cd409f880a011c6b783db0712357c0648205013e1a043d9c13526d51a062028d551aa602ee0909656813f0fc420280431aae027c0b78d54813f355c048820501920f6c0748047016a014471a8135013e03bc6a9879d0256358494682131aba356c1378193017655143f687b280030edc1fa8001018a03243d78405106a357a000c57707ea0edc35786230c2e15f434e86810f4e1ec4b4387af080a20d46af8d430176120c1338d651502293470580011ab5350e136826f1a9235723d7c0b51b451a063dc8577076e02d435786230c2e15f434e8d430d02003c0458da3080a120c6a98267150204245268e0a8d0302d41db868101761ebc9aa80a51b46101433e87b90aee0fd42bc85f727c208546b08d5b2932354a6d1c61d0859350e1fa861d106a10b2340c26d1a921a04713826f1c760df473848358aee15e441a46818d0209b46a487b91c460de470e8d9b2932495cb098e068d031ee41378d430d0238dc6d183791c5d368e3dc85770c4615f46ce9499243629347044d438aee0fd42bc85f727c24dec10a8e2f1c1252646ce43c18aee15e46fb83f1080a356401b808b018a02943d387a30f5a02ec13683c11a92379c1378de9106b1a049bd43c18f7220d40238e0507b6365c0328db3078237ac09582070f350f069f88e0507b60edca0883c1091656d269fc3b7016a1874a46474b86ca1d2a1c8c6bf0c620e4266bc05101ee335a69dc7210be534b6357869d0905207640e80b89a2728ac522850f14fd33ee1fb84ee903b15dc2bc8d128fd70494187899b065a1fac40e4cd78afa15ec01f981a98df082c14092f098d7023406780a298d31f443d2949898af0814b414aa785064fa2551c6af0d3a121a540c21b0e4e31aa538c04b03f61e5a536c6b10d3a0c14b14410381e2040a4cfc2190cfe17da4cdc1f9061e076a437c5c10b7e090a421c04f00a60a6a181c66f25360eaa0f3c57903ce31a44ea89d70aee31944218c7510de1de43bb8c5b18de16fc1818a6d034a5bb42878d3b18a10c0e0f3886f0eee1de462d884318ea27544eb87212bfe0c0c1bf838924ea39d46f8486f8aee079c4218c750af231cc43796330607266c2bb8c6518ae188c35886170d3a0c0a4cdc9d718ae4a1cb09486f8af2079c63486db0aee31942e0884318ea1afc4ea89d718ae39fc729837f070229b47368e411c0a069410180d32d625bb49bf88d50e064b0c2a68c3b06c65eca421cc5710850c0e131830315d64b245e948658af215f410581ec8fff042c02683db2839170e31686311a65168604687fe86bb051c28d850f1cf5079e0f38c570b420d7472b85c31087495c54045c398ae391443785c310864e5c961484398ae495c722886f133a4b0a2e1cc570d621a741828a71108636f45f2837f1c66170c0698def026a533c08b80f71bae487c43245c398ae391453888431b7a0dfc7198203185215dc60a86310d7e2f942e188012ed20ab22e1cc571c8a0dfc71982031b4604ac4cf899b0aee206c3dc85c30f360cbc73683d30df630cc083808101de045a2e1c99b182a170c3cd484394e2315c72286b10aee15e42be869d00920c3c0928e2103da07c4145884324fe07cc1078d811c660c0c73680c91336305491a85c327ad29c662b857914e2388493f8e0a94e3315c722831f05c615dc2be830f1b7a29c408b8081038e383a538c2e318ae391435285770af215f42bd869d01ee383c6eb9613038e39b4042859d1cba0f4496a921f0e5234140a38cb690df01440298a7086bb21bc0f38a8106ba02ccaee4865828e2ffa1aec6230d622a14a0d886506b92a169b78cb928ca30a2536cc5714d92a0662b85770af215f4b1c877303921dc42f9943114db39fc1bf933890df315c92b45cb85660a522d0c5790b4235140f38bb518ae1ac434e85cb10de0c142bc8b370aee34b42be81c927123072437c57918ae3914358941b08fe2a0c543861d0c4615dc30b857d0af61a74159826304ce49fc7108295061e024c6de803501ee0c146eb81c7028e020467d921f0235172e2bc86b1283611fc5418a8718ae188c30b869d06ca0d8c59b8c1d0566335a2d0c1e70af22ed462b86b10d3a58e4a0d87730ee211fca1883051501079e0f385790afa09b40f885770b962a1432981d91c460dfc1c08de710de329465c8a6d0d7e069444d8cb30eee1dec65b8c9d25d215342d0486f9c3621bc7108c571c3a1ac42bb857d0d3a589c18281c915b20914703486f8c46315c70e8617047e58acb138c570d3a49644374a8583ce15e45438a83258611fa538cdbd061e38822e5c5790afa09b40f885772c721dcc3b894310be638b473f81d906fe2cdcbc38d3e83cf315c35885770af21a740f385cb14e258e43b98771166e2a0469f85f306060a8c6978e408b970d042bc857d04da07c40ec85ca94e30b3c2bc85771a5a3514538980d27252a062bb85791a5a2cdc9ce8c1c94e3315c2bc8363256129b67038c570c461ac42bb86170d3a3884131830324cd079e1368c570d6215dc2bc869d03ce1dc43bb946b14da076469686312cba0c1460e4a6d868215e42be81f10b970ddc71141e78af215f413681f118ae)))) (q (q (ReplayFast.packedGroup 6 0x10c43dc92d500ca372a13fc259154634b41f98617014e104441a80eb0002010cb06967104fe35446c88d871ae60f6ca9c820703f635f4b498d7884ff096400080c7025200e45518d2d07e6185c0538411106a15e42be81691aaa177c6e78dc12d0e09fc9aa8a711b69096630b8d2d014e10440008dad0a8636bc20f8d7102d20594083cd932ce23652053c0e31546101469683f3008618740539775269e4cfa080cb3100c9029e00082a1025234b42be857704b2029c705810b0f7632b408081070a9e152470b8e4f1d2a07fcb068e83009a1a061eb933a820f000415081290afa15dc12c8aa31a5a382c0858cad02021eec053840507e63a2c7258e150a8607fc746960d0d0221940838e811d22348e1ed933a8203038c55184050202000267ec283018132b6551800101c61014656810181aa040404980c1050639c2656c2a1000204a42be857704b2382c60bc10b16631e94b4742a1954634b42be857704b2029c071840507e600040218dad1b52153c06a8b3100a204e496a933f010e369c6cf81f3009a0f5c1504b3180022a8c2028da901aa36b42a7857d0aee09646cc8d931662382c6cf886503fe366c5fbc30f2f652cc60008aa31a5a5dd4553c1691ae129de2bb857d2c4209649c34a618c4615dc30b857d26f238224cfc0dd154d235e67e80a48ff703bc08c47ad81e61e723d1c0f3262d116e22d8d468d5f086c71f42ad830a200c15646a581a603346af4107809a012c712410181aa58fa053c03900763662000caa3014e041c00081011a5915ee101954a8203013c021861d0c4615dc2be83f30ad20e241c3838124ae05e40e48e0b020232bc96a815f299e10143d64101809e010c08484d5027a036c1f9808703e61a9435786b10c2e04040aa84110836107c261961709de1bec2bd8e7f07b639ba2efcdcf07b6370a2bdcdc11ace369405d812100ca033c3de85a51c5d0426049809902bd027e2bc96250f4621bc2e68c168003041c0538001154604242b58563013e2bd2084cd910212362c6b886230aee185c2be869d07120e1c92b8d8124a235ec0bc8d7d03920bb46bb824515ae2b2c2878acc8213010c30b85790afa15ec34e87fb2bf605446c0925100a601546bc8d870b3a0e1c92b937314fd041e00080a7020e0e046c1410795460fd434080a70c3a188c30b804f01b60424696813d082238fc049820f020e0302084c5770d5e15e434e867d021217ca083c3810525029e0008aa30d5e1a746ba80a707ea1a043d781070bbe120a3d7c723271d1a062bb8579133d041e55180011aea029c1fa86af0d3a041c61981098e42120a083cdeb1bd2080c6fb80d71b2e04ac01c857b07ea013c02186170afa083c10a8de71bca580402581091bf61044049803501de041c3dd87bd2676594494e830f25aa36ca084c4c51a59029e3d78de50212029c6378de7032615e420d94111c0a37d41ed80df080a1abc358869d09061594bba9601060e107c6018e010a0e05645fb80990a2e1c6a053c4050f5e3794357869d270a029c24141099c0a37dc1f28d9702123564068868111ae04ac0968deb2eea37ea46bc7af1bca31bc6f3804b1c0a080401d87970f4a235ca898dd091af03745538df08d0337dc0848d5901a2365c70283e50f5e3794100804f0086187431186171a461a149c282651256056465780bb1b6504266cb8df7009e010c30e86170afa15ec06c8093006a03bc340811f025604840968deb1b6637ec1f997750e4a37f46f48d230d0a042429e854109de129c70046819bee1a0406b8de92c5e0a0c6f846819c0a1ebc6f282011bee0f94340804f0af615f40218093006a03bc3ce8d968d031abc34e804d009237d46d983e90d011ebe702804f008618742bb86170af215f42bd87af1bee0f945988deb040e365c5368039025637a469186850822035c06c8093006a03bc6938dfb11ae1bec3ce8a7710de298246bc3f31bee37a406b8d231c0a0f940218579195a13842769215010e37d4104804d2822235a693cdeb1c0a1a9434e84c50e021ca4656c61d0c2e348c3428242966338143d785770afa084ca0c81c48f5f013c02186af07e2037c3d782132c0a021c09f8c428f5f10146ac87af047e34bc6f482491bdd1ebe6f58207083637d41ed804d080a35646cb8a6d025637a40678f96814f365c6ac80430f5e1eec3d487e10152029c06780111bd2556cbba8dea8f5f365c02780651b6632bc0ac45df880a0fc441a85df1ab237a40678a811b2e37ac09580a90f4e1ee408582e32c2658022efc5770afa08fc5269384821337dc70283e50aee15e406b82050886214c3dc884702120414032811f025636cc0438deb25aa083410994111bca349c2ef81ab28322cc23d6c4a708511e8e2bc961b2c490f06327862b2e0507ae078830f2a95000655186af0d3a00040f58df507d20f0420b8e0102ea36cc340d2d509050f0605a809e83d72a8c0f58405078235a4b4387a70f72369c73783791c92397409582ed02150f062bc9215082e111c22486a50d5e185c34e9251090613842d3877c83d702d430e842d013f1874357869d085e58342414001954634fc1e08001013e0edc3d7409f813e5a1c3d387b903d61a041c08e371b4a391c53694991c211a061c183791c6d07ae04f96870f461eb4a7b826d0f4e1ee49aa80c5006e011c05a85790afa) (q (ReplayFast.packedGroup 6 0x1f443e980a71abe315c6b4425980022a8c0048405001e1a9412c42a184fe00245518d2d0af20a8213fc00115460024202800f0d4a018c09482af04fe110cb4744598cfa34ea221c001001e1a9403181290f4a029c0858d6105c60bc4b098d5a84ff00045518009080a003c3528063025209fa157c001154634b40048405001e1a940318129150209fe6b7968f014f4d543d288d6813f07cc5518d2d07e6080c0fb8e531c3a116c619805309da38fa004c00f0c2e10440ac809f0012029c7488e41055e080c72940a78012003c0538443040e081471740a787ca0f6c13f8e810fa60154053444382b2018cb2a80008013185c04f81590822116426a8009055f110c02683d7055d135600785790afa07cc0f69620855f000403181290f5a02ec6f18cd71b9d002622c82af07ae0134696813f0c2e003c04f815915461044000806302520fcc02180b1251a29dc3d680bb0012374c66b8db6855f11641578d2d027e187430b800f013e1a140ac8aa308220004031812907e6010c2bc844301624a3440e961f0012137490a8e3888872a8c69683f300023a1cb0692d51661002601c83e50cd6110c42987b9001111661578d2d027e187430b800f013e1a14551841107e6010c2bc8e3b1d220814058928d1c4e012c22c83db1d02485426e881c88b300040ac86170822018c09487ad0176376c66b8dc4855f1c94696409f9a5a2a8c04f8727271d027e0ac8aa31a5a0fcc2bb8579013e17cc2fb84e103e6085490a84590002018c09481852caa1f441eb87a5055d11660318e4b1c2a31a413f409f954634b41f985770af219a439085f900de027a157c0631c265264724427f82b2000412cc063025206120acc00f000203540698e3a813f00040318129001e027c3e98853087238ec083c0d30309027e30b8aa3082200040318129008618743dc80a7013e10b2053c7b90c2e2a8c69684110002018c09480430c3a5834217809f81264db426a4063954634b41f9800100c6583496a8daf02d6364a031c001001e36740698da7013e36a41eb8dad0a9e029c22188590fae215c4028617082206140318123055e364c1368cd71b2a0594b178d70814f003c6968d9d0aee15e4334866b1a7636c204fc001001e2a8c6968d9d01a615dc2be84051aa6027c6d88a811b3e04bc05381850fa24d54054823f048e29346cc40a7954634b400084051aa62a046cf812f014e35c46d68543083e36ba053c001001e34b46ce80d31b5a5a1c9aa87d1030a150c0b48165020e36ba04fcaa3080a354c01b8001009a003c6ce80d30c3a188c2bc820507b6029c6cf93f1013e366c06f84590b3a0a546b8968704de1e9c5cd81810f35029e1ed800f1546367410284051aa600dc000804d01a636b4097968326d21e9c2a196871b5e107c6b8409f87b6003c5518d2d1b3a08142028d5300020134069817f008604fc04f8d71009e307c1098d99048e3e5c0ac8123195e364a04fcaa31a5a0fcc09f8043251a366c2ce8d53001e367430e86230af202d4b43826f052a1e9c4ac87e9010e551410981931b31003e5518d2d07e6010c30b80a7082203ac41a800f1b6209646d3809f040e07ec6cf96931b350966053800f0c2e1044000841b154e1e8a04fc001001e2a8c696809f1b3e04bc0538d53019a00dc1f98617082220d46d88259009a1f6a04fc001014e2a8c696800f1aa6033401b83f30c2e104441a8db101d6010cbba933f1ae2014402280552d0e364c6d387a7024653fa007c259154634b41f98617014e104441a80010d6215e434e800f019a031c6b78d51083631bcbba8d691aba29b41838d610b3a356c1788c0308ae139c04f400f801e09fc00047a384b22a8c69683f30c2e029c20888350af2485496a8449088e138440e8dce801f096430b8aa31a5a029c2088579195a1e8c0078d6905434854224844709c22072007ccad0f460a840008129154634b41f98617014e104441a80431a4e5a1c0528089000e003c3ce8d2f02d634fc02892d509aa03dc6ec4d3f8bbe106c6b94d2f9a5a34bc6c3960d1b1934be20d841f1d0932b65518d2d07e6185c0538411106a00040218d6f1a4e5a1c6f18d91009e107c6578b319d3605ac6e747a3809a000409480390c2e2a8c69680a7082203ac1f9804307b60a8405d87970f3a1e94007810b014a0b8c6aa962900a2356c99f94991ac10a8630b8aa31a5a029c20880eb07e6010c103820103f60a846b096931ab90a865518d2d07e6185c0538411106a0004b439497047e34bc9c38c6f1aed09fe09492b504b3029c000825904fe35ac06687a31d060a846568ddc8f472a8c69680a70c2e10441f9841b2c1a4b546c58e9502ea3722150c001154634b4053827f1ad603341f98617082220d474c8259025200e41ed82a11b165a1c3d393552d0629c41038e2927e2393a150caa31a5a0fcc30b80a7082220d413f8e991ad609640008043009e31bc6578e292c06372213fcaa31a5a0fcc30b80a7082220d4000817f0086150c13f804f083631bcbba8a6d270e0a8420f8caf1d363a141ed944485432a8c69683f30c2e029c208883504fe31bcbba8a6d270e106c000854304b204a420f8e9b1bbe35b474280cd07b61e8a13fc2a104fe2cc2693c0cd195b59cca6496aa9663029cb9a8000854300042a18259154634b405383f30c3a36346b696870f4e) (ReplayFast.packedGroup 6 0x19bc45a92212732248a4d7c03f0082010c15482ab048a09247658eb31d563b341ea89ab809202ea4d3c1e70c9a0104bd1883d10b125660f383670d82554246bc8d72732188a46bc8d70c46079c02196470d8e25644d389af0dc61474243845d08d626ac32189cf0d7e57124acc0430c46591c4ac89e311e2248a4f1c0430c461b1c24386b308ba079c372856f0e5a190c52886bf11820b2cbb2898092b3079c37286230d8e1cb4290895911e623c442f89e30ee2188c36380432706010c31196471432079c3728043090213149b249e38ade010c35f94370a1e121c22e86b308d62304bb282cb12f5256602186232c8e248a495c9ef1526516c921898a91af188c9cc88d70c46010cb2388df2442248e0f389230a5214845024917922e281428c8a00924722b40f349178a3a148c51048d78c461b1c021964711be48840f3803f134e235cb2289c091af193445785e9135521664c1945b13c5215e01f80410086447c772824722dd214e4c185cd131520d653485cd152517a602185e884cb099449046238fb6188a40ec31f05960bd2402c36509111f2628c978a8c47079c3a7803f00861f24b22877c8b3b0d9c07d41e78c4616740f387c90fd31df43edc03f00862a223ecc075008601e43ed47c980ea00fc02180790d9a1204243840d08d2159427744159f9a0bcc8d441e78c46196c3f486d50d9a267455587d903ce1f2420a8a3b0a1e295a3f4c59d00ea010c03c8481090e1054abd47db890255ec24347d98c46167455287d714de1aec9c589d505960c7cb9847d78082010c36886370b311f263e48ed88f5f01d40218079122e1202321c03f0086190c20947a38ade4d722ced3990b391b2e22f87d924c11676311859d0ee22aac31180432c8e287452b851f003a01d408c8a3b0a76143cae989d48d4b092488b463d80ea010c03c86990c7919f631687488c7b1a9c37a84ef0909188e021848100ea01e43b5876f22ee13ba308c8710c22605230ec17302de403a30bcf3302e23bfa2efd09b05e643022d7c6b3090d16b602185a98d321a9c243459d80861b1c2f44579a0ee533480244d58d8a4ffa22dc24b120511664f1825b13ed110e4db825b139d0fbe35c95c0855f273c4cb831f153d09fe0c7816084cb0accb79425d8c5a4bfa12dc6cb0c79095616683632f7906b6025804720be409478a825504b6097475e827f0c7218fc9548265203641bc1509037048e24ac49181ad0b02418c201905885430374bb8427f8c8e0952132c20f07de16b42fb425d808e3c54b17825b809640940238f150516415212ac0471e2a095405e80471e2a095406f906301b23af406e903700fa012c812905f03d207bcac5819d0b5e16b480d826520de1a1412381ad125509560238f1520be37346e58255084a238a0d6c1ad0cd640da12ac0471e2a012c812905f1b9a372c143965a835b19a40238f150096409482f8dcd1b9603741058281058e06b4b2d92a3009640940238f1501ba0a046e58dcd20be06b42d788e2835b19a40259025008e3c54140820b01ba0b1c0d68385208106b612e8ebd008e3c5411f800700ae016ca8b905f001637346e5823f04b6596c12a81ac84b708fc12d81ada096406c17581ac84b3556c0acd5052bf9029e31a9666813f080c913406385e23f5a02fc5cd0c9a18c436c88b111ea03ec4f5937f2b51003e0c9806100be1fb43f1887b03be592418f85dc80131b94167860a80032a8c000800f00121a942028158801300245518d2d0002018c12c8d6b1a4e3774021809f1b920144b388caf1d2a05b46c5409f8012029c74c809f04b235ac03180012a7205ac1ed827e814f34b412c8617055e104204fcd2d001e002471e861704b21044221809f15023a62004c0011a5a096430b84110012018c094800f0aee15f42a1827f014e07cc22182a10f4e1ee408582e3038e0abc9c393f12c15110e0f982050402298213fc25900c634b4000827f1a4e35b4b068d6884ff000412c8617082234bc0b48aa31a5a0fcc13f8e8525aa372a13fd60d1b8659c46ec40a7800200242a18d2d04b2029c30b841100c604a401c804d076e1e5c1ed827f1a4e0a843d387b900ca0abc6f18e9b2ce2177a150c0011a5a185c208800904fe150cb4382a1055f15dc2bc84588543364420f8e9a84ff15dc2bc84591add0966004853d0002018c094800f154634b41f9840504b204e496a8cd725fa09fc02680a72ce620643dd84430a9e150c71d8e8d094e0abc2778e4b0df6080c150832e88872a8c69680630002101412c8cd704fe59cc3dd800907e64b5497e804d02720144094803900863a2c1eb81652676362c0f9921884b32a8c20280090002018c0948039001e34b412c87bb08863a2c71e8dc90a92012474a960d25fa0f5c99d820504063a643d78e4e88872a8c20282590f7a207c3dd80090002018c094800f1a5a153c2a18e3b1b8a3a34024960d25fa0abc725820305420ca40b48163061e3624738827f1c4e03642d442af8002018c094803915461ebc74884d51a450a861768e6084b30024031800104b2153c0328dc484b3018c0328dc8814f2a8c03180010f4a59cc00480a700ca0964202827f19ae37142a78dc884ff00240008ddb0a9e377212cc0091a5a00046b58d571aaa150cb388d6c8013000403181290072003c5518009080a1a9413f82a104b2))) (q (ReplayFast.packedGroup 6 0x1dc03c89870bf617148f844158eee00fc02088c50c86008403a801d003e01dc20a8991125e2a7c1b381e9067e271c3eb8a650356045c8834415817610543b6899c882b1db401f8041118a02ec49d864301762aac1b3802112d201d4039801f008201dc03c81e913aa0cfc18f911b228e06ac0ec9343115e2a0a184c22506110996361949284b70084112822311fd018e031841481770994ad982650176110c311974104b6099405d82a30ee2090a22cc98b0546240a12dc2650b2a02ec12d87711321096e05d826504b6110e3b8892e84b75d0413280bb04b601cc0108077058e01040d5895484b7096c3b88a6481771654132825b2e82188c010807500e600fc02080770df6110c19f80bb058e116452f892113060a8c18f916d221a092c76b4459ae82188c35d845908b60a8cb3c890288b701dc03a86fb067e00fc020898b125206ac18f911b04923b2222cc0732e82008403b82c70c464c24479889500ea1bec19f86d92ad6262c494831f0fb502ee22180150b2a099405d86452de658ac14e822f0fd255ac22c444384ca16442218645134d110e3ec826500ee5d0403c825b0df617f436c85950c46195405d802100e60b1c4958443007e010435d862b0b9a4464acc8ee323060bac22d47d9ae82270414e96f30c460a8c484459180ee5d0403c826504b61bec2fe86d90b2a188c05d80410fd21f6414e82a32de6164448689030d76173442b969d05d60bb47d847e98db20994ba0862313de262c42b83612b6624a23ecc2650b2a56cc05d87d92ad616423ecc26504b602ecab584592efe260a2cad7410c46195405d80410fb2216418083190b2a1b643f489c10886242435d862b0b9a0a8cacc47e9ae82188c05d801513de2434bc284588b2b010418088590fb24e343118655007e24bc4e389f3044249ac1c394a884cb02ec02088dd0176265cba0874f0fd201ccba0802100ee1654163883504c9165641a8595008225567d1910f05da44341bd9110906b02ecba08a930c460a74491459581765d045498623004201cc020804300ee20d414e82c7070a0c044cb8265153e1b6435e895514d219042ca962b0b7a08bc4fb885705d65a724aac6bd017659e44e7426581765d0454986230caa00fc021877904ca294453489590c5622d449ac6710866191c207483581765d045498623106a248e1518934906b02ec3118955153e1b6441a8923116920d64db80bb2e822a4c31186550cde26bc41a49b781765d04549862f126b5bcc49a49af8da226ba4aac0bb0ef2255452849af8082010c58e85970c525ad24acc6232442590a4aac0bb2e822a4c3118655007e010cb2386c714325f8447a88ab12aa29a43158671086610324aac0410086549c58e85bd0c520f4248bc6d524d1237636a830124d2273c19a89f7002a2a7a42bc2cd29e51f6e35d804110ae44342c087048fb30104b7983850601188e01080bb2472258a031c2eb00c516b602080432a4d079e01f8041045e55e205dc7db0c4619a439d874f008602ec28a92cf122e591c3be40bb8c4619a43ed873b0e9e26fc021803f081a10cc020883d0fb6188c31687d9090e591c23581e7120e16f405d41e78c4619a445b88b509ee4884bec81e7140a5f3450040bb8086121c23586b30fb61f64b2380730c4619a40108077007e10342098647058e1854020883d0b5a120403a801d11ba255435f85cf0b7e17444d785b3082e106c76891171f5e3ce406780470176046480d495580e619a40108077058e010451f8a2512aa248428782a32229237603986230cd2008403b82c7007e23744ac8a3f144a2554490850f05463b7a4acc623007e010c35f85bf0b0226bc77784170b65237631186690086237435f85bf0b0226bc2d9841712b23f824d7ca43141a5724514495980e6008403b82c7008646343928247270246c4178890291bb188c3268a3f1412289449086e304962372311d7410c462564020898b125220f43238a5f0c6200844ad965d13de269e117962a8c4725644d3803f0082231418086231211269e4ac804113820c04311c3350c452566010804112b25d044ad883d14be1afc9cf885913dd1d4e1b2875292b318d4010892b0dca5d044ad898b0caa1b04bcf492bae822702491d2212ea5235e35c86c1132122be31b804100864e5244bc021003e2844bb08a7490b31b5444b46238daa00fc0208623002a49a448688c513dd188e01f804104862314497460785961e8a2f4d26d24421484348459991ea22ac4834591926a096c49044d58dca53921e8c64d0cdd0996020804309a9079e52f97d91411008646b81e70c8600820f3c041107a26da010c075003a010c311964702321b1c46b81e700e60084020807700f2099450c8a692a4e16442cc85bd0bc62a4c30a861b0c52190493e83d10c9a24d430389f706de0a4c14e866f116a488445785e91469181e32696192f4623d445589af0cdd099646b860704ca010441e46078c461b1c021964711ae079c4ac892b11e2181c96d9399090e11ac48b460783ce269c30386e50086188cb23872d10b2490c16586c111ca4d6c22e937d1245269e98381e690b3188c02188590b2227bca2d898a9257188c021924109ee515c921892b0b2221624acc63500ea007402186232c8e046446b81e70042010403c864d12b2269c1b288592a4e178c2de83d1135e) (q (ReplayFast.packedGroup 6 0x1aecacf47ad8d7a564a3acc6bd29591d5e35d957e8e7f1b64b4e46818db25a7a2c9c3f929d10c8628c95c4856b08ac3ab424f80360fec10c935283a3035434041c189ee490416695690c0a0d12070c6f1296d029e15a88f48007013c02a842b0a2a20443d680030a7610b4a8c86490cb2197c070895d14260d0c3ac88f109ee029c3998a96814f029c9cd93cb14c5029e37180a70e764f2c3f440a78e7e5064ab2892d014e27c2070c04f00aa20443d6842b000614eca8c842d0c9207040e88515098223d49bf824f249a050c0a880e10e6627e2070c73312ca03844e9424f8c5a1b84205839d2ada4f2c926941902a2249405389e483a31eb40e0800300aa013c215853b085a197c3248a0f0dc648e453f924d2832054449380a708fd070602a804f085a197c40886b7038207449288a7e83a31afc9e58a5c83831a1c02a804f085614543d688b111ea22ac3f986b7000614ec21686492a32204420880a1286a50640e08965127218bc11082a3049e19bc0d285bd0b7e164c53541c18d7e493428a814302a24f2c345868712ae23bc4f24003a7960c8402a804f085a197c324881108160e74a8c878724b61eb4215851508d21f642458003038225844ab978b274644b20e0c4690fb201c403785f9294a23d49bf81c114ba44b453d41c1a94a23d4455835726fe11a43ec804f0dc207440e08a6683a318ac2df92e10cde09bc7bc41c1a25a5e4c4dd400380e201bc2fc805500a6013c0288a3112ba0d0c53181c10b82480c7bc920b22d641b4a7183d7019607640e8812500050c8602a804f085a197c408840b073a54643c387ad085614541908a4712a629143ac88f526fe01b4035806f00e211a49e587d9268e44b405c432180aa013c216865f0f0e496c3d688571a261b8423493cb0fb201b4035806f00e2225c2878a31144e0c84519489794d62a5c1908aa090b311a427082f48f5b296c42c925b147a225c28787ac912f4d4432c8a9d0cce25b4027806b00a201bca0c893d058e0a8c7a3903502d246241c090ba90b3013c02a842b0a76215c556941927964934ab2893d14e6050cc0789fe90af013c02a88110e65214e02a80510de2138441ac469097d204630a842c8fd32a5ca1b8a628fb70484aa347d980aa014427086f1097d1f5e098812f0e0d1ebe2a590f68f5b48e45564645888e4f0c21595a12a29190e07b95b127d1109e2138626860f1b54183463d894e39e2311c24918d516b600d92788a03006cb5144598c5618b46314443871a0f541d04415806e03443cc43058e720b5cae542f58d8e120a157c3dd07ca47e212dc62f04420a8c12641e786c2088c16681ab0d8618cc47388e511be4dfc3f9880924da48bc126825320f60bec1a583e1040604ac3d641c78d5a4cc205dc2cb063e099203cc6d52b3901de41488ed10ee23ac28086030e9101d611a829280e709841338199038d010e1bd8b648083006c0289374807f006c36a83052ae61acc918401b80361b5402185af2ec90086c068344803f3cd413790ae803b1b04bd7401b8886105432180bb00362aac54d801d13f6074c05d801b0886105454d802112d2007c49d82a3003a27ec112864315560d8c32788e70fe622ac9da89af14dd007e00f829d2de5007e05d801b003a27ec22184151536190c05d8aab0c5a00844b4864f007e010cab488e7115624d200ec0bb082a006c54d8443003a007c0f3893a803f190c05d8aab0c5a00844b4864f248659a44738a6f115619bc2de85ac803b02ec0108969053a0a8cb79893a8037008400d801d0ed6257a00ec01b08b201e414e82a30ed65bcc497401b88b201e400d829d0c86008412d401b8082110c03c829d004201d400e801b06e25bccb5488ff023225141b3924311ca202422186bd0df6008403a803f00ee0cfc4a082cb063e044c17a82471d71006e22c801b004201cc060804100f20a7415183712de61bec221802100ea007c03b81e9067e242418f82ae8b2b18b4b2e404188b201e414e86430042010412dc92312c5010622c862d08861af403c829d00421654020894306c65a84b79825a808318b414e803f00820a8cb2e82611219165601089412cba268a22cc4150ed6090c3218a930042256c03c844300ea01cc00d801f00ee03040f489c1067e0b2c18f86df055e0dc44f783631192537c4128811112d0abe7a6826f229101e6221841500420abc03c845912b60dc44e089ef27a60d8c4648309104a225c9af81130dd60c4c18f85918ed6090a22cc76b055e18b403c8443004211642c8876f06e225444a0894305960d8c1ae87af1295164631686c12cba193c010801f00ee0dc40f489a3063e1b7cb70959908fe16f4b7e44598042257cb2e837113e501e63b796a900ea01e43b584ef00861202157c64308b21dac15744598c861054549864300ea007422c8539143204643b189cf08b7044c815838520791166321801b004201cc06089630c9e198c03a801d08b20dc44e7811713ee116c53e86f30b4e0decaa9445b8dd25ae222cc76b0eca1dbc31e44438886008449f8643132e02ec4ce841500ea007400f807706fe0dc41bd96f303d225bc08b897508b24d349de4443817626743b789810c86265c3b588d7132210544c5862d00ea01e4b54897909de131c22186f32ec625ecae085bd0b5a214a221c0bb133a1dac4c884151316) (ReplayFast.packedGroup 6 0xa4a4afc17f0aa9249637283108e7b03cc0788ff68a073fe40b48f20892f30ec1658be4806700cc5818a6d161e26bc58d852f14dd00ce5368b0f14c22bcc4928143092e2cbc371852308be1d5447988f126be4b94281860d0e7a2b3cb7c803306321a2ca5e8ae28e7b257c5968497165e1cb4360935b05962b8a27dc6030d121cf427d492594da2c3c4928a6f83c629845798ae3092e2cbc1b78abb0caa149c93b88f310be29bc4d78b1b088e0e042b64a6f935e2c6c26284dd12522c0a4afc9af0eea2c6a492c9af163614bc24b8b2f14c22bcc0f1836f157619545718a6d161e149c93b88f310be4d7c37289af163624945818113125213144af8acf05961de4189831f165526be4d78b0f14db11ac530934515e5297e11c94ec935f29845798a5f092e2cbc4fb88f109ee146457186e524722cb4a758143096e2b3c360976f282e26bc3bb8b2a94d31b041b18c9e94c3125c5978a6d163629a45948a5711e623c442f84f715c600545958a6f165a074c56786c7066a487418086a905b2293439484c509c22c0c4948a61161d29be24b8b2f15c600543b88b2a94d3125c597877714d129b624b8b2f0ef229a6595801515c5295e29093a894a3449c8d082f11f9d293e290814727f5078e5278497165e2b8c49281e3161e25d4579801514c22caa0f1ca51092e2cbc57186e5124a295c287851916561ddc59494910c9a22c40f188f1028613dcbb786c1159e0cd401f80ad02bd294624b8b2f15c61b94396892516361de43bd8b2b1652005435c8af312ea2c3c5288b030a46117cbec803311e623c456788950eb24b9418f87070c1a140c262814306b20d6c11d878e94cb0b640e24a61892e2cbc492924d259e050c0a7851524660d8c5678335007d295e5718497165e297c28c86e50d720c8491f8795028626be24b8b2f002a2bcc99a8abb14ae4c220d7c19303ea06bca828064892f125c3b78b1a892f1d9c3b6876b165a2cac35c8a6115e626bcbb788df264649b424b83730ec62aec571945d25ae2c3c0a18508892f29943b68767165a1dac59586b9135e5dbc472889510be2ca426392dd112616f459394b50de60edc24b9763161d26be3b38b2d0a1e26bca098b0e94c32984ab28b0e94cb5aa45814a6186e21d9c596876b16561ae43b68a5f2ede239446f88e910be4c8c446851b2d522c0c22f86dd098e4f1a52fc50f149f48e45964987859e51240a38986935f143c2358b0e930f06fc40741b384064da2070c14708e100ce16b94ed2e9606ccaa681432df224944c3873900662cac070833916062b8c37193a5165a53ac58d83bb09ce05fc24081610b730ebc4d7403385ae53b4ba592a92a9a050c01993a5165900ce36c85272df20c6401994eb16361d54bee88f3112a293c3828707165216f426285c50902547c59383af25a216e252bc6b911e6225436c845d14ae2b3c621942f2df1295e22f8b030d2a23c427b88f3112a4d7c36c86b914ae143c28c976f28ee050c99a8ae315760c7cbfa85bd062207340ec96e9164d295e22f8b0314a32c6c499c4dd1265293e49289870e7208e489f4a43840a4aea4afc95f188528fe0e692fa8b3f16fca57448d8dba4bac44a94a10b3e12343814a3b879610b2021c0432df128d635d8883112a161438281a506320c1a514c31f0dbe1c1a513cfb307023e42512c3df07412886359921c943b2b2c1b28bd694330b343d14a11802a311a506d7f109052826b7c837b2565281627084dd0171280618382d903d127fe10881c30396066431f842683830d8c0e049fb8a4e13f24fbc51913aa1d5498f8877298527ce10397f893df00e409480d30f11278e108830693ab146447b87550a3223dc9d489d50dca10f24eac7770ee6146447b94c713c6275463849e38a3223dca6388e90a1e278a1a3c695068d278e3aa931f115a1a1c2ff874318e1275628c88f71159273e0999652938f1a9c62149c3847200d24e0c2a32d9926fe4df90ef0a9643b24dfc54d0aa247f24c8c62f132126de01d803d132f18c44cb49af8162021a4d1c529022650544d149a7859651b24d1c52924ed267601d803d0d86161a4cbc6bf0b0d264601b803b2f6d262e176954a8037006c60f498780364b0a0c6c01b0319062600d81889187006c461498380365cda4c0c01b2d89114e00d845292f7006c71a4979803645e24bac01b281925be00d95fa92db006c93a4969803655c24b1c01b2855257e00d94288bdf006c2f7495d80364efa4adc01b2461256600d93ba857f006c15f495780364d4a4aac01b26791e3e00d878e92a3006c908494b80364c324a2c01b2519250e00d9288806b006c01a40878036021a3d6d7f50f5a23324a0c7352ed524fe2b786c30596230249ed5bb075524ee00d83f725b11b4e06e86d2926b18ccb5b41d1809a07423f5c1f90fd524be3958a4e8c171b8c305492b8d662a2a46bc6bf11ad22be31288ae8f1b1ce43c6474b8c6a1d2a494c52524c11a0635d8680924f03ccb1a492381ba33f2150c2810541248623997a68beb11cc2fa490d8a6e2c820dac37303690ad61b982b492131b544e141ad809206b2481c63924c523fe36a95cc91bb1b549f5471b87b61c6a46bc72b289d23263979482834708cc0d148af8c364fca44bc6bd2cdd215e32592ec8c331ba430c48118daa5aca405c6f717b91fa6361880a8fb3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7140a98267259e087c28a84c38ab22224920834c8113057c36a92a70d66121c1d482d90d521ab44b78329007e198c20c841d0112130c53a91a71dce41041248b64903f1b5495386b3090e10140af881f148216fc522481fa54e1acc3568329084210747a691ad02ea40f240cc5a518851ef6094810b256e041a2b5c56b0f7a16946a447bd9a2619ac0038fc90a7a0b8c86393c50f5115ae2b583168f5304a460b45a58d664a9a1b6c3e113550ca616d86d5090e0004201934b12b50c5e95386b31aad001e68982e3040a0ca4095810b0f7a207c19785c50b9a1bec4188d2f254e1acc35485ab062e19ac14e86d50cd2310c2438819000e030c06482ab06da355c202820926320ea4201967514ba25a4019436d85c60db46a182090b4a0c3c1c091568b4b0e04827436d82b64344796836d27d21cec6a940079a260c5c19492a70d661b5424382e3040a04ac08587bd103e0cbc2eb87bb0f521e9401c866b0b4a4cec538804d000e26ec6ab84051a86082475a901d0492028a4ddd2a71376350c104902293773544876481985c60814697812b060219ac14e818f2fba056c4f48565262640242d2830f019242ac796828b2b150ca6689866b062e4a9c35986d5090e357c6ac8d5d1a2619ac10292a70d660c5c36a84871abe35640b08d430412356c09282e3144e0ca440c935502c20e0410492a70d524c64b3a8d61007e26f42df89ba9ac302240528eb09abf4a9c35986d5090e056c0af840507023f626aec0c9019e3a740278099007d289e1878a269ab70e047c24d5982aa10147ce48158942046218bc12f01a605fc689820505c60c5c2d2881502b5169608589ab0f7a175c2d248158cd64a9c359817f1aae05fc0b0809502d23be4027803e862f05fc0ad92a70d660b242d5812f01a605fc689820505c6050c6ad8039021634bc3dd87bd0f4a207c3e8832f030a1b7c2eb8a71267601340238d59062e20543e6817d0a86354482e4d5ba54e1acc0bf8d130cd6356c6ab8f869ab74a9c35985ab1ab1355e36a8161080a121a689cd1305c64a9c2d586b31aae43347e680d30252042c3d287d1030a3564821816b02d247047a8841f236e153c8df4d57a54e344c6ab8d5b024a080c35986d505c605842438d51080a357401c8d2f00ca0c3c3dd90af22c207448b24d5d9f423f947f5854f04063edc7d0830f244d356e689815b1a26058417182031a26356c095810b0f7600e495386b30daa310c2438d512c9a404483081d1080a41926a8c0551aa1356e95386b30b563e2c6acd3671885355e68992a70d520c0402992bf24fe16cc6a8c1611aa2056a6aac4b50239354e1c583730ef9354635986d5012a121c1cb89789a27344c104c0530316061c953830124fe1aa435992bf041216cc043818d07d2518a6a4c5691885344e6898381235d344e689829d1a1a0b8c6a48d2f061e0e048ae4d4987023f7a6a1c1351a7716ac08b4d2f82564992689c1870b56045c1c0905694fb3e844d590108f8318e4ba641159a5e04543e085491b5504566978d13022a29f41bd8e7c94fb14f42a385491d121c9469f8a7c822b34bc08a8e510a92393208ac1151a761f066978e8f0a9e3a5a08acd2f0252344c39a87390916350c74785511d2612ac6e680f11cd258d43da87c102d2045473e8d8f061e0ddc1458e2a9a8f058c6f04d438a8e152474484ab14fb05ac6e34a7794fa29da697cd2f1c0637e42a08dfe9a7f0fb4255813909dd34ee39b873514c134be1c08d2f1cfa150473b4d2f870239ca693c61f085d346e39a87370a75344e30f84289a1b3434689820503ee4532689cd0d227a07ec8b94d0d83f2081c101914499fb0bb4179911c8887543c2214cd7840e5c8a432c0c7019a035410592c12f2e4ae44328f5f1b0a4a847534cbb850232be10581e8995b45c48da866b2381268e37189a298df131c4944c6b85be24aa634c6f7097d315e18f81d9124930ce1918313024e1c1a60fc5cd2739300e793907502de400a5eecff720ee05a478f45798af205940b18f088c3b185c30e816302ce3c5230bcbdd0c3a185a5eecf191fde05d483c4b9b824604847c94b65afee028a598c12b0f392cbe1d48034965b031c7aa43a781c634321a2c365044618d41d3834496571714ade4009828e0022280c13b01d21402358c45f0a4a13f22bbc22b0aee190431341c78d62071a3a9c2230ea5079e473937f03ce52ba594c6351a352c9e11183652b092c86a3893088037013c00d425784ae2c760cc81c2963700a40604b0faaae570a581c49301e257da580d58b041e2802579c6612d9518760b2861c95c70204bd5479f8ade0b3439886e70f3e167a54dc02b15352b3e0cf81ec95031d3c5538a8095770b341678bd2955747ac897858123bd2a065408b0c954f2a9c28c851d15fd2a9e58c851716152a4e1668a9286130a8c18444db87c6136a552c0dd010d2a8e3b5853a94eb298453a8ccf0a4a33aa54fc1a1047a2a6e01482e095270b2c6174a8b876e502a544c053041e021a0cdc19b03912a0e11197909503148c5804a7d94fa146428e8be694fb2fcc2918be894ef302c5ff851717e129d62938cba8d4b3bac352824504963b82352c6a51da11a36103812f0d1a0cba537c07f010a0b1a536c6f12f41091e1238ee894c3148428f851b198d210e30d8615108526beaf481cb056e) (ReplayFast.packedGroup 6 0x48480044c3acfa054a254c3dd07410e0e2ec85d10b9234a217ec04f154908260fc90a4838b064c4cd413b8af22f72003c1c5000e310c05986b319ae0582003c1c5037612a4a398001000e131417e843307ee08240bf8187031e062c2c5818d0036021cb3e80530166514c0af8143070605e43c8813b043e1884a7a8553254e16dc28a82c90986021c9a389b312a6215c522438387065be4953830102a61ab4be4841d259d0bf60e28209071254da104d443038906ee0dd83310601071617e820903890ca651389ec841304240278387007d071617e84a9000e19a43ff815f13d234bc0e28c4312d216920e2cd2f031e1b541719319274a04ec95385ab04120c0435686b305b2343424381c5075201bc4b783290cc6106420e877d12561bec53a8fc3065e45c2697c3831ab235424f4c2fd0ffe0e244f48c430d66335e1c392a693d3057cb2689e90316063c0c386d5070e5be495385ab0d662834043967d0006054c3b5844f2a1127a6254800705c607cc1988d2f1ab634fc6ad8cd71e863d2c4f48f029ab703140688f429a7f3bd466bc037008e5a1c3d387b91a7e3dfc7df8fc51f72049466b4d598422085c1804d3f80ca042c09590269a5f3ab47508ee31db63adc06589e88fff0bf43ff84a9070e354217ec2fd02c12e6e5cd80cd01aa3b6a5cdcebf01a242da33ac6751e46031475f43298d660ca2526ca4d173603440658e9e97373b0c0628f2c949b033406a80c71d5113ce279851085fb0bf43ffc06f0ffe34ba17ec2fd02c127a61f289aa922f40240ba90f6914f05a40b58f488b7304bc0918f808ad7013c06c808685fb12a436a8d5106660bf402780d91ab6021c98c94ed141a00bc235962f28b65dca17ec5b905fa12a40ad80951aa2245c2548d51066a16e400382e306f60e142b58d3f0e6a355c4f48d57114e29347918fff216e42fc0238b9b01e210d43ce928f03f6356485249e993d202e26abd4db29b23d0a4f4cd570bb2175c4f487a913563ffa6abd0bf0f523f12684c5c51a1134fe3348c17866a4e943be4a4d982e3d0c2a78f46922f0ccc19a815b1a7e5314b3884691aae10aa453cfc11f7e153c7c942fd8952056c6a885b9000e0b8c29e97dd09ca13a4a62891705fa293404380c301c603641bd89e90f52229a6adc04f0ffd245e2dc974b0d66245c03c855d0a0e5dca6a8c301254e0b6498c81c48b73310c35985b91a5f0cc495345b9895216e2691cf231ffe05d485e4c1782d240aa4f4cf9313d23bd233ac0cd018e3a822dccc430d6612040b086750b7229360138a21a63253b233acc430d660ccc95344a98cd212a433a80b302c2288439383fb09da51ec18082150bee062c54489430cbe553a510ca21188519d625486d5066a487418086b305b2121c2c78a4c8ce70fec27745ff8cea17fc33944af8c5a1ae460b8674895312a433484ae860718b435c8302982f4a6c3a244af8daa4a9c18086b3095d24e6316862f127126fe9cd86bf29b926ee187965281db02f40764819861e4a2a257d51d090d0cbe0959549065d08de11b8626800f001c25784a98cd212a2349c0c91e5912a6391881907f61a4c09f883d095211a427785652795206662184810d665474ba547ff85b61acc056895a8d1f17ec5478086895f001c33492a706021acc254c6d51886121c390951c88db01541f48086800f34bc0ad8007103211b4254866b0d1d12a61bd90e488db1b54000846d000e1c9409f881905c6034c4dd866b040a348c4df87ff182e12a44d583d309de05ac6a882fd06f6478473984af23d13546ba58079122e3544bb9853323fd12a60008dc720b635441f684ef095252da6acc6d5000204fc02981971296283417f84ef0dee49fa4dfc37b1fb126ee003881905c626ec4df837b0f7a153c8fa4c178a7a1ef24dfc37b23d526ee003837b1fbd11b623681608d1f0dec86e446d82b60254621846d08de305c4dd866b188611a440c80070d1e547c240967705c60dec6af8fd9137e43743ffc039040a034c09487fe937f26fc8fd49bb9032356462184692a3e1204b3b800705c61a3c4dd837b1ab647c42a8854d2415357e1bd8fd90f7a402487692af21e603c46aec4930f6d356e1bd87bd1fbd305e0298c169ab3034c06b90f89a93011c7864d438192033c74f4d2f870e001a691d3e5000d344e0b6816920dd305e4bc8035032e5d2a5b2c16d02d23e22538c3350ef9297677b89e982d23e124ddd29121fe43c41ec8a7c903f05a482b4819800e0a7440c881f02be25a498c813b87ee03a409d83350662159cb40967d010e496c0a98027122e1e440e24969903e057c074813b2ade310c24086b308de0fc4ba59319042659f40438027038a1e440a9481f8daa02241fb8405263202cc24386b32e9653b410980270b612066003816101ca0c5c1fb813f1aae1acc98c80b32e9653b41098027010d15ae18b813f07ee1594392957b1aad0c5e0b08089880a1202003c3171a2619ac0038089070246aa18bcd130cd6001c0448fc90072081417190c7278a04a408587bb062e46cc6a892a6862f01346914089862e15ac40c931902fe001c68986d5254e1ab435486b30702350c10484872cea10140af8fc7011203240678ea3009e108419440898daa4a9c3598487080a057c0a1840305b20b2418085ab098a19acb7c829d103e022403780230aa6)) (q (ReplayFast.packedGroup 6 0x16e41b645a7aa5e1994bcd458b8c8e10420ccc1990391068e31586bb2aee56aa031c1a3070e018c0d1856987025aa2261c6d1303e00d2257d6810985018e3b58062874b199414a40e1a21e45b41788fba80c7177c0d1813d0ad20a64a84940307e602142b385fd0b1613141c483810482198c05a8767000e16bc2d481090b4e030428a93d525ea359c20581cb0526073407080630749038631480bf0b9e172436f84af15ae2ff45f18bef04460382257c5cf0d721c0c46a88cf06ae13dcb8884af07560d9456845c9978e2f445e283ef1791018e2e48063226517262bc866b22ea0d8c1b385c915f117f60d185fd01b60424a2980c08bfb1dac2efc663034615a4a84856707da10b22e7c6692772173460645c98af217141b1847e8b8f2cfc1b18af88b2700d44a5839a8b171c8433941a3834659340ad43a58b160e947e882f12251162e1d282ed05d63eb22c0c5490a9e476a2bcc9e72dae34aa2a9c553054600cc2e68ad48aa72d342e68b52895f11fc5ed972b17a910de36083aa874b44847e482f323450d3e1fd933686530d3c1944383809a35221b6c5531efa04947ca427b9a2609ec7bd435583e607bc686434f81a62e6a194cb9b01ae033c76142af9ef605ac78b427da3ee09ee0b590568347068c0b04257a32e05ac81841a38346162c3b7876b000e14e40f1c13f09de0716042833e8347162c3af875b0ec61dbc3b3834f0ed61cd4262800702b616bc000838b01c616040418081023e138c0d1841f084658bc13e826d05664f5414082412b1a16ec4ff93cb01de4a7c0f18437038a224c7ec86930f4a1f440c28aab0ec107167d58355038a0f5c15741e3a1d60ca20d1c581023e0204041858b0ec61d6c1a7815b0ebe1dbc3b580b30716038c00085af0e6a001c33482c727aa068c20b92a1048209ec12b97731aa216ec7d5883d0b2603bc0f18a5d0d261eec1d2836d070612bc99d436d903e0db2257c5cf0bae171c69443a5818e060c2e4836d9e2e3db43ed8f6a83c7177c7cc85792a8e436a0d1c5af0cd20e2c07182c727aa0a743b380071ace0a6caf4883d0bfa0e940d18669000e57a441e85fd1f56359c39a8d5728024ab452e86930f4a1f440c281e306da153c91289ec86db2a940ff82072275078e34987a50f761a7421a836d1556078c34780bf18262f6c2eb8365095d1a76513854f12d11a3e17982f12341068e6b681a310c90e962d793d5000e57a42ef8669107a17f4875899b1f56359c39a8d5728024ab405f868f074a34fc2ec90cc874b1e5c4958a7d10723e6c2e683a48d1f43740658f288b03162c3b1815b07160d3c2d780010ede1dac39a80070ffe1a3c02784232c5e256413682b327aa0a041e983fb09be500c120958d06aa4c644ff80ef1f560ca42dc8437038a3f64349879d0f760e0c89b90651be646da0e2c5b90b020e0c69786930f6a1ee43f295430a9e45ac552906d038a44ea2c0c79d26d2153c7ed443781aa224c0c185c91792018c89b43299f564c641aa80070bbe356c34e8581086e354c4d58328886f356c21b469da1da3e7487387db201110de2c0843717d2044c5e4468f8ed61dbc2c5876307161a3c05986690d391a3e334876b0ede162c3b187ff0716038c1a785af0ebe1d9c9ea82b7031a1a3c6b394b50536355e0f6802f08de504cbb949ed903e3dc24b4c797135625a2449d1ab209e0c3c8ab47619892318c62e8c610a1e224a34ec5391aad162e1a785a90b160deca1f458b869e16a42c5943e8b5f1a842d7458b869e056c2d49433012a1cd43b0837108de121c34e89ed254202cc967823d8b1608f24f6c6690ede1d9c3b5837f13da548a48bc9171e5911be237846b2ee51ffe1fb87fe9acf186c2054d5b8cd217cc69f83832199355e5378ae309dd354e8628f9507ba26aa349c0650d2535460248d50928305b477e419f833e00d223dc0d507ca4da201ec03d01aa359a1aac0491aa50d3e05980ad00021cd41a7875f2daa11f423d875b0d6a06841aa823d000e102439a86b51282356a596c0d31aad2a7e06a8b2c8ebb18b42e689be869f1014059847d08f6001c1a7875d2a5e485454f4d6d81aa031c0c185c91ee12a7e058965e8ebb000439a87610eba0dc41b996d5153e1ad21a7c0010e6a0d3a4a0c0fd02b50d561aa815a869f2504b5487612daa0d3c1b98a9e915315f46ab45df8bbe22a26b5cff102ce40da6b4c16302d642425eed04102ce3fca156c0d305591a4e5ee810a8b7304a42dc457d81ae1a4a0cdc19b039215f435a4d6787ba4da21b6d019226e0db489a4d65a16219ac8664d6184060cbe176832e95372a6c0a94d5f872e55626adc7350d6a5d24be386269aa7013402590209aa3012c0238f00840334fc866820121352a968918201237d160621990eb20222a942c04d3f83fe081c851499b8092266a41fc0530416021a2c0cffb1ffa401c0c98581036220fc1d24bdd97ba404c179903a8bbf177c17682f1213934be6978fcd04023e92697c1ff040e3ec2454c8a91f2a0bac7c74cd7a08605a47a84bdd85da0bc480a4aa59ff640041759002944f00e499d89ab008e3c4a4f6cd532c5d27a6840816f2055266e0238efe92d3011c787492b8072588a347c3fb0e421a3c3be47ffad5213ba2e4cd0901711696015858b805e054a2bcd007218a42a4078830f03f2552a2a9c12b0252) (q (ReplayFast.packedGroup 6 0xea401a82392ab2597a1a6c50914e908ce0ad82330daa112a119d4430cf6050c1a6819d0466369c53b8a81059a088c1a588ed11d61b349218d248d9b490c9b14233869a510c0a1844b0d8e08ca156c203055919ee9678005800a2aac4a8853a800b0014366844a823f1aec2e6864d2f1627ac47a83191156563c1c540a78b9a029a002c53b0a1a25d408f834d28864c4cab7819d23ae435482491c91eae04c41bb841f0846267c1458d5723a6473c8bf9151030a0f8c24981f7000a1f5226dc86909b5047e08f8d3e8c031ae4b4645e58cf60e2a21cc4030c01047e08f81608467067405c8d931b22327208fc11f0a750676119819d06ce4dc2119cc0917b20d94566419d96460d8464d411f9b661df41a68db301722aaca8f84812ade1cdc27880890a2a19a432c80b301621024b6a83a90a2225bc43f884f0466067442a87d127d222bc21c88db2cee1794236811f1b82434454f81849b832a146c9c6d91b25208636082cd104129f6be48a7c9b7b049c09990009b5304bc091903e848f36a4895824722f9250e10c89432a320b1a1a6c34d02c11ebe8cd854d21790d361a680890f5d36e61228db79e72406c0b490a09b6b467c8cc854721750d361a6853a965f03c4ad3446f8c8e05e42098231045a2cba225c46f0905111622584450b591c561f884128e131c5438486b49b6711ac17a45998b324ea21a6c34d0a1936b657b836717bd1416bf28ae887230e446d9854b0a9a43721a6c3170f5e141417a83170f5e14141a6930f0ef936ae91c877c9b5336a476e824b222536a612482451d9d35ee116924b12dd2a96092900a8e830734a2446b782d241b21a6c9750699078611a836f03c10fae1f883eb0735153e31a8d7a872336cc8f2854f21bd0d36b9d846b0ee61cdcab78639245a4b3c9e881430a2a44fc3e0974508920e741d480b112de0bd4241951f0466067435b88af076e236cb3b85e50b7a250c1c8831906f636cc6d48a85069a1d046d5836506ce2f6ca718be0872305040868aa51b5a2a141a683911b692a966d48a85069a1d046d5836506ce2d1c5f08bd50caa131c5524dab8066160c4489221298e171c56a434d869a36aa6dac03306ca0d9c5ed4db3a3da479c2a890e09b631ae4a5c4dab8eaa531c3718cdc869b23cc4788895248236ac345834d17c61af465a4dab9b5636c464192dd196936c6166834c9b572fbc96e8c24869b4a64bf3834c98fb1aec38247af8f5e36aa50cc73114310ce66d48dac846708cc63e433786720cda6d6d1d721aa15448e94dab9b5a36ac2a38549240936b687d91010a8a43d23d7cdad0f5d36a66d4854d0a9e47426d7c22d006936ae9048551241914362358d3f0a191ebe6d587af21f936b629f85430a8243ca6d5c54d0a9e481a6d4d0d30a9643426d3d5f5193936166c28c9a9b4b153c6d1cf5f02d2413a6cfc5490a9e47ca633c6d918cd36766888c93002a314a6c2cd851a49315668f8c97002a31526cdc4110cee189a6ccd7e3245d365e8359719212d365631c97c512b536466928c0b1b222c926c6c6351b19364e3aa88f1248213dc6c98d9503820d145664d95981256445914d93af62326a6c8c6b90c6a0b346c6c2231041362e06980cd1dc1362668197ff1a0d1a4e1f986929b0f1b6435e95ed063e51526c2c01518b11c3e476870e9b07013c02a842a973b322c5c88b9d189513ee3a484fb0e8d360639686e127da13026bec6392ea90cde19b80869af718c40194d79879200d2470c62d11c1359e7988d6720d605a47bb4d7782e63ca24f4c9e91e81260600a8b5e92832604b31461d871a0f541df461790460efa281c61d0c2e140c0b58940927b193449e4d759eb24be230ec1430c3926fe31889be892f2aec24b4a4f8a1e293a4e0c62f138135ce0fa95009ae314c4b7d457d81a615f26b7c64f2ded1f7e01d87de89471aec25148ff8db623fa4adc6b312b5184628d861084ab1b0412a405f8d7a017a4c1c6f7130535b6829908f02e247ca6b5d3491d75359e0b5816d1e2535968c596ef2169356e858812b1f25355e06980d52329354e30f84309a9359fc10e4d43964a0a8c5d14d3fa49a14ea697c3e50bb92a9eb80858495032a045538b249a57015401a894b072e121a694c6d1280d348e39094b09a270054624489d84e622741e84d0d825e048c8204c0da3d25c9c8c546158c2a186c1494be9a20a42f433590f6978f2f1c06a80d3232d2f1e85e80d721ed2f166b290c6818f03540638f6e9737034c0638f48965b3f0c7f6866b1fc52b468c091dd0cd64752555c1510a752a9637187512606126a1a8c35106ed29f610881ca94cb1c5c3be419f80aa59d41e5819e944f559c33841cb8ec2072a4b4c3fb25090abe15796f4914f229c691467592d219d2453c8a72dc640da347c68f20e11a4e1fb840c81c31a4c07049ff963a189a4f6c6d10c825baa4f3c19d03d11a4e3498fb905d63e8a4b4c0d31a8522a6323826691272cb445442e183f2455214ad1af239a0bb47ef41a1abe20b840d0829490cb117cbc047ff84de1faa3edc215281d1ee6325847e855f344c1574797a30242cc0b590288ec31d849534593965e164a3b0ca6506011a764bc92a68d27038417982ed22190e0e02483828d1f35ac0b58163210517f609f833e8bbf0214a9545c984320bf22dcc6152ef5130e4a584c286db) (ReplayFast.packedGroup 6 0x115cb48858ba4722b0222bc75d279a115c3bd858a88af115c3ae88051b5e5a445614daf828e18b41118821000e2d5a402c75d100a1d74304969116fd162e5d38147301e5a4455e44578eba4f3422387691ae258bc2c5840d08ae0e746d7822306ca39d45d48147301d39d635c8d9311be39ce93692229b5f2af40198abf0b9a26fc1b18b7f800e2aba3aed271088e2dfc6b8875d2c5e0d942c58ab696ff49c45cb8e731722196422b962f2dba14bc5bf86e30a2a1d54478924109ee0d146d74e738c9a1d4c6d7d691156d1d769e69271171a111c3b48d71172658bc2068457073a1d745c84d7b9af649326a3c2311b5d100e201862695eb37346a38e028f8f2bd43e393c29ce30834b5f4307ab160c1a717ce2f0a4e14a46604d79af7600d2581c3cf160531ae1b793352836511c0a4814d1af231aa737c6df297d39b60a188e09cd31bc44ae89089cc316f42e2973896b72d6cbb08b62897311a425c4e17aea222d2677ccef190d01d633380748003000470b49ff800227fa6e3c0011b8d1c4600087108873000421c470980021c2272ec0012bb529f60008a7c9b3700046cd49ed800227b26afc0011abd20560008814846f000411b4b0f80022c3a72bc0012da9109e00084268f1b00043c64b7580022dd2729c0012f293946000934a9c9f0004ba44e4d80024a02725c0012aa939260008ed89c8f000489f49098002242207fc00101fd3916000965a8943000425042ff80020bfa720c001296d38f60009556887f000421f4e3b80024a82471c00111c5232e00088ca8f2700043c9449f8002127a313c0010c4d1ad600086b49c7318b44834e37844a4e9a71ac7d726d1269e18f89a69c67514480f4c4b9896090a1c6c38d077d34f632686511a79389e06a8a288d0f1a1cbd74e259c4a389a717cd010a4a336a716cf4d1e760c3c78449af935e600a714d81311e9290e3828a430e0d389e67085251a0d35de3aa94a5298e35da625cd011896005464543498db617141a498069ba3374436d8e2296572cac23f48e18a4e238233dc67b1de5389629397de9c47192cbc64d2d9a5a3cbc0b6816b1e2134b67b990fc90d308149ec47c59a5a059c0b58ff48e3b21a43e2871d2a2135de3718b8498af5e2cbec8b8492df25bc62b8d7720ed315e0b3816d1e3d25be4b790e290430d8c41047af898a1eba619c2cb18ad2046aba881096074fe4b8d47c582ce1f12365c6eb0d9526be36f8c32833306644d7479f8d861e7a4adc2db12b5067e354819e953703f454d42ad825e0ab23a9c6350ea51e261ec8b028c2f185c3c44e21827e006a493c12b124d38761b380329c3712d408d42098406082270cd18f092640c270bcd1b2609385610381f903fe442a708c12f1c21384e4a5848296bf2d9c5ad84c716bd384609281332015335e66b90cc9c1f430c18790a6903f3d9c40f90e4838b020c0e24dbd9fea05a478e4da9a19e41140b1908889c73d4c822816f211105062718140954b36f46d48aa52191382e10181fd2235382613097b504cd15de2bb95e89c0f1b64acb87069c0b4684822830f229d380658a82a317250b8610382e09bb71bc42708dda9bff11a42434df99bf22f3222ac54d08a937265e08dc916f537f68a7917504de3d4a6fdc639081d3526af88d489bf31a6434f84bc9bef42e438090be9b7b04c46de49418dee25026fad1c723421c048e64df19be246740fb91689be307ec10291409bdf01240238f069bd702e46058bc9002a2f6267eccfd1f520bac7e34ba58b8a17345d24a2987c64aea26cc3e309b104b60968f8280e7191c03949ffab2a085431f89fe917b131c51443efa5ba0fbc46786031179257e262895e861332d459f8243177a31c41848d409bb316f46ec4de988be145c4644de78d7a28a26f2c22125dd378e98c80329bc34c64ad693ca954f18ac5534d138dc6344a6efc6b90d822fb26eec6eb0c0d376e36387289bb34c642bc4dd78d725eba22bc4570c7210420e3c661038d344e3728d1284a318bc151822104a1374e2e68c86834717340d14d818ae236026e8d3ef2e1915e62bc96d89b9f1ae43814d138db23112677cd1319dd372e5e88015184937265b480151779226636c97528f47050c47742e7912a1af431585cd05ce1e8a1a4c8992dbd0d1e1a383489b6b18fc6da4dc7a566258c4844dc5913219b26e1c8270cba35ba6e0c65f2d9136d61da86d12d75369e2e694ae9b274e6c3a286350065231e31686b90c9a0eacae388e711ca0d5c44a85c5118e123c3814d918d821afc6004d698dd60b3c9ad45ef876a17ba4acc4ed09d625626abd1ad20aa0c3c8ad4d2da0ea05c4801486990d2438a3d7cdb50a7e1eba493c039283a249a109c039006e3aba0e1c213038508f604e823c980f3d8c829816f211d2aaeaeb8c98805b5be4016869c8bdb4234828816f1ec115de2bb822b2c1117ae2f685eb010d15ee079857a8c47249ca648622953f01240238f1095033d94848816f20a929deaa6835b0476164a3d7c7af233d27ae1fa8a888af70bb42bd496f980e4242434c8690e39254615d94fa8e3b35a47fb47118e3a1c4435a48db8c361884342486982c64152366c16502c63c1a33dcb651df5001669692390009112e4a5944b00690016002815a84673d9482a816921c500161198161029a052439c80050902101405883af0812)))) (q (q (ReplayFast.packedGroup 6 0x90c51886b908be5a446c0892d05924f2c92194ed131914c63bc8d8311fa14c453c48fd8ede360c47e852f143d23f63bd8a9d000e360c4de877b15521ae454e85c50db618b432588fd00de166c03885fb0ac6157429e8045009e26844eb831906f60e14b5e8dd12b3247c4872889303ee0ee4266c4cd26d1275e546831f13ad2a36027805119ad26f63bd877913792a1e02a8053150e29ee32f947c937b360c02a804f151a26f253cc7751559271e32f89c70b7526f628a8a7914f614c42978a87141e1b64bc588f326be26f40038113297e26225eec77515412f3e97d853a823f18ac08f4b5389ba22ba56ac5c500a607648ae45e18e2217821e0c39d08660f024ffcf2b02da05ac78549958db25694afc4477adca2f740b58163210d006ea5983fb25f6083c37b865f2e2a11a423b8139010e006c21580bd1015006e2348477027252cc27086f70cbe5c541fd92fb041e021c228801b2962354c36884ac850f1aac34f94b325f6197cb82863f0862189c1438d148f5f1ebc8cc919b0a8642e24c9c7d911d1263e2de84a48dd3194c37448ef800e119447749798d7a1aec0038c1292eb1b544bc86b4925f46048be8547216523be98c89ff107921c632386268f871bac399c50f1bd11ba637481d91a41174696787372d5e50646bd843889eb146c6444427958a0d945e841c7859e1b944774111848619343a940bf817e2b542138d7117c102fe05f8243047e109c5f0873912ea2fec3b9877b0eda309405c8c270c6a143c28c8e4704722f3c37294890d7e13d205fc669038e02fc746877c817f044411f842717c202fc43b88e90ece0dc461294470b4f50dc27acdb5182102fe4ba8bfb0222109c5f08739017e26541b894470cc65aa43138bed00c608ec358814306b21a8416f844a838f1dbc0888c2712ea2fec3ba8c2524ba2382088c97517f602fc088850f0e663092088c42717c202fc05c818f02220a741518b5306de08d40e39447071657acb5f4111884e2f8405c876f184e25d45fd8775184a1934317898f132602fc2938e8b11ea23cc47892c51156217c1e886710b7a0f9498c8c110ade16fc2e88c19038e2d4c110892f0f8613d405a80b70cbe52cc91e92ab17da344c1db81110939071e1b781c727a9109e21392391849109e4ba8bfb1b360d9456a85a7084e20a4476887711d6332c05c814710e2146c301979909f9332e6cd83652d222b522d3c97517f6143cb4880b8884f25d45fd8147084e309c29394a6884f366c1b28ad512ea2fec05f876f0eda02e4121851b0c5a098c5a9949f19121a2c66542638e6a0dcc15a822b0566109c2d382629b3725d45fd8e890912051c6138d9b12ea2fec05c850f0cfa0d1e46f932324da0d1a744c97517f61dbc2448c2692eb25d493880b89b371db41214975a59e3a344ca853d12ea2f846cd85370ef9366e7468c250e6e02fc4ca876d184e1484235924d1d12050c6cd92a51af62b52746c0bf0e653a2e4568bce9d1302cc9a2922d15aa2f840a192a49d0f43a47b4816920b13a1609780d303653a0e0b890449b47368c86e4e818406081c3374e7fa16a3d040b290808e7b1cf45984e7da10a40f40b78f4c943b412c0b190d6895b28742568e789cf760643a24e7783ce55a273ac8e52ad139ce98584be8c1b1834aea47b787b21eda221c44302091e661f181330f3138f6145819727f92f9e5f3852917fd37161fc8a8888db07cc2364daf8bb20c94acc4d719ae2511c3c8837d288535c611780b308ca53ba6b7c221054635ba6afc64f0b8a3714bc94d158cbe4bec31392f313cd129627084a498af0feca558086976f05a40ba90ac976334742638242975f06fc42e46ff86261bfc24c4ba9822639ba5d3c4e909ca25525d2c36306ca2aba432c52510c92af628d850f059e089455e4ac1800e2b5255ed3010d12146c287814719124a6446f88290e8621dc3018870943b38f49b3476984161da2500d31302b5270e4e18a1d06ce0d8c57749c3991e2c5c1b08bfc8feb0d9c132424d8c6a19143fa824c915f01449d7487381ae0c9c51444e7876a4eb217ac4e705e921863729758905714841b185e90382237c47892488c23143c308434389820d0a402c6f10d8e11a435a47d990ee223443096110aaa058c9974769ab16280234dc6c124860d9ca6546458c6a1d12204c39d0fb1029e13f818f09625a443ba876f0ef21dec9e6927108122eac5ca8bb917822b045c38bbd000e5e240538b5488135a443bc877b279a49c42048b8d156e2e445c980071692167692193771b4d10260c7962f081a10240ad4483800e017c5a3440d888e19142178bb7252e187c3108d5f2da1102605880ad2d2249c43ba876f27621de43bd840d279a111c28a855d2a3e12041ce83a90812120c34d921508ae22bc2ce469b8cbe4a4cb8a823d0292270a241c69b0d56120a2cec59d16ee2e9c55e8a09137e0d9c5a8459d8a9e001caf3859d0ed2160c9d18c5688af115c4378baf0b9a2ec23d6c8f311591da62b78bbb177e2e2400385cd08be2dac3d68b568b3b153c5d68ba700662ea45a6864d0b391d761b288051771115e5d48ba5174d10369e69271088e115c3ae82230ef61dd45d58b95177220ac40287691ae22ef4b17840d073a44b4739889090572e545dc8bc1028e193440288731056345437097e8900b0d840038b548ebb) (q (ReplayFast.packedGroup 6 0x143c35c83ee8007000c4ba45d1800617422f7c00318ad17ae0018ba68b97000c6a345b1800635e22d6c0031cd1169e0018c6a8a03000c280459f8006384a2c9c00312b1160e0018dc68afb000c2f7455b800629da2acc0030bd500b6001802c8897000c22544458006111219bc003066d0016001800488df000c237453180063652296c0030d39130e00184c289f3000c2c944af80061aba229c003127500fe001803e86fb000c2d8424f8006093a0c4c00303110de600188c286eb000c2294343800625b219fc00312c50b560018e3e857f000c4ae41d38006256a0e3c003057d027e0018956810f000c4aa407180061e3a037c003129500d6001803480db000c043406b800616b2029ce0f200901468f38d9f21c1013e32585c51c4656dc33640458c5e35ba013ca71071500960b58f2880471934513400386ea008c0228025004e167c0e3804f00a2008c01280450e9e14ec001806f068201b4038806b095e2a04281837906fa009c04f87710df6014c527814714363c84305907d1ff2420c84382d50ffd071e0228003004a027c3b88583147228ac26088f109ee074c29840038006071c4d28045004e009404f8771135a274cae486c128d225c20e3c0231351000e0118025008a1d3c29d8027013e1dc402780510dca000c50d8a0329d6143c0a18d96800701143728023004a1d3c29d8027013e1dc400185830866013c02881131e2a071c5158a7f13aa53ac287888d2721071e0118025008a1d3c29d805102264154029902503b2071c4ee836f129d071e02284c111e6217c0288023004a1d3c29d811300a640940ec9055009e009c04f877100da01ac0378071125213140e3836f13f212bc2878d96838f008c01280450e9e14ec013809f0ee22594287855a804f009404f8583004601143a7805300a2281c5228a230a4626cc01389e10a76044c812905503b20dbc4a940279366008c5038045004a288c291845f013e160c52285710dc61dc4529872d059e130447988f126b6490435f94571482119448e4025804a26cc0228023004a281c294809f0b062914926815113c21304478924102861dc427c8053009e071cbc88953043e199c2e54025808a14b40128003013e160c2358449068623d49bf80270d8e0cd400384871a520c04531839d034a265a013c0450006027c2c180250a5a11241a188f5115649340a88433004e0cfc2ac862d0afa11fc65389e48afb18b4022809f0ee2000c2c18433105615f465389848ab327c4415898c868714743a797e1068514b60228003013e160c3b88a7f004a147426088f511561cdc21992cf083a1ddc54b88ef14d601563158ca6804b4b3c0228023013e000c2c18a0f0a2a107426088f12482493402280230ee2286c029804f028605444ec92a5122626a496b894705665f3a011c6b7259e169c328923914a6011451c851910a6169c328923914a6015402886b70976131402280030866014c0128023004e013cb3189410d5217dca0d89650a5a156481281691e79169e2d380028ca31adc5a9873b0ca115662ac925f2c851ade91c852f0ca31e1c022874f10a61df227cca53148a247427c84c08bef274c4fc80151541169e2b28561115d167e28e85191405160e32f805500a651f22bec04514fe26244158a448ab70154028852920d64804249920c808b01141bac4470005011604f8777008a027c5438a5b06ea1dc45564375808a2a742cd8003086618b41ba931914e61afc65385bf117222dc44184f70b064e6cbe6839d147a5abc003956526dd0dd60228a9d004e01bc03885f7000e0cfe2328db4813f1e1c6d5804580da015402980250046013c028806f00e22a3c02287670ede1db43b588870bf624343b1853902a613bc09d85ed071215f4148809f0172272c4b089f5157a28ca04fc09f098e283c50989a915aa251a022c76f008a0b5c547802700de01c43b6876b0ab617ec51040458eda01145478003086601b4035805500a6013c028806f110e243433185150ec61e4c16387670ed60cfc1c5817f06ea2a5c4e2898d125a0d9c7024375804e24e42cf85a706ea29144d989531abe02e22d3ca7f13a625946af8aa086eb143c1ba459f945626b44a78d5f14650dd62ab888909ee5ebc00e86b90b4d01161ba80448afb294c50d84c7154114c63c38a308a5b259453f81d913a501164218e4e8007360c02a804f00061d7c2164003808a000a0e9c1d3000e25fa0d9c363017d027e5238a4513662b544a94045808a027c3ba877b152d027e3bc804517ba360c297806f137a166c298877900e219a42fd80450a2a130447a88ab06ae158c2ae853d2f7e5c442e2809f2dbe17fc31581b314361c7c50541b387ae01440d980cb0876214442785130d6e440a04fc055009e546404f81b304de1dd44b241b3809e014478b84931ee9027e3ba8a1a808b360c4de85310ef2145426088f3112a23d445583570dc2166c2b1855d0a7a01540298045009e014403780710a5a19a431685fb0a5e167c35c97bf2e225c342e296df1c221c0c2be9519013e0f644a388fb0366007a04fc6b9112a1b842e287032e1a194439688c7091a0c341728493013e40422cfc62d098223d4455937f0ca25a446f080071262299c2cf80be8a5b360c296852f0f0e284a296cd830a5a360c4de85310ef2145426088f109ee0154013804f1622) (ReplayFast.packedGroup 6 0x3360308e5f0ae621240668e79091612acb528e5a819b018472f8e6307c61f844478855013e36840078e3101ae353c066848b2a1a55d4ada8e430882080c2ee81b10cd239ac70687092a3903367318da12c9e375204fcda10072003c71880611cbe035c42887b327ca59349898ded1c86398c245855104060f8c066886d10d61f8c43d81d1267606c42ee8e5b009638347358e1f032e577a030c0611cc6353c23e84ac80c310140078e3107e2027c0308093023204dc72182031bda034c42881591afe039c72d804d049e123c105c41f1ccd039e07381599ac6003c71883f1013e01840498119026e390c1018ded01a62144023820b023a122c1278e5b082e0562127c5730ae20f6430b411980da4dac0728156812700e46d0406183e6020403e809f1bda0fc40078e310aea15cc9b581170236375401480ef0916368403080391c8612bc4a28e6b1c3e0f9c025809313de35fc048877e813f0fc40078e3110a215d42b9813512f61ecc07481f31baa533ca1e848b005203bc6d0803900c2390c25789451cd6387c1f3804b012635fc06480912425024e2ba841b0e36396a030cda1005215c42b780611cd608546e28e0d1c3e0bc4a8d826d04de03046bf40619b4237542ee88a50f4a541a007c09307e2027c72180611bda04d44bd834303e608447358e0d001e398c2ee88a50fba06c46d0400f826a353c00781190942159a030c06102fe280210cd3131ba9039e20d8d7e80c3024c04f8e4307e2003c73180610a9a3992007c0eb0272114c1a1883f03e608447358e1f001e383204fc217116d01862458061019a0f9c04f8e6a819b2144269409f863236840498d4f0aea15bc1ec8e5b013e540c706409f8832163c53e4061898a122c42893590fa6027c0308184813f05fc0498219019a10146b14093813e039c049848b1bda397c731855107c6035410cce631bda2144a994093813e37b40498d7f023a03dc0b28dd4812708646b180931246395210cc09f023a082e05086c881cf027c6f683851c86397c42885750ae604e41f980e71cd608642e482d51afe038c0238d63006e022c105811901de1e0c6d0420b894e05660b68e6681cf04e406a88510aea15cc10383e501ce3834108806d05fa038c6bf8d63008e00dca9f808b0f561fec3bf40e7840e00ec3d596651baa36840ac81b0813f0e1472180e71cc60fcc127809f041639ac17082111c3e383473c800f807615c42b788530f56003c42540e781ce04d41c28e431cbe21442ba857107c60fa441f806d1c3e07cc10c8211009639ac70685dd0076228c442887b00d21f9420a80cb03ba358c6bf826d2c590fa61f181350ae615c41fa83e91cd6396c2ee88a310465a6c1df48b787e203ac02041b18aea15bc17881b09163086416a48af9cc622262b9856f144917762b8856f0e02081c1f385dc910f15cc2b783a090c30f0c72d420b8416027a3d5c4ab1cb60134428885307b61eaa429c5730ae2122c2558e5b07b60efa1d1c5730ade0e8a428c8511bda04a46d04851870e390c0958da0909f472c82281751ea5210e52e8f9890172a04405817302e23c22405cf1f02ea3fda401c6f30fff0dc42c147c9a652200c08347b9912a220c36a97f30d6628d2343c8e711ea1a1c458479387fa0ffc3bf47838f0658c23b8c5253021103628a840c8e1f197c02247078a4e2f9a28ec2a31139145e293852119c90d6e11d814d06b513ee3879590893f5dcc07f815a87df1b0435c80bf0643001c121409d813a0fbc003876d16ed02765be877106422db436e84fb0eaa145c5bb877107de1dcc5bd86b9014e2dc41908b6d2b922dbc24f847f0cae131c36e88f3112a1c1c18c803f1c9202749264517800e0fba27dc0a716e20c8428f8b6c87df0fbc5b784fb04822df21f7c4fb16fa0c845b68771014e2dc426386dd0ece2dec1f785bd0a2e4c645b945178a1e145c4c997cc89f71dc40538b71168e0c845b684c71b0e2d6224fc0a716e20c845b687710a3a1704a048b728907143c27d4321864248e45bd42878dee14e41e7801b10160a1c971432189062dc41908b770c5a1dc435c846924b62dbc287874311ce239446f8357112a48843e48b7d0a72127c40587b8893f1bd429c880b1655120e3b8849f06422ddc9388b6f0a4e4f3c2418b72893f1dbc5be432186421dec5b8432186421db45be43218ee21ae436c849f16de1464190845d0f262dcc3ff8815922223ca3c9c793168e1dc424f8b6f0a32122cbe688e511be225491084c12e1616f4bfa8b588f271dc424f8b6f0a1e146435c879316e6494c559948111be48843ffd75716711e4e28c87710db21ae424597cd11ca237c44a9221098211fcb8592fb0b7a1c1418c8b00893f1cdc3c988f109ee4b3c926814f0ffe1b54ab781d3093d1ffe5a392432e762aca3c9d79d08fe14842604771814e2de43b88b7b0ed62df45b8879316ee295c47884f7000e2d1c921801d1566143c2e88b6e8f271ddc5bc478f898e483a134c22d04d11e1e24991e28ebf46ec8b4830f20d1189e11886268b9f173c05f471f886654da381d1e91b3e438a35bd4a320a11abe9af87ca8a3b147496e94d309811a761b38860882310cc2084189831235c22f4c5e93011194635e86d919cd006e1e7801a8c37362c85e80cf1d89182e310861b01be238a229c13908a517de09c881487df))) (q (ReplayFast.packedGroup 6 0x35c4229d24300650d165278c490a42496c62086e30eaa23c492084f7068a174401941038242040a228c33f1885110e228844d2df20cc6199833100d9110610b89e28207012401c810288631a8c40286ed0009109eabe93f485270a44ad082928833080c0fc914287e30fc45ff441597fa313c18f8d0287e3314418f8d0487d309e4717422f845e22a21efc7b302c10f6e7798b651de205ac33d405180a21c0c2a0854321b90f5e417836887ab41347ad816921b10f3e993905084ab3a9c75d81691d81093e12a824f1c4909563ba8a74849f331c1e78e2f0c9a29d43bc8cc30db21ae4003824f04aa31dc39c8c3d063e1944b30873f078632f42e2822f0c824a4c65f43cf8ef629d21e1c3c30a4e14a457f43c39632149458543bf8df224221d9c5bf11390e8e36e84c70fb10e3611183650a36051c93d8611069621dc34588e90e950df693d88df264618421a1d42100c10cde22f898685ff15f427693d085fb53140ab41c983920872178c65911c5033e06780c9249d033e79f80cf1d490796290927682df0b3c112865303b24e849ab9561114205bc0f242e781e2262a170d2251c2a46ba16dc7311ad1093e3a78706843302cc237420f85b614c208cc6d10231082e35e881c840b1894305401ba9664bec10783cf0036197c218828b03d21bdc971807b2c95077644182e683a30d0c4a141c78e5e1b2a0d8c4eb09da01b209bc14d006904d609a8136832f30bc1b28ae0826b1cec09a836706c62b6a0accd2b09f104de5748c3906c22f4209ac427178504661d985592eed04165ab8bc106ce2b0a07ccfc71f660c3c7c240f399fa2942066d1cb1d06422204fc0b304c25064b5683f1038d024e26f8c4281230fec544408dac5e055a03cc50714e901a609f833709dd018631f86d1076a578498c97d10826102c07283f90bf601b42768480806301341ec8e84801f01846d080311cc601a40668ded001e358c0aa80911ba9003e0188e631b420184034800f1b7603c4049804910a215d42b9857100ca1e0c3da808b104635fc20d88608063018403c8d7f01be03cc72d809f1ac6003c6dd8da101e2024c0188e5907e201242ba85730ae2107c73384950786211442587810fda02340b58dd51bda5db472a813d04da0a2c03694d51c3d01e60798e5b013e358c0078dbb1b4203c404980610062396402485750ae615c404587850f021fb442283c300f20ef406681131cd6019c6f681df027a03a44f58e1e81e7018420b8e67001e36ec030841b02ea35fa04fc0311cb21014030407987b601e2034c061001e36ec24884931cce105c72d406180d201840b0406980d2027c04c8e5f00c237b406a800f1b76012406c8da102d6030472a8e6705160a0c2118e1f1c62396c0fb83d7165d027e0308ded001e027c6dd406980c237b40078dbb02c63752030c00f1b76012442885750ae601a46ea80f500c2358c01b808d0efe1ed4a898da080c336840308e631cca003c6dd80691baa03d472f8851020a1efc4198091091603cc733854109e503ce0188e5907e60df42af85df0ed634fa048c00f1b760124428857501ea00e42b98783012235fc08287b5104615c40b88e6708462182034c06900c2398c0188e59001e36ec6d080f1027a0fcc72f804910a215d42b880d12d3204146bf87b501b657643f2806d04da07cc0ee879d1c3e0f944f58e6a80c301846f683811ca901a60aa8d6280c3397c1f1800f1b763684030816b1ccd018601c800f1b7605a40348d7f109a01842118e5a80c315cc2b88493077d00c601888af006215cc2b783a101e6397c1fb80f91bda04f4074806d03e636841f083d500c239ac72d87e70a02292c3ee8e430362383207cc0f3019a397a079c0310ae615bc25440e7910a1fba066c00f1b7605a40b5820b1afd027e0b48d7e80f315cc2b883bc80d3003c6dd804910a2058c0b48dd51afe39544cf8e3101a601a40fb820503fa387c7358e3d1c1901860078dbb0ae20f7c1ee83e107aa398c72f8e6b1cb604f40748dc50a02292c70f8e431ae63832018c8410f7e003c6dd80651b41003e6d080310f663754079800f1cb221442b894cf09160184422861d1cb612ac7319525111101860078e5910720e8a018cded0062398cb26863d1baa059c7334031806236840078e5910a20f7c44388391082219c3df84d32ce6122c10c40319b42003c72c85710062398c1ef8547110e399c41b884110461efcb3995ef1baa03bc9898d5509160e3472d40319b42003c72c88510ade4d9c73c84ab01de110c72d400f80c2397c066800f1bda15442a48e630c7a399a007c09f1baa36840078e311a9e04d4a67943d006200bc01480f901ce39ac03c81371c8614b43f0950b0f760462073d4cf091604d40668da10072003c71880611cbe035c2b985710ade08141f2866b0f56176c73188a30a8a208c73383bf1c36396a066c0611cbe003c71885710ade033409a94cf287a03e4073888f0fc204dc735820507ca19ac2ed4137805200bc0188da11a9e01e4721852d040606c4a858e0c81cf0334a1e80f9005200bc01894cf026a027c6ea8da11a9e1eec0738e6b00f2390c296950b023357f4706407988ea1c442f0807905fe1bdca9040e790d60334a67848b1b4200e40078e3100c2397c06b8851040a0f943d584d31cc503360078e3110a237b406687d5020d) (q (ReplayFast.packedGroup 6 0x20be91c8d0e905748e451b4823a4722a4240ed2391a711fee91c89d08fdf48e44e647e7a47230e23f2d239189d1f8e91c8b948fc348e45d947dda4722d523dfd239170d1ee691c8d348f6b48e459f47b3a47233723d5d23919691e5691c8d1c8f2748e4674478fa472320a3c2d23917c51e0e91c8d028f0348e4647477fa47233123bed23919f11dd691c8c208ee748e462c4771a47230223b3d2391a2d1d2e91c8d248e9348e45b4473ba47231d2393d23919351c6e91c8ccc8e2348e46a04709a47231c2383d23917791c0e91c8d4c8df348e45d046eda4722f02371d23919c11b2e91c8cb88d9348e46a246a3a472336234dd2391a611a2e91c8bb88d0348e46a54673a4722d0a329d239196118f691c8d068c3f48e467f461da4722a5230bd23917a1184691c8c288c1b48e45f7460ba4722ff2304d23915ad181e91c8c1a8c0b48e458b45fba4722c222f0d2391645177691c8afa8bb748e459a45c9a4722cea2e1d23919e115d691c8baa89fb48e460944b3a472334a257d2391945119e16f8034841b0e1c39287790ed61c6439b833d1ca613f4002412da47232e457e869b17c90486096904702423f4a096c1270259031686785512389028e10685fc8117022c06284b301450e8e91c8574812304f40484345816a24320b1d23915d20d14570877b15ca18b43b78aeb08ce1de4573864d01f60e8c0198007026a559456f816306de511c6da43a3a4722ba4573862d07462b7436e84672fb223cc2e6805f0f722b12233c3a30a522b721d1c34512662b821a2c3450746119c572925b15be45dc0b144678eda0d162338adf068a496c56e4467a4722ba42878aeb08ce237ca1b8033149e2b6c1a283af15b9119e91c8ae9149e2b6c28c850f264648843ca964302864cd455843af8e721b4431f80610f1a34521a2d23915d62ba42578ae5068a2b7c2878b9f08cd0d162578ae524722bac57494092aca49341a28adb029e5d143e085e901620ebc09a8331007d12be91c8aeb15d25f8447884f7095e001c2878ac515be20acab28ada874748e45748add0eda2b941208adf07461dac57344afa4722ba400e84ae8747143c28f86b90dba131c4c997ae82c748e457485c30ef22b9c1d18aeb088e4f2c00381632cc22b122e1d23907462bac574866915c21df428785190b861afc1a181628b8748e4558864f15d256ecbd743a3a4722ac4574876f0ed62b8457383b307460dc456d43a3a4722ba428786b92f5e23a428d96a907462b722d9c6d500de121a2c7d2390a4214a46664575833a146c4e14573a472044c63a4567809204944dd42378cca08da2afc66310e114ce28f851b198513f6299972485ff0bfc2e144678eee2b9a1d9c50f028e146c27a88df2f5e1a24345949d09f90e5637083b283ab5cb497d41958caa08840d586330ade1cb416586e50ea223d447988f926fe184c9af8607133a52bc9178395123e119c1f0839f106e1e4c0ea81948a9358f492a88ac8a8f11a42a2c8831b31128625090c2895b1cbc25643f587ea51022a1c64d1c2e19b22a0c39d086644b4ac085fe849f14a4293824e8a63225440497f52d8e082a192c6812ad6558cb36832510e514060b29082833f067c2d944f986ce11f2279c2cb0d7a1cbc36f811308be39bc40792e50c1a2302277c6dd08be5bfc3b844df8dba1af4166886487bf0f7c0af437980de0de2269cc6d1a950d2e81e90c302d646b203bc7470e921a24345860500ee0d2a1fcc5f30de616d2074c3f901d201b2213c5cd084d12be0038ac4895b0b3c22f92730ee2117cbc744a99626494c676435f875200d204dd32b01b60304331809b06bd12867a68169207905ce0b98f1b210e05b4839417382e63c940b38f4e82e705940b990ca884312842108f33019212a485e4421895a58bc21084ad1c0638ec14490e2895b186c254c37f21c50a3eb17828f051238ea253c11701ee056a250c0c7178e128414190e2894343dc0688ec52c5e031e06390f701963cca24ac13f0e4e19ca247c015069111f600380be88df2c9422cc0b915c2005457842978c3e0a5a21ac09d13022e8a1a4c43518c60d161a48459068a319222cc1630eda317a21ac1630ee6317a1a4cc5302c61dec62f416388de3194031846f18ca1dac630847d18a619a40b18b6106e60d24a19952f0dea31742f98c410b8a147c3c7416382c60d262378c650ec614543b58c610ece318c35c845908fa314cb5485371882312436e84c70a1e264c3a1416388fa314c0b1851b0a3e312492d8c4082c709b42378c650ed631843b38c630d72116423e8c530cd226d44dc8163086a133c25c83b72d520a1c1b8837f06f631742f98c311ba20d241aa965d054e273a21ac16304da11bc632876b0cd20a1c63086690869058e2378c650ed6318423e8c530cd23104263816318620dc4a97843598ba17cc2e2920e82c711bc632876b18c211f46298c41098e09b43b3845918c626d44dc965d23de2f2c1bf837b070220448cd8aa5237243f46969067054e0a940b19653212a10d4bb6920688fb11bc3b78c6488df48e4631834518a611bc6248527000e2f2c23e803303121824618447d8c9a18b41a28c5306ce03ec3bc8c6088df0d149388c52868b0d14618846f2aca3122237c50f0a320d14618846f2c862d845ba93351cda10f2237c8f1262a13dc0a184b71796) (ReplayFast.packedGroup 6 0x21540d3843b2cf65c7c1ee902f207240b472285891a45069e097816b0d4a562c8a18419061e0cb206ac37b008a19a46d585610aba2a9406a9193206205a47a184230a5e386408840d5808a19a46d5855d0a7a03540c287d510aa069c81981691e8a108cb3d9190834f01143348dab0a7a035426d40e7808a08fc334825b034e36ac2b0855d0ac60dec1bf853d22f645f48b6800d2166035409981850fa6206c9ac84d90916047481481130e1231cc5b380e70655096e334825a807319a46b2975d1cfe42d47a08dab0ac2157498980470a7a46148c38fbd091654d401c425ba2ea2b8c1c481df04a353ec0ad41dfa19e3d4c367816526d642220d3c38106fe42cc3cb918120fe190c0b68f3e81cf088432782a30c5e490c360966911ce0934acd92c51156069c0d486e104e227043388d2f01ce077a047c36706c21eaa022c7b3008a094412d808f000e165405f425b86ba0112128c04506ba1bcc02283410f6608fc317866906120346b2e847c811f01141a087b304420a8c317823f0cd21c241848dc30519011612d80452d52023a022c7b3186e22944738663258a5c4c23f86f30089023e12d8159011e160c05f408f84b605643d982210c9e0a8c3b780b90c5e0bbc39592430d820d9cb3488e711d2093400787f3258a22ac01d81a90c2609444e08671011e034405283e50f4e211c69781110dce5d8c2999713139231343cd850f09921f62177c15902220a8c38482cb0dd6198cbb194510f06044c22d872f08be36fc822832105de1e82452c7ab0fff490c23e47b384b62d9c3d9809d02b21c1c3b780b90cd25d8cb548b930222143c37583ef0e67001cbd78733059602fa3d9cb670e0e0e361b282230cd20a3447688eb0719096e334837106fe1dbc3b183810172096c3838b67013a13e61f788b284b70a8c093825b06bb0d8423e43218c5e4b146b797130e21096e27c87aa824f24bc00693670f2d04463d9812719020d7466f832102220c841ae8cdf04b6049c640877b01723114290854886430d7466f812719021ecc19080bf14d2311212dc12719021ecc1b1836504b50e361f783aa86bb09042c687b31986143c0938c81071a311419082cf017e0d8c1ae458d8ede02e212dc321017d049e09395651985049e3d988b70a1e049c28d825b1232229212dc12703eb05643ff412791821ecc4588cdf0eda02fc622824300c60dc4a238a17142a51440938b85266a506c0a681490d42112a093d24311ce22ac96287f306ce18b4110864f054622ecb34825b13824b4cb8991c7208a19c40fa80b7024e1632458cc45118222dc3d980bf1162490a45bc8b701721dbc66f87b328b602fc6ef8d1311861dec12148c38f66566c1b393e6916f22dc00382430ef602e245bcb85017e22dc460cd71160d22de05c876f19be22bcb4487b2915f5c24127432186422c1c3d9877b0eda02e466f88af24a6311466894371163237c91095ec915f1ecc28785d11985229666f95ed1889120e97284f70905074e926814f03a51b168158f091d7635ac045469982aa16e20acc3710d521a64923944706b208ec0a481588c030c64b7c45358532078c9d580688a571b0435f8bda8a471d149cd86c117b509fe3188601115a091471441dd8a32143ca13411f8d8a129207dc7790ef61dbcb4880fb196e2bf43658cb317ca16749e68ca481f75a443bc877b01f62bdc121865317be490c1b388e510124f3465080bb186903eeb48877901f602fc3d58af92486237c910811f191a14ac29a8c80823f1de407d80bf0f565a4457c924311be48840c797890962320207dd691031e03ec9388781023e148c258878e823f17743c2978b11ea4dfc6d393cd095d03eeb4881dd023e03ec28a92cf18ee2f5c57793cf0b3a321a07dc62d0c9a03ec43d852b28122f5402f8c7a823f0774b48818f04fe21eca0492cf0a2a14d447a811f00be387213fc6b90c5a1b64326874501f6239c4728515115622549679729279a374a0eed69103ba063c9e684b117aa2bb42ce8c7a83bb18b4326818f2f12117c29188f511e622ac13f80b31bc2193431680fb0db21cb408f81dd1c39047e326862d01f622ac5ed8935023e1734563837f0e3e38e23abce612e511ab62de8de2825b32dc659812d187517be0c3818b0bde061c240818b29560b5233bc51b1a3d15ce2b986e2822b346c08a443196262c7c28785c8841f143c1c64175916227ac14841298d521c2c218406780ce0bb419784cf0f5100e609480391c4d00960ba8024807f18e4953803f0d5a083c0568677084f39440af412d800e2f9418f82e305961d5c09686cb0c5a1b7c36080b32d5a11941ce84268eaf1b7c18f86cb05c622942628de7119e13dc21b884d05e61d5c2328ca4914b1b2c31686df063e1b04240839d076a109e2138ca4879b0f3463448a387f604fc03648a18ca60b3ca1c488f93fe3a1a3e2c7c5143a422a269d23909a5105691c8414820b48e40824135a47204d2444d23912f1221e91c8a64804f48e40134885a4722ec243dd239138521ce91c8c6c8ebb48e43ae4871a47234f2436d2391c49219e91c8d8890cb48e46e44579a47215e2430d2391bb10c2691c830890a748e46e54851a4723612282d2390a09067691c819c8b8f48e42e3484da4722a12424d2392791210691c93b2907f48e49db4837a4724d82419d2391331))))) (q (q (q (ReplayFast.packedGroup 6 0x45e176892b0402081c13d40f787121db43bd800481870e1401f407b86de134a028c07b00a102b66ba80a9aaa60bb41ed406785da019c495408f8c122b64562836915961b9441694eb2d1d0236056815680fb0e240ad407b811e02fa028c5c7017d01363348daa805700ac64c80dd0716056c02880992c5e08bc06f80c3288e190c03d8eed21c64154091804c80f71a940e192b3066a1884214805b8292016601a85b100af0f2c1cc83be80a30564a1f402b805658bc0ad976d29f6186c8e590551dda438c8c58123049201368718051030a1f449aa80a8805758bc0ad93e92fae01ec96682fc8017012c026800b22be106c01580bd00b2012c8b1805700ba016c03e96551f690166025800b1c5601348af802b259e023407b907d22b60a247228283228609b402480b5215a05ec3e6811713b6454c415805700b2017402d804b06c60d942d087df122a3b5412f9108822f012c8ad814706e6063c4fe89d513bd01f6026804b22be38ac0d6853d0aa2459c09c818d095617dc2ef402b8096002c8ad800b009658bc76a80f720fa3ed41bf914306f6454c311914a801706b4005828b0055002e02691e3035a002cada94cf023a00bc65d838a8017106c07b800b284649fc03e802f197657ac84891cb1fba462c8d69131048a096203ec41b284606b4a1e93e3022e02040f78281071500ae03e80c1005600a40f8801b023901f603e807b03d200bc08b408d81ee06b499a808d01b62c6ca1e408d81ee4cd404640f7a59e06b4beb80f706de190a07bc321035a4b3cbeb8329084a026407b94470b624c4a194c1ad064210a433386428643012c026841b2eda457c14591e28613153c3a142fb8d7222ca0f9d3a9298e090a0ccc54914d22b4a09ec389108503e69678a608193145c33b8d00810b063c09e80c92a12062c036808507120e1c385872101f22a8c69f95650296232c0e98d4881f3063c1c08085259e29d48e58085031e4b3c53a83811fba02140c780c92a1204f40c5806d259e29d40f986fb07020e1c19791ac819302140c784eb1b560fb41fb8085031e0324926853b2ff503261fb83f302aa37ea042c0c90eda0212064c18f0ed65422042c08502aa1a4a042c06328060fb41f983f707f60f4c042873507020e241c381990d3e1acc353846b254e2c3c0af931901f219940644199870e0e04031940307da0fec1e980850712057c0cc8665299e03220ccc06328060e1c1c083f30b460fb41fb83fb07a6021424386d10daa0e24a6780f9887a16a43b285150b5e0d640af87350192392c20581990c2a07340798bf917d60cdc5ef40c9887a0d54b1781ef070638b44f480f91cfa032439e42ef8bf62bb41b18ac884cf1e3c2fd83610c1907ae23f860706c2176a0ded1711f8640dc8c0914308320bb40f54039807240920dbc5150f1629d2057c521170102ae194841f0ce901d6381877b048601d465b8007017e02ac2ca8bbe815731cc05594531681028e159822b0c82574413381b7037a028a055c075196e1c0c3bd84f8814702bc055837880eb063c0ad8149029a0bbc1b7945b2836511c35086b300ea02fc3818b41248623942a284c31a6d01d6177941b0d420dbca23945b031e056c0a682b300ea0e2c051859e85df1dec121801303122d02172d33528360534038425386ca363206ac46304a60352163cc030d9a36f2137cad91cde2d0212ec51f2635096e2e988dc84af02cc134842700dd08260038d7083ff1f5c23d41f7909a005409a41a7817210d4428846f185e2ca462d41918ee22d2c5ec8c0b16522b32027c6db009d03ae316872b0db6171432586bd2bf2142c12e889d0a861cfc4ca88f303ee152c06b832705ca123451440e7838223c41b186910e9a492206ac1ab11062024a57922f04ca0bec10383e1166100de41487cd10ee209442f89292c22153401b40a58cc6056498840a1a89a0072022c26f062900e61378f14806f044c28f8176803b004c55f864f0f6a00e4700803715f201145a08527263e23cc4788ac109ee007428780b9031e1ed439584b1279a0444019845f1bba058a022c7b50cd21dbc1b881630172143c56083ef05960074b5487c3022100de01b87b48073004c3da8abf2aca2be401bc5951581004e022801305462efc5b387072c3223c427b87fe8027011433480e70142035401c83851b5614f4128823f15c6004c05f808f288e129ca9884a105d60492009c23f15c629bc17187691a7612840098d59058d004e06180eb01c6368c0d3812504aa00dc0098191200a429c0fc8566802704bc3468185103e1f44a8e952926aa20e41ea857f014a0f7400983a0834f092c0ff8ed31d762fdc7604125a13e405c0b48f3680730354050804500720386b17816081ab0114334818f1b5502861c0837f008a0ddc073862f06f60354b7c80bf01c20d9c0d287090e0e1c0c11083df26120284be188f481ab01143348dab0a7a0dec1bb80e701aa42c47ff8125034e15842ae90b721720f8c104962f1126095c089830f09b24294435958b1be6426212bc70906ce5be405f4209824a01241948ebf006e092c84c958b214a082495e41a79ffe0ddc453868f217a58bcbb68ebf04964264ac590a5061e31cc97b88ae81ab01143348dab0a7a0dec1bb873901aa229c34796db2c5e4fa4bb68353025e0ca403e82570ada06143e987d51036) (q (ReplayFast.packedGroup 6 0x3e628a80f8827b04f43bc8ce4827b0114660851f0a7a1bec21e801b027a05043b58d010a7657b4479935f029a322c0ab816d97f20d9c6b88b1282af1bec0228cc10a3e04f40a0853d0ed6340429d843d2bda23cc9af814d28d2322a0a6c43d0036011466081130dd60b3c073944906262fe40fc832f10223e2209ec43d11be4884af6876b1a01011692d8045027a2e441b793352836511c07e814d0d4205b40ab84e1089505b626e8bcc82af36ac022925b027a523c5c8413d808a496c09e98171a0104f692d843d003604f45fc86c1008a025c6b8854f0d3a2c4a09ed25b008a11a400d8909060a0b5ca2d86d70dea1bc467a8b911a02090cba988ff0279011621e925b1916055c0b6801b06ca2c4c1b18bf903761cd437a8e4105b245dc0f484a925f633d4022876b10dd05b692d81570282237c93691771739055e92d8c8b1896496c2708d0108d210f400d8a6918862fe20a0c01b273604f604b8cec8277025c607411d803618c408bc0971a1503de00d80971b2501165c8816f19e900c654c945b1776056c21e81430dd6044c3589053201a21d443c837f26be217c3e79035125212740be80310089025e04b883d263208541da863f00c211949e584131a52197c58e86ab1c7503966d6836306ca2b4a04bc83d03724c6410a83b50c7e34a424086ab00de4f2c20980e5012e06c4949834e814b1ce42349319107a1b44273846509c20d3c3ed94868037029400d807b8da20ed46ff401b822e01ec32980a501ee1a0408e868b0a72006c91d876b287215e40b7411d86e6045e05280f72d521a0207bc07b01ee21cc12140f790b2029203dc0a5302e0294a1c807b06de4cd4a238149029a17d401a407b8d1601ec34080a528d20c1408e407b8d0201ec3ca868b0caa0794479889501ee187c39c8117014a1dd46b885c90276065416e869b100a4c64ac1824282771dd408b80f70c3e17240ca8db50d35047691d8861164101ee3b786810ef2090c43994390ede1a0408b877903e623cc44a935f0486029408e868b00f6516c9ea9335288e1dd435086a90d6603f40a68e6f1bce00d408684c51ce50476052811d2fba1dd208ec76f0d02045c3bc81f311e64d7c12180a5063e0b2c6198925147e48ea08bc0f70c3e149c28d86810ede1e5207bd25b0149030e16687310d7a13ba052d4390d4603dc340876f0f2a147c052865301861642052c0f70d021dbc3ca86a3014a1daca2d8243110a1dd46f388cd248a216c637861e814b03dc34080a50d1648ec0ec81590ede1e54351811306e21dacbb182430c3e31bc4318817022e38ca052c0f70d021dbc3ca86a3014a14dc30f876b048631bc43188171752200c3ba40a581ee029434040f78d46047407b8653001249c430f40f781ee51a409d411d81ee04eca3486a30a521bac08e868b0eaa23c4920874f0ca6228400492990c3e04e60a1850c823b047407b813b0247074c90e40f782761a8c294874f02261bac411861d0eea0b2c091923b10e2130447988f126be217c92083130fe2522c18e831b03ae1a2c09c92710f2a491432980f71b66050c262979109ae268c24d82290306118423183b92425048e351813b0eea14a43a786eb027a1a2c3aa812311e2117c920861f24e21e54ab280f70ca6050c71b413d82761a8c3ba8661023a04f4b648af30b7a1a6c0a08883295e39342e441418a521eb209ec775059614a40e687f126be1eb209dc6a30a52090c09d877517524d7c47981f2827704ec121945b10e504ee12188730d4614a408986eb0eaa23cc9af8ba90eea04ec34a8601062504ee35182430d1604ec91d88730a521bac3aa88f326be2ea43ba811310be045c32a89a3093a13141db89c6827714a4375875511e64d7c47a83570caa044c0ec93a129160c5434a8701134504e6351861f0012194c22f85290e9e044c37581390eea516c96388110d16562c3aa88f310be12741db8a7b2476076481287790a7504e6351861f08be048c08e868a82470b2c294872d02261bac3aa88f326be217c6ee948b093a1a6c545923a823b1a8c30f80090ca614a43a7811328b60dbc99a8775288e51440a1814d09e601bc82a824305ea14ea08bcba90eea044c37581cd062a0c643f882c928b60c1a07bc53d0a19030e21e82cf06821a8c26380c309a6187c23580f70286325207bc2cf02261bac07b849b076e045c34582250239045e1db81170b92088c08ec34508e1045e08982b5036a02d40e6817d0d5e512207bc51f0226217443192410f9e205c94c9791150605f4a24868b043e172405a81cd05660e92061c51f08be31bc0a38bae810f141c0a9407d879210b2020c07d0186254416182c506fe0e2402080870186254422683c71621010608b865901ee010425a86830859045e041936a810f021c1c28140822b05b480240f78cb20104341842e818f1844429878481870dfc1618777018603dc3b685eb05820aec16283890bfa39e4341867f022a511cab281b7193254c4657853b1aa2031c1b6867b1b4612841578d7507ca045a08ac777058617f41bf876d05820aec08a80b9033a069c6f5831f234104561bf83890eee0b0c2fe85e50d060aec162811d022a0bc208ece7907121ddc16185fd06da0dfc33f86830eda0b0409d8da3094204f440f86cf02860bb41f2820700a221340fb813517aa25dc1dd81831255) (ReplayFast.packedGroup 6 0x3246d591db10b214ea00cc0e70036039400184f10a7a063c00c97dd1c5e00c200cc0e7003235c404b4019803203942bf8044812f039400c8b3d1846012c3bc824302ae239440480fd1a65006e025801901ca055c472880901ce000c00d850f1a3e0114b488097167a1de4121817d184603f605d843c81cb039c025800309e2006c3b7876b04861ae407e850f03ea039404b8d71087a30144728d0b0862202405d40fd81ce012c1b891c881cf012c00c800301ce055c65988df24da52ec5dd88df24da000c00c8cb3028e006ca2988bf1679039e001801b01ce03f43b780e7022e239442f8003192e047463f843d18de164208ed17701ce06040a641178096006c9cd812281cf012c001801b01ce143c08e939b0ede045a08ec003028e012c46f926d1fd210f2073c003028e012c00d834700ed0396025800300361d1c3a2850f0239012e073876f0036012c1b18341000604f40728c050a1e04ecbe6945311be13d45a8413d887a039c39a801b00960d9400184f1012e04f458f843100665f3446f932324da517209ec6d50376191c48d80b302c2062c0c383890d3201b412b8a0c81cf006c02583650006006459e843d2d22347c55e94531775012e00d80190006039c287804b1966347c0c48097167a0d9c0be8c228097039c09e81590036000c287876f06e2160c025413d8036000c07380fd8a1e2922073c01b000613c4073813d0e6a03f40b6876b04860fbc3b7809728a6325c18480e511ca23a436a885f111a10f46378c7f0dea2f344af849e82db039c09e80fd029a05b463f81818ed60a1a0b6c14d0cba1bcc21e80030036117c375876b0246025c46b82c927a65d2cac585b4829b027423f843d00361dac12192e9024503f60fa801b0ed6090c35c8003087a1b7cc0b80fd2e660b243c686290e86232422f8beb1ae20d9c58240fd86e2605ca2881f5288e1dac121876f029a54bcaae8423079603f4603414d887a006c35c94470006012c0a68c6f10ba025c6b897c0829b2e0c66a843d0b3607640f89158827b0064659814d027a305cb7c413d8036006409e414d803232cc00d80e70a7a063c0a6813d0063000c00c8cdb08be2044018414d8036006465997dd027b308c1b38d711679039e00184f101ce03244998e2e81cf000c292851b0ede325cc0b8cc88033039c0c784b1003104de9f2815a81fb052409b40e7803211a421e86e50006149c3a7801b115a23cc478889509ee03f404b8d0b273604f464b8c5501ce28146218c04827b006c04b8d0b0d7e11a40258c432df21314a0f8a048097006c6028d71009503f621e801b0006149c45688f109ee5f3437294eb0286293c09180fd0da2143c47b888d0032056c0bf8555098a2f3207ec01b123612dc0a68032803310f400c800309e21d3c29d86e50a4e006c07e850f29d647cc0a1931c81fb000c293843d115a23cc42f8019012e006c3958cc91a16117c00489291bba325c262816d1809012e1b38b1e803310f400184f1012e00640c79691027a012c0ad97730b4a03f4a76404b8006149c45688f109ee006c07281990a4500660c4813d012e14f421e86e50006149c00d88ad11ea23cc478937f09ee05f40c0845f030604ec00c801b13e6012a0c1c4f70e5624fc229418180362fac9218b048097006c35f856f10be1b9400185270e56117c08989291bba4d6c24e8ad305920c341ec941b26662d44380822104fe319a00cc0030a4e22b400d88f526fe26dc35f856f11e6217c9af88090dca1cac0c0804b0306117c08989291bba4d6c24e8ad305920b4416983d928362d4491581d907fa0ffc00c83bc8307006c5f58b0505961fd20c0c6e5124a0c54165811317d505f650482d714bd05b62288a0882af006c9cd8044829b490c09d414185220a5c5678804827b006c04b854e8247025c6504045812e34ca001c0450482000c0918daa808b048c02280031b5501160918ce5008a33040018243087a006c35c813d0282239444a88bd17f207d4645814d11662c4a0a6c0030486006c0918ce50d720114660843d027a0504472889511be49b445e8bf903ea2e74645935f0e8206d209ec01b027a322c0ac83710b0605b209ec01b06ca0d8c5fc84a90ade2c4c0dd9253008a33040018243024633942638a2d145e1ae421e88110a3e044c6558463027a3e1482880851a46401482b81810306174c2ea879c827b1d8c1bf837b0702403c833903720820db413a8d230ba641ba091d2710006048c3b78c4a824749c43b78d01087a0114660800304860d041f4801b115a23cc9af8ba917f2516c5c88655012e33b431888f109ee0b5c36f825b286e15bc47a937f0a7a1cac28881892e9621f458981a5107637944cb838f073d000e0019565027903de0a8850c80071dac00192710279000e09e814d04f232cc21e88ad11ee1f3447884f711e6217c0228c7f02261bac64b846b0e6e006c28681432626053c91b817d016a048c1bb905304ba15346d290510932105c2e8870b0d12562407b800301c9048e09e8279196610f445688f109ee006c0918bdf2486514c57b414d887a04f4022801b029a14340a181951fd20d8c0ab4195827a006c0a682ff11da23acab481578246308a0a6c14d02ad06161e585ba82af10f409e801b024629a4602414d827a011400d850d028603e4919814d024603920a6c5d10279))) (q (ReplayFast.packedGroup 6 0xe34626406186ca0d8c560403780e21eac3c180db00c21cd43b780e51c960a1c05c821f02221c240a380372f21036e3c180710f560bfc3da876f22ee02e408881470e1200dcbfe406181b6514c03887ab0f061ed438880db22ee018408887b908be1e7c23e40db8e0e01c43d58711057605bc384409f977e597465b4025804a08ca04dc28927d102460cb874281071c7404d818f0122020c6fc834c8107027c38e8187031e202c06d8085070e485c55580cd02be0424b1795a1010629b402640838106597c1e4852d04360e8a04fc71d031e202c2848a75083603a425d40918e3a0e2404d809f23de0214066809101d313840f94091a3161c741c391ad04064244405800b01b647a406b8fdd124e15ec1f28d57012247da04fc09f20aa026c405841b23c63f743c486fb03e5027e8f4871d0712462c06b84c52122415407a880b0016061c06d8d6d1fba0c14b35848108da478a04dc76f0e3a0e1c6b683892d521dac0da80850136027c0749057207a4144380853f017103a60b89093210a423438084910221027e40591ef20aa47dc8d68c0d0e02106c3c3811081371c74066880b2d5202141c3809b01b606b4102818701d2371410a943f1aae027cac38134835b1dac0da952f035a1c74066880b0a12026c06d876f0e6a001c1d1864104c6198c31380c0840b54bc6b691ef20aa3f748f4830523c6485424040798a2a01e208ac621040a10a2012c025022a3c22159c2b329f50b0e38582c30d690cb653a853b0465010e6b882d700850cae0e6877d0b7a092218ac37b06290ca6a128110864704ac68690ca86435fac0ad431d80aa03f6059816101660e24454822d046201ba02acd7108ca01545ed84fd28a65a445a68c010ba20ecc5fa405588ca02fc07e85cd0c560c8402a81a50b0a224491094532bf22d5c18e970f154d015605f846501fa02cc3238321082202fc2e6862b034a161444188b906162a9c02a85ff0c92193c14e82d12e7a5bf45a743218b9a02cc13096ad28320a742a0431d8c9e08a218dcc9d18b622cc592412b825e04ac7cf43159e9e0bb477d430d8e96146c31e43078a360df433e430581e2124c2a587b6839f22ac33883e5258a09dc3f9899111764cb400981cf019607fc858832325550bfe00987b485fb1bbc2de967485eb5e8c3b942f182c6177400a87b48543191c0598e0908250846363898e83eb001c0fb413183ea04c20ccc035078a10acb8380c08107020c0eb82a100da5f541088198852708ac30a8293293507ce0e384470099009e3348026814319a405040718cd201c2020c66903e5000e0208002825b19a409642d9b00a000a01fc03f00050b4e33483f485a319a41fc42c98886000a041c08300050b1633483ee850f19a414342c38cd2221a160c6690eb900060008002857719a443042a18ab2000a14bc8db000507860f0800283a319a40e84283aff6000a140cd7d000509fe334896884f71f0400142798cd20e9a13ac66915c5097e3348a6e84bb19a4150425b8cd221ba12cd7d10005095e90d8002849f240c0014249add2000a121d7a9000508deb228002845f5d140014229ae76000a10dd6950005085e7238002841319a4a8e42078cd24f6a100c669250907e6462800283ef1ddc00141f58cf2000a0f8c65b000507be32c800283d3195c00141e58c76000a0ecc6390005075e31b8002838f112400141b58eda000a0d6c6690be5067e3bd800283331a1400141978d721b0405f410181a604020cac6c7179905b63b6807082531af435c87dc815f0d6416f86a106b6511c695855a80570d6ca23816d005601be3638859010a167a015d5650ef200aca23835b0e721b1c03781290d6900ae1c587790eee02bc3b5835b0e721a8435486b302ce35c45718e53031214ec0158232831313840c0416d8ef21dac1ad87390e1a1c9438c833d070e394c0b686b302ce00140c0c3c9097d05b639c9247067e3972075c50f13ed02965d681ab16ad009e03880268143000c05780a10df24ea447884f7000e2d2c921820915710286ab280eb015e0624001862d09161ce40c0850f2fde1a1c455800707a2028440282dd02da0294af341818006122c39c8007014a35c45a48181171a2adc402805f002506262de80eb0006122c0578739263206042de88052966115a0c0c62d05ae0b74af3816d16ba2d24b4683671ae22ada0b6c50f03ba50ec3708b5a81d7000c07585bd263215d42df816c81d7001c3a495ed11e6225447a937f0e721f74bfa8707100a0b7410487dd0b1636d4a578574815f0604057852701d614543c540eb8a422e2a057c003015e060429385150f1625344a487e3284a2e3c0038b490d821de45ae8b9301d655420c0c071014e14545d1851b259e2e5a057c071015e2e2428f8ba303025c245cb41818a4e0602057c0c92e1202ba0c0c525171105b6a5987e082b3004c55f407182b20dc41ad83590006018c038415986e2511c1ad800300c605620b3c2dd08cd0566240814906bd055e00386d2829b05940b38f48827b0d040fb413b8c560e52098c6a9033d048e10b8e70823b065c3b941198da2139a08bc735046d03f635c888881cf11cc1e640e58e6a157a064c74f049d020e0418118812f086c451404b825654ca022c13108a900c609787c88037103453a40198a4a071a001c01b0096039400184f10032) (q (ReplayFast.packedGroup 6 0x2ac2c9808501d202a4055859300c649c4286814f02961cdc23580f7000e0304043841d083e068416140c1815602a42c9806324e214340a5846b09d613b407b80070e6e0214060828b058659fc10e81b10ad603b2060c0ab0152164c03192710a1a052c23580f7000e1cdc16180af8cce0682055c46b015249c40318737010a03dc05582c30a1a052c00383772be259fc17080e901520214031927101ee0ddc2868e790df653ec36784a1065e210a055c20d0153018c938804c81331e14244860a811f1d3c044858e81170bd42f04077828e143c1be8076811349c443640818c121f74bdc860680ff00d40ad407dad0a00ca037c37b0e51019e372851c80bb37f45af405b942233aa025c36f004d011e8ec91bb20d20b9c7f34039806a009c1bf836f02da0d041bd805b2c5e01f401c8f9f07b63f0c77d8fcb01a604bc0b28f8d02a259349b59313011e0204122806f1f5d00e6013837b00b601f41b7962f006a0dfc01c88a7217a05345cd90832c9a1ebc3d44039806a056c013803506f6016c1b7962f00fa01fc095816d0682050c0a880471ace012c069808f048a36dcac5803902d2206479e403980722d243ee850f0f79012e8078f33103203c45db83d72bd236e2023c05b02a2050c013803506f60dbcb17807d00fe080c095816d021a59349b593130102012c210817721fa3ccc3e587cf25163584023935f11f21bec49594c704de133c0828c0b0546067a025c48b040600d4095816d0682034c0478245009601bc89c404b80ce011c02e897d10663ddc287804a80ff05cc8658f052c9a034c8de91b90a9a1ea203ec02706de58bc01a80a9062a01fc17682f302e601f4892407f806a009c1b7962f01523e7c7e5816505d63e347d7807dac9a4dac989808100df04640e5405b82c200d61c08027804e01641ad944700dd009e02c8053015e05b402d802706b605440a49447071600d4021870d27ca1c8c39281c300fa2a8c0db90e32396462c898905523de47dc06981fd07ce3f74179810280fb0afc0c04027804e07da02dc05900a602bc0b68003288e016ca2d92b3285a53ec11d81bf0b5a5d1c196405b80a6511c03e800300b202bc0b6835b02a2052401a805b0a760afc3788043037e062202dc07d00b6000c0f680ae80fb016ca23805928360adc35982df06b6059c11a866705360424aef926f02de0e6a02dd447000602bc159825d01ba53eca9880af0132506c0b382df0d6609b4a2380590df6014c0b6805b0b4e4c4c0db905522b644c40c987eb02e20d2a02dc66708460e6c0cc816080b3014c0b68059009a000a02cc053015e05b402b805b0112516c95994fd0592188411c823b13ce0e2c9f2805902a20524196807d006901660a4945b256608ec060807f07160b2414b82390c4253f40b68035011617e40558059022902ae0a8815f0a75022e97d84950009022602d8057015e022404c944707161b4c9f482352d7e506c0f8878d2bd60b7c098408980ae078402d804300a602bc0b694470716070c9f28125004a5d74367803b03fa09140b1835b02a2052419681ef006a260c1e48921085a101494180ab04aa1b1440f82b10116043c40096831eb9016e02b80af02aa511c1ad8149006a0ea411b405780a605b40264053815e016c091835b0292063c0cf9447006a014c1c587790ac24f9402b815727d1015e6d1975d0cd6207c02b865f1475015e10380070389014e02180af024653eca23835b029200d40cf818f00b6097c0df805300ae070c3bc83850aba128404483cf01ce02fc1008701103d015e003819e80a7067c0918275015e53eca23835b029200d40b6805305ae4acc3bc84410c420dd402b842c80a7016c0578123031e067c0df827529f6511c0e1805304f2038c07984a103a21de42ae881f017e1c041e74053815e048ca7d818f033e06fca2381c3024a05b402d815104ea077c6578143068209541258163070a15842ae8aa50112014c526808e8247016c2ae82e48113049436782eb0941016e057818f00b60094b26856d01120f7a02dc0af02da02643bc81ad02460304a2386d32566188402d81148247048ca2d80af031e06b42b6964d0ef2010c0cf809904ba0a141c294470386506c35086a902ce0614b83827f072e165c07985cf04fa43920d6c0af2eda048c05787792eda026420d816d0359070e0e19531071507b60128043037f4f949b58275071506b6001804d05721f1a091d45b0ef208d40c7838b024617f43c6856d080e05820ccc2350e72395a0b8c06b07d606620b7c667046a1ce421c842c82bf0eb44904109806a5c740f640f590820c32074c20d0715039635e8dae811707f404540db832e1d12068c0070c2d0186292814708be1b7416784ad022606fc407885d0dfd00de2c6806100e200dc8bb8539013a0a1c23f8c370dea11a40038063097202fc25e83b7059604343744037806e036c28780d081b7018401b862d22ee004c5c98287162a597467b80bf189a05bc2de825b2e2d03460a380db060d018601b80610ede02e4068850f022218b4003809111be4c8c49b86b081a300dc3168071191a03940688b9281cb514c03040db86c611f2030c03700e2036c0728af90b1a051c2878061060d039606d803700e203943b780b9186e0b1408886eb0a1e1cca072c62d028e088c410847c81b72c5401b8071191a) (ReplayFast.packedGroup 6 0x1ae41b380590096010c55c81630caa0c7c70384c50231006600c803100b311940ce4031801a00646f58a93009a075c36880b90d7200c402c8c2f0a622394322846508b1016636c86b92a7900c600680191bd602e435c800d199e316c3758c9d095a2ea4675880f248204e47f44019801a013400180b90d72012c0219565036e14ec02c803500e2003c8c090d701a600c452c8a5518b6302c6678ba3164a33ac1658019053e132c26640318006460405c86b91aee23c41bd84f7234e19140184071801a559429d81b7010d01ae006977c809b00340264067801a002c01a800480c30d0c030406586c612246234063959a2c9c5ec406183ea0d240fb800d1a22300401e8d912aa229a41b38c931ae200ca01ec82f007a003402e885103ea02e202ed74f004d00f60068259009a00343a587730dca0964326803d0bc218bc02b804b04e61be447a80670546088496285bd04e25c4c0e68dc10ecd015e006874b0e4e0674045403d8086514c00687270e961dcc372825904e623c4920877105961be4a4f803d0f25013e0358db2808f003405c956510a100f6006874b249a1e8c0068515259e03d201bc83d076a06e42d9402da9561d82006c1b5006e14e4038803d001a018c3b787630a6e011c0168da9083e108cac680ef208a47148e391c31f9e03141f18d5c806f003401e8037009e0dcc8e590cf02d64112027c00d007a00dc0708d74806f00dc023c00d140100de031800d007a01c437a8037008e113cbf54047801a056a01bd4e71aea12f43e284752b1900360238763008e018c3b58537006e00f41c38df5009e0034023842300c61dac1698480809f198c39a88ee801b013c0038047007a1dac3ad853900c614dc01b8663070e0e240c780710e6a0034271815513da098418582d11be9013e0238539299d011e1c08047030e15a408d4047807a213c06695d92866018ca8f403d800e090401e8047009e017403896910f261c9c02b871a80bb01c40278047107e00f402e878f0f0a1e0422f80fd08ca00dc25784c70dba128c17481a280bb01743bf80fd08ca00dc2e196af098e1b74204405da8a6051c02b860d0f7e0b3494c882726fe03f401b846509665b3cb574057a8a603f401b80610e92137c30b404f807a013c07e8036809f1dbc023803d00e201740bf8389009e015ca2984652a6e5abc04e83c11925013e37d8057009e0194287945308ca54dcb57809d0782321a032c62d012223a4446871f0aad0176a21803c80af0d8c18e404f8a3e146c63b4047807a15a4a21403d80e200f43b5804f008e01c40289177050e07ac09a85c50102269c04e82c10b15013e0238071009e113c43d404f80e20174287862d008e01c437d8dd711ce237c1ab88ab264649b48bb86630a720a1c027813528ba11fa023c04700e200bc032876b00a2131c02b847906410196038803c80bb1dac028405780e204d4038802f00c61dbc0ce851f02261ada023c071031e067401780630ed60e0402884c7299e516409a402f805e099a01ec76f033900be177836706ca2f52006c02f071214ec01b866300e2346c0058def238e1344267803d04da57cc14881170aee138c0aa8153019e084c077800d1c161e747d393d8807b002c8e384e3047a47242a5848108064712017c3890a7601c4003803d005e169410c8064807b001c1c4818b030e14ec01b866300e2346c005803d0bda05542408057238e06744f6805d04c2562caf28df11a121d7c0234057953e198c038826d056a0a440ba819d0aee47648be80cf0426048412385d710d100f629d80370cc601c468d803d00ad01960ce84e280bb001c1504057800e14ec03884e31236067201ec0070712062c0c3800b02aa120401e89ed04c20824af28d09052a0c7201ec007001606746fa817513d6381402e402d8a761d8c03886cf000e00b4a21819c805b002c29d8763062e0e42005c06300d6002c2ae853a8017002c01685652e42015a016ce79010a002c01e837b00d6018c53a804d005a380c6e681691b1d015e042800b007a0dec73c955306fe229c101850300c614f42b28d27112610ac05683db06da1ea4085891713361eec1a8826b0cd6223c157843f072e54ea01ec0252cca25ba005ce79010a018c005837f01ba1c749f48593056e01340b084e509d215aa005c00700d60214031800b027e1c941bd804d00ae1c742b284e502860584b1780d9012e25141498c0d011203241e1819701f6125c129400b800e01ac0428063001629d404480c90ef218b40cb8075007a050c0b0962f009603ec24b94052d2204f201ec77900ea11dc0ae87c52c5e012c07d884907e20d8c0308bf0801702141c5800700d6018c005856501be01340d8872109da15f401e8af5051e057201ed76d00960a2ca2985a50391002e042838b001606f414580e0801702141c5832300c6002c65690cb20821c840268fcb0a7a0402005c08500c600f4026853d0016403c86b81611f3e58bc40c828b215900f637d872115a23584596400b810a041c3e887a50016412c0328fd48017002c17687bc8017080c0058fe3165a00f43908fe1041205847d7962f048a09b4156402d810a35d4281870b0e2e03fc0b0809502a600b4043c043007101ae054872100c649c4286814b0e6e02a4363846b09d603dc00380ab0b26021c389806b0d6a02f405740878152)))) (q (q (ReplayFast.packedGroup 6 0x1c30540238086012c17f804d00a60dfc1a085272bf223cc44a935f11ea22ac96286d90a7a001c03e851310fa220443f93591062215405380230fba1d240948de717520b2c4d797f4814f22540b1860906d600c6b4286bd0061008e31782a3265a270401180cb2e3d01f600385272bf223c497288f3112a1b640c7815b028627ec27f845d0d12180c30780a7022a058c03e8608822b57e4479889511ea22ac96287f30db219340c7853d13220a8c4e08023217609dc2ec81fe821b16f4a59877c80e749c43c0406d80da0af4a9b80fd020d01b60598073021a058432380b3031601b41d88412821b061c0b040738166042c039838902c1042e32380b3037605840c3818b071201b438a953681131b1c2cf400d801a022204fc00d013d0426006812c820f00340f940a5801a0292082c00d0ae503de00680f681f3003407c40c7801a031a081c00d0a1901d600680748203003409e40ff801a041200dc00d003503ee006886681eb00344324005801a0012079c00d06a103c6006849681df003455d40ed801a2132074c00d15f9039e006881c81c700345e940e1801a2daa06fc00d06ed03760068bb481b700344b540d9801a259a06ac00d17e1034e0068cb6819f003468240cd801a14ea064c00d16ad03160068c3a8183003464840bd801a2ffa05cc00d172d02c60068c50815f003439d40ad801a1c0a055c00d0dd902a600686e2812f00343654095801a1b22048c00d0ce5022e006863c810f00343084081801a307203cc00d17c901c60068ad880d700345614061801a2c6202fc00d161501660068b3680af00346524055801a2eb201ec00d19e500de0068c148053001c5e1401980520064010c035004e1ce410b835302b500660068019006e18c435f8029000601540108c9d0a4e30bc45688f526fe07bc01e4037801a0084393804b0df21dcc3a5802900aa0064293932111ea23cc9bf835726be015c05c80432d2e00dc2f087670ee252bc0f482cb063e2ea42de89252de21c6a02bc1f7005300340108057193a1c9c02a8019000e2f6402c800d0042015c0038bd9193a1934393802900322bc40ce92430b3a239c47288df017230bc549937f1012488436386e504ca52bc3a883190b7a1294afa405981fa02e4293805e80af015c02c80430bc1016600680570ee6006402586f90e96193401480f524ee23d41ab96590ece4b14013837f006a0a8c45d932d039a02d497d8bcf114e4c4c28090bc80af0134006805718b600640258ba3004e0dfc3c88b250442350c42b8d190dde00d439c857f000e1b1c0238c0b00d611a40d5819b221d015e00c86bf004e0dfc01a80550a4e24f49d488f50f22001c02b80b9008e28140ca4047801a011a02bc64d0032598449a8acc80ab00340108029003233ac642804b188e2e2c02a961911ea0d5cb2c8ce3006a015c37b804680af00340148021190a311c00c805500962e2c675961911ea0d5cb2c8ce3004e0dfc3c8870f16190156006802919d60084642804b1716195462386e500321e4c31886bf04862c3401b979f17e5011e0058004806f00642bf817c8043003401480370682008402c80b90f2633ac53481f517e500860068037059e0064023802101fa514c05c8ba3044a234c41288950452001cb428054804300340238b25001a011c3a583650446006401b82cf0041011e02380190d7e00dc00a80b903ea135453480fd1599011e01b8015017207d41a081f70c9a03f402b40378ee6011c01b8061068200a46239453023a1222031c0b106610186006834100c2018c00381a701660584032c387007d018e006834103220c741144061801a07d407e8190808f00dc0148064806f003462d4029803200a401b80610c66011c3b989b11ced011e0148061044617441a0803705c6067400c804708d61b1c2a288250519018600685d100520d0401b82e3033a006436185e1164a327c0b14037801a011c2e88029068207d4605803703ed011e006925b00520d0423580471bd61b54ab781d30532283403492a6808f00340238029068217442378365003218cc05c86bb24b60b8c16681ab00c6220c40494af0416099406d86fd187e26c403040638c6639d2030c1ab044618cc16688e711ca1fcc06a8a1880b7496c02740378c9a1dc40318bc88053496c00680292aca327423580470172006401b80071bd601e402f403780b600a401b92cf001a00140f280032aca11ac2868001029608ac2e583770a6a0e2a01bc05b006e4b3a02dc00d2aca31e46178c9d02fe04e41dd40378006145401b81f1001a145400180292aca30bc64e8019008e18c405c86b9115a23d49bf803d838e093a01bc00d0052559464e8019008e18c405c846b086a5de40ce80050daa0ddc14c8a0d06620e2a014d565001a00643938c9d185e1afc01482e303ee554407e819c805307d45ec4019801a00f403080b900323674688804b00862e6401986550ca205f46004019803200a4a04805d2ee617bc98c4029805200da02cc00d00b6321200cc03d00c2119400c403185960c7c36f880926be082c17b8313035e0c4200cc01900b202e400686b906350066006801908d202e435c86d9006237ac5e4804b16962054984403181721b6435c803106c60b34a9e4031801a1b4405c803100b230bc31f84650a624d042374059875e0062018c0190172) (q (ReplayFast.packedGroup 6 0x7e00d804b0012007400c81dd0686001c295401d8ef2002200dc009149e005e3bc8018802b149c3168009002a2d8c9d487792842001c47880192bce13dcae740158c9a0024025945302c61d4c23f80290ef2508436386c1248600641a495c911ca151c6154013800e002428780eb11e203f41a184f72f5e50dcaf3852b165200ca007c0b92cba02f2006c07105460322004c00928a6001c007801500260034afc88f109ee0eac0808013001a003c00480152bf223c427b83ab11e64d7c36c804b0c9a04d400b85bd0b8a173423f801b158e0c7c5d48ca9044e0bba00dc65126322f6a00bc00d0c5a003c009804d00120054afc88f51156012c47884f7075623cc44a8135007623dc3e686d904da19340c7853d0cda5fd41e897291b9e00c44bb897301ae14541f1879b002e4aec3d8923702264a540bd401580260024025800f0c9a003400a8753000e01441d588df2442586461b40158012012c0068af9003623c40e08ac080270b140064009801a0b1400a801d009a0dfc029818f24e20c840269271031e005400e800d001e006c47884f70756094414e862d11ea22ac1e8837f00a60e1425080250aba14bc1e787010026008c088806d02c6002457c4015801e1934006804d003623d447988f126be13dc1d58015008605640038041008a598400f4045955e24d45a64041a79e0ed40058480803f19440b1803317524f3c55a4015801a027400a800717490056006809d06c6042c05f800f0c9a003404e8753002a0d8c5bf810b1689007600e806d003d00ee3268e810bb21cfa018c73f0266265200ec00f001a006c47884f70756007436c88f3112a23d445592c50fe61934316804d031e14f49218991054622ec99689c104ee19c40fd80b70bae07fc85a837b008242c46ad9652803f0034007801b11e213dc1d5801d11e6225447a88ab0c5a0134018803b05c65974445890f1216007c2de88970269007e02282a5054e0b8c36c818f0a7a0124483873f132a0c9c17583e3002e1e6c85187a72bd258dc00f962f1d8d01262eb80df014d011636c864d031e14f444e867101ca16f421981ff216a0dec065403b8062003400d88f109ee0eac00e800702022b1a018c00d001e006c47884f707560074479889526be202447a88ab0c5a013429e834102c600c415382a5000e00ec482890106d220c402289070e7e1e644ca40458b7a4c642a9403b854a0a9c36c8897175239bc18f82cb0bae012408789ab148600ec17c4031801a003c00d88f109ee0eac00e86d90c5a22742de956b1bc50076007801b11e2490447a92c50c9a0034316804d031e004c01886e500da007444e85bd008a5c2458a8ac1263200cc0c1813b08be0ca4599404581be2be485a93df25ad00c60b18043021606cc61b4023962a323408581b28037003c0269619275257e429392711899003e003800d032e003c0258023003601e2011c00f28a6003c02580f1009a01d4006819701da0eac47288df24da008c0188108804722540114031a8ae088ca4a92710161008e01881628037038c459945300e1003e02680750046010c00780c900e2006c45c80451381006e007804d00465c2405e804300e2032400680e3031e5ee404086df032e217c44a804513821ff438288b5061e1fdc99680b50962197c06a801b247a117ca6840458b7a173498c80368083013415186df0c9e0034316818f0a7a22ac0e789c0801f0134011970900a60dfc021800d032e1cac0c7804101b2036c07080ff00d602e418f83ab001e23941bd8759112a45b486091a508be5fd46f382a905560112020c37f001a18b4026818f0a7a193c02082210546490c1b3837b049a0c0c85988e711ca45b401d81a9258a22ac44a86fd04ee07fc338404182c60c7cb7080590082205c46c97f52d0a1ab2020cba9284a017a011c109001a065c316804d068203bc0118041019239ecb48810080830034316965d06c655a40e080e111ca233c45980308047027c05f400d8046003402594530122025c05680af000e021c0769591183e209407386d10c7e14c2006c04d008224cc0064041809a5a44011807d011602ac0568091015e5ee404a8073102607540568041015101ce01180ad015e5ee404a86df258a22ac45d89c1039a16f40ea865f015204142db845f076e1274431881700832ea400380868047013401180730f56028c08a804101ea23c438392410186051c71b810b017d045629380c281eb514c05140c3a4e21e0a051c02300e61eac32687b5044601f43c1814724d61c2203ed271009901ce026802300e6001c03e92712bf223c492092e511e6005429e80c701f620dc3fd87ef0186527c19280f501460d2203ec07300fa00540b14073800e013401180732f1623cc44a935f0f0a1f9c5d497f51cc21e3a065cbe9178a15746fb40a78bb2063c29e82a70cd638d486e856121c501ce29380728133123c257407d809a008c03e95f911e64d7c32680a7013213ec3c78ba90fcd02660268023000e57e447a864d24e20262053c007009a008c03e95f911ea193493880a70133026449a93cd09f9029e026862f0db2008c32686bd09f614bc479889511ea22ac0c78756811f182c27d878080fb149c04792712fba1e04bbf860a8047012cab2804305fe57e447a88f311564d7c01187e50fc61814bdc89c10efa16f4a59877f1752) (ReplayFast.packedGroup 6 0x2400c850f03ee034c06280e90d7218d43a188e5101201ec006805701da02ec03c400b8016003600380650029002e006945300f6007400580190a42153c00880070032143c0fb800f00250046003854f03ee065c00c852110f633bcb4685e918590036003800b03ee065c00e8019002223c427b807b00da0c246c9850f10f5002e00380190a4207dc00688f326be225400586e5002e1e0c07d804b004e1f8c1bd96f90c1610546198ca906565fd200bc007001607dc00c8521001a23c492088f526fe01b413d839d000e000c14085bd03ee01ec00e801700365ff431993f50f55007600380208017001c0fb87090032148400688f526fe000c0f7822900f6071c0b183490c66002a008c0192bda004200dc00901321ee200bc2f1001100560038469007e024c03181608027006428c80eb090623c2008c00703ee00640758c4d11322d72007c0511b6203b2006c009115a0024a6387088013001c12c80070452001c0488009001a039c05686bb001e02bc36f863300224a9c009802d0ec20c042d784c50bbe0694954839d0492161c04a937f0b825cba008c0ad015e1b5402e8011012d004e02e80970daa02bcab78bcd011612b405440118ade1b7c35d83190e620b3c0088825070e056c0a18a82802322549ad845d2fa5003e003819e801b07d4004c00703ee003405480af010e0b2c0738091015a0c7c36f800f039a0c44409937f001252ba007c007010e02bc056831f001e03b402580ab0596186404a81e90dbe0244a3785bd295e4dfc46a8c7c801f001c05780ad0dbe021c18f82cb012202ec3f488070b7a1704406809504920734188400d81ce003400780af0122021c05680bb100e20345d4400d801a022cab280ec801f001c0fb400d800e02bc37580870d860b2c2b7872f08be1a5c40b8ba903ee02b2005c6bb049d00262de85c129660252003c0070022002c0048031011500260058011010e002400680fd012100360058011004602a422f872f001a1b0c2b780090356003c04b804b015e02ac6ee889b2b7e1fe404a8891117652bc0e682fc801f0034008800b004602a422f86c30ade003c16d80ae801f0d8411182cd113d00360058011003e039a005c06d001e007c005801d0032143c006801300660a8c1b380148027006c03680110016003c003801f002e007400c800d2cd2143c18488e706ae004c004873902c60b2cb2c87c300b2017c32f8b031009006e006800b2cd2006a006c00f0022001c00f8017003a0064287806d0016193c0098009001a01c401b92cb0b7e0204377865f28bd005e35f86c1006d002e0048017002201b4009806b000e007c05280552bce032406d8009001e1b1c28783092dda079c2de85bf013a037401586ef00de52cc0054015a2fe0dfc8e4400f8012005402d800e8037004c036801100d61654074400f802618b40088007001d005600a802706fe00d400487790032004c0368011000e559405c8061017a0a8cb348127007a0ebc066401580da0044003956500c20d9c05e40138012004c00a8779008d005692d800909c21bc4014883514da108c00486f109c200a441a806d0096004400380ed002600546ed801b06fe0b1c54d85a5100a189433397ec8053012c0098320803701b40258011000e03b400983210d9d005600e800909c20cec1bd8723070a006c00a94b30281006e09b8a6c802b006420f83388027004c025806d0022001c076818f00320e1c0c5818700121b1c6ed84e108d216f4242839d05aa26fc2f8803300ae083c92d803c8027012c0368011000e03b40c780190702002402780f9019a472a007c00f0181004603680310022006c009864d14ae23c400384f7002a21ec01484370ea62b2a014c01b14ae23c427b801300620044003887b086e2f5a008c03b002601b430280110036002c290864d000e023c01a80288077004401d40298a7a0012008c0112ece0044009802900861812014c0110096004c3f187e50036295c47a88ab258a2704b89810c8023004c92d80110c5618bc2e184650c09004692d801b14ae23d44558029002619340228433009219bc14e805300221814a2980b30c8e05e4026840f1c1216e413482310efa16ac4c1401180a6193400d8a5711ea22ac024866f008a496c020848b11e249041ab80290a42004c004823f011e270415480110efa178c2f387608023088ca6b88d124520e4cb528845109610043f68011028a2a0c0ed40538c9a006c52b88f50092011492d80410916004ca59877d0ae2535c026860504464fdc1c996a5108a10043f2814524d50136a2987e316421f92024d25b0052004c00485bd29661df42df811f0b85011600d80290a42002410885988083004c92d87808077013c0044029805200c4004833500361484009864d0c0a023c1bd80268063016c004402980121114a0c40138026008e42c80088027004c00d8a5711e249044ea87cd0a4e19340118147005205fc03681770a0a13ecbfe80d08047005400980230fcd00a629e80468047001c00a80130036295c479872d00121e3c3c2845f1bba0d0c257401b802e002200ac009002e009c01a804b0e72002400a84e1100a03cc16e808d0111005629e80668027005400e80190a1e23840a1826d00fe004a00ac0150dc2006a00fc3430011005600a86e50037007c00d809d006a00243bc80a1008d))) (q (ReplayFast.packedGroup 3 0x36003800b06f600fa005c0090016003400780852ade0332007c00700060e2c0038333001207dc002829900d233ec1f982d8801b001c00481f7001e0032008c00703ee02fc35c800900322f54ae48bd6801b002c00480cd0206001c001800d0715003e1c381e30009002e003800300160e2c00494cf0106001c001800b0716001c006c155045d002e003800903ee0e1c006800b0532177c09f8e21031a0a0a006d5b50049002e1c380050013496c00e800703ee000c004945304ae02cc11681f9050208dcbb095208013002c0068007001207dc05880c1019e0bec030400d8012006428d800f00ee0034076400f800e) (q (ReplayFast.packedGroup 2 0x1c0fb800900160e040028299001e003400181d902b6033468d800101ee052c083840b0502026cbe380df075210fca9d9518801f001c00c800901f200340fb800f002600e40768051026a040401784c71b0e031c96780108027004c00c800901f2002c1c090d70b024752009c007038d003e00583812885) (ReplayFast.packedGroup 0 0x7033e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39000 : (runProg 6 (evenMask 217) (s39000,get4 s39000 0) p39000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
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
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h31 h64 h74 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u106 (R u102 (R u78 Z2392 78) 102) 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u101 := (R u117 (R u103 (R u102 Z1900 102) 103) 117)
  have good : Claims4 f s39000 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3547,Z7191,(R u1 Z4 1)⟩,⟨(R u4 Z986 4),Z4590,(R Z7827 u110 110),(R u4 Z986 4)⟩,⟨(R (R Z1893 u38 38) u39 39),Z5397,(R (R Z1893 u38 38) u39 39),(R (R Z1893 u38 38) u39 39)⟩,⟨(R u53 Z2722 53),Z6338,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3747,(R Z7334 u31 31),(R u68 Z171 68)⟩,⟨Z1161,Z4705,Z1161,Z1161⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),Z5556,(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨Z2904,Z6630,Z2904,Z2904⟩⟩,⟨⟨(R Z436 u74 74),Z4125,(R Z7483 u110 110),(R Z436 u74 74)⟩,⟨(R (R Z1335 u74 74) u94 94),Z5158,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2320,Z5834,Z2320,Z2320⟩,⟨Z3072,Z6904,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z765 15),Z4286,(R Z7649 u94 94),(R u15 Z765 15)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5278,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2576,(R Z6062 u94 94),Z2576,Z2576⟩,⟨Z3319,(R Z7042 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3589,Z7220,(R u65 Z23 65)⟩,⟨(R u53 Z1027 53),Z4622,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2013 103),Z5413,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2745 117),(R Z6410 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,Z3792,Z7408,Z228⟩,⟨Z1185,Z4724,Z1185,Z1185⟩,⟨Z2217,Z5573,Z2217,Z2217⟩,⟨(R u121 Z2934 121),Z6719,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4166,Z7516,(R u4 Z548 4)⟩,⟨Z1403,Z5175,Z1403,Z1403⟩,⟨(R u15 Z2411 15),Z5850,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R u128 Z3095 128),Z6929,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4312,(R (R Z7688 u31 31) u94 94),(R u65 Z854 65)⟩,⟨(R Z1736 u42 42),Z5296,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2635,(R (R Z6129 u74 74) u94 94),Z2635,Z2635⟩,⟨Z3359,(R Z7080 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3641,Z7245,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1078,Z4652,Z1078,Z1078⟩,⟨(R Z2055 u39 39),(R Z5475 u91 91),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2786 117),Z6486,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3835,(R Z7434 u94 94),(R Z328 u79 79)⟩,⟨(R u96 Z1223 96),Z5071,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2240,Z5792,Z2240,Z2240⟩,⟨(R u57 Z2953 57),(R Z6784 u31 31),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z595 u74 74),(R Z4194 u91 91),Z7573,(R Z595 u74 74)⟩,⟨Z1447,Z5191,Z1447,Z1447⟩,⟨Z2456,Z5866,Z2456,Z2456⟩,⟨Z3178,(R Z6973 u31 31),Z3178,Z3178⟩⟩,⟨⟨Z908,(R Z4354 u91 91),Z7730,Z908⟩,⟨(R Z1790 u39 39),Z5312,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2668,(R Z6198 u31 31),Z2668,Z2668⟩,⟨Z3422,(R (R Z7114 u74 74) u110 110),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3722,Z7276,(R u4 Z154 4)⟩,⟨(R Z1123 u94 94),Z4679,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2097 57),(R Z5496 u91 91),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2845 117),(R Z6546 u94 94),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3874,(R (R Z7457 u31 31) u110 110),(R u68 Z371 68)⟩,⟨(R Z1282 u91 91),(R Z5095 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2271 106),Z5816,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3010 57),Z6826,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110),Z4244,Z7616,(R (R (R u78 (R Z704 u74 74) 78) u94 94) u110 110)⟩,⟨Z1505,(R Z5216 u91 91),Z1505,Z1505⟩,⟨(R u128 Z2488 128),Z5986,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨(R u128 Z3246 128),(R Z7004 u31 31),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z942,Z4396,(R Z7776 u31 31),Z942⟩,⟨(R u4 Z1834 4),Z5337,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2693,Z6284,Z2693,Z2693⟩,⟨Z3493,(R Z7149 u74 74),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3566,Z7196,(R u1 Z9 1)⟩,⟨(R u68 Z999 68),Z4598,(R Z7837 u110 110),(R u68 Z999 68)⟩,⟨(R u102 Z1969 102),Z5401,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2728 53),Z6354,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z175,Z3759,(R (R Z7353 u31 31) u94 94),Z175⟩,⟨Z1169,Z4709,Z1169,Z1169⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),Z5561,(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨(R u57 Z2917 57),Z6656,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4130 u91 91),Z7498,(R (R Z465 u14 14) u42 42)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5163,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨(R (R Z2345 u101 101) u110 110),Z5838,(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨(R u128 Z3083 128),(R Z6908 u31 31),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u78 Z797 78),Z4296,(R (R Z7656 u31 31) u110 110),(R u78 Z797 78)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5284,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2598,Z6078,Z2598,Z2598⟩,⟨Z3327,(R Z7050 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,(R Z7228 u94 94),(R u65 Z28 65)⟩,⟨(R u53 Z1043 53),Z4630,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5417,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2753,(R Z6434 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3797,Z7415,(R (R Z254 u14 14) u38 38)⟩,⟨Z1195,Z4728,Z1195,Z1195⟩,⟨Z2223,Z5578,Z2223,Z2223⟩,⟨(R u121 Z2938 121),Z6725,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4174,(R Z7525 u94 94),(R u4 Z557 4)⟩,⟨(R Z1415 u32 32),Z5179,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u15 Z2420 15),Z5854,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3102,(R Z6937 u31 31),Z3102,Z3102⟩⟩,⟨⟨Z875,(R Z4336 u91 91),(R Z7695 u94 94),Z875⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5300,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2647,(R Z6146 u74 74),Z2647,Z2647⟩,⟨Z3376,(R (R Z7086 u31 31) u74 74),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3647,(R (R Z7253 u94 94) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1090,Z4661,Z1090,Z1090⟩,⟨(R u103 (R u102 Z2059 102) 103),(R Z5482 u91 91),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2806,Z6506,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z340 4),Z3841,Z7439,(R u4 Z340 4)⟩,⟨Z1235,Z5079,Z1235,Z1235⟩,⟨Z2249,Z5798,Z2249,Z2249⟩,⟨(R u121 Z2976 121),Z6795,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4221,(R Z7579 u31 31),(R u78 Z631 78)⟩,⟨(R Z1471 u31 31),Z5200,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2463,Z5870,Z2463,Z2463⟩,⟨(R Z3182 u64 64),Z6979,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z915,(R Z4359 u91 91),(R (R (R Z7737 u31 31) u94 94) u110 110),Z915⟩,⟨(R u103 Z1802 103),(R Z5320 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2673,(R Z6218 u110 110),Z2673,Z2673⟩,⟨Z3462,(R Z7122 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3727,Z7285,(R u4 Z158 4)⟩,⟨(R Z1127 u94 94),Z4686,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5502 u91 91),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z2859,(R Z6560 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z378 68),Z3878,Z7465,(R u68 Z378 68)⟩,⟨Z1293,(R Z5100 u91 91),Z1293,Z1293⟩,⟨(R u106 Z2281 106),Z5821,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z3014 57),(R Z6843 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4250,Z7625,(R u15 Z710 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5220 u91 91),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u128 Z2499 128),Z6002,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨(R u128 Z3296 128),Z7013,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R Z964 u91 91),Z4402,(R Z7784 u31 31),(R Z964 u91 91)⟩,⟨(R u68 Z1848 68),Z5383,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2703,Z6302,Z2703,Z2703⟩,⟨Z3501,(R (R Z7167 u74 74) u110 110),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,Z7200,(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),Z4606,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z5405,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨(R u53 Z2735 53),(R Z6366 u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3775,(R Z7367 u31 31),(R u1 Z186 1)⟩,⟨Z1176,Z4713,Z1176,Z1176⟩,⟨Z2196,Z5565,Z2196,Z2196⟩,⟨(R u57 Z2922 57),Z6666,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4153,(R Z7503 u31 31),(R u15 Z500 15)⟩,⟨(R Z1363 u31 31),Z5167,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R (R Z2370 u14 14) u38 38) u42 42),Z5842,(R (R (R Z2370 u14 14) u38 38) u42 42),(R (R (R Z2370 u14 14) u38 38) u42 42)⟩,⟨Z3087,Z6912,Z3087,Z3087⟩⟩,⟨⟨Z811,Z4302,Z7668,Z811⟩,⟨(R u1 Z1668 1),Z5288,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2607,Z6094,Z2607,Z2607⟩,⟨Z3337,(R Z7069 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3603,Z7232,(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),Z4636,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z5425 u91 91),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u53 Z2758 53),(R Z6453 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3806,Z7423,(R u102 (R u78 Z269 78) 102)⟩,⟨(R Z1208 u32 32),(R Z5058 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2230,Z5582,Z2230,Z2230⟩,⟨(R u121 Z2943 121),(R (R Z6739 u31 31) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4180,(R Z7536 u31 31),(R u4 Z564 4)⟩,⟨(R u96 Z1431 96),Z5183,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u103 Z2435 103),Z5858,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6942 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z888,(R Z4343 u91 91),Z7709,Z888⟩,⟨(R u102 Z1750 102),Z5304,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2659,(R Z6162 u74 74),Z2659,Z2659⟩,⟨Z3385,(R Z7093 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3690,(R Z7260 u31 31),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1100,Z4666,Z1100,Z1100⟩,⟨(R u103 Z2066 103),(R Z5487 u91 91),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2817 53),Z6524,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3860,(R Z7447 u94 94),(R u4 Z347 4)⟩,⟨(R u57 Z1250 57),Z5083,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2261,Z5804,Z2261,Z2261⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6803,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4226,(R (R Z7593 u94 94) u110 110),(R u78 Z635 78)⟩,⟨Z1485,Z5204,Z1485,Z1485⟩,⟨Z2472,Z5954,Z2472,Z2472⟩,⟨(R Z3232 u64 64),Z6990,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z924,(R Z4363 u91 91),(R Z7754 u94 94),Z924⟩,⟨Z1815,(R Z5325 u91 91),Z1815,Z1815⟩,⟨Z2679,Z6234,Z2679,Z2679⟩,⟨Z3470,(R (R Z7131 u74 74) u94 94),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3733,Z7295,(R u68 Z163 68)⟩,⟨(R Z1151 u31 31),Z4691,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u121 Z2121 121),(R Z5506 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2883 u64 64),(R Z6578 u31 31),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3882,Z7472,(R u1 Z389 1)⟩,⟨Z1302,Z5108,Z1302,Z1302⟩,⟨Z2295,Z5826,Z2295,Z2295⟩,⟨(R u121 Z3028 121),(R Z6884 u74 74),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4256 u91 91),Z7640,(R u15 Z718 15)⟩,⟨(R u96 Z1583 96),Z5228,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6030 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R u128 (R u96 Z3303 96) 128),Z7025,(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨(R Z969 u91 91),Z4408,(R Z7789 u31 31),(R Z969 u91 91)⟩,⟨(R u68 Z1857 68),Z5389,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2707,(R Z6314 u31 31),Z2707,Z2707⟩,⟨Z3527,Z7176,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,Z7209,(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),Z4614,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2009 103),Z5409,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2739 117),Z6394,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3784,Z7399,(R u65 Z212 65)⟩,⟨Z1180,Z4717,Z1180,Z1180⟩,⟨Z2212,Z5569,Z2212,Z2212⟩,⟨(R u121 Z2930 121),(R Z6694 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4162,Z7510,(R Z543 u91 91)⟩,⟨Z1394,Z5171,Z1394,Z1394⟩,⟨Z2404,Z5846,Z2404,Z2404⟩,⟨(R u128 Z3091 128),Z6917,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4307,(R Z7678 u110 110),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z5292,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R Z6114 u74 74),Z2611,Z2611⟩,⟨Z3352,(R (R Z7073 u31 31) u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3633,Z7236,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z4644,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2051 u38 38) u39 39),(R Z5429 u91 91),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6466,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u15 Z295 15),Z3828,Z7429,(R u15 Z295 15)⟩,⟨(R u96 Z1216 96),Z5066,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2236,Z5586,Z2236,Z2236⟩,⟨(R u57 Z2947 57),Z6753,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4184,Z7558,(R u68 Z581 68)⟩,⟨Z1436,Z5187,Z1436,Z1436⟩,⟨(R u103 Z2444 103),Z5862,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6956,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z899,(R Z4347 u91 91),Z7724,Z899⟩,⟨Z1773,Z5308,Z1773,Z1773⟩,⟨Z2663,Z6190,Z2663,Z2663⟩,⟨Z3415,(R Z7107 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3696,Z7269,(R u4 Z145 4)⟩,⟨Z1114,Z4671,Z1114,Z1114⟩,⟨(R u102 Z2071 102),(R Z5492 u91 91),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z6537 u94 94),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3864,(R Z7453 u31 31),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),Z5087,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2267,Z5812,Z2267,Z2267⟩,⟨(R u57 Z3000 57),(R Z6819 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z4236,(R (R Z7601 u31 31) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R Z1496 u94 94),(R Z5208 u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2479 u64 64),Z5970,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R Z3237 u31 31),(R Z6998 u94 94),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨Z935,Z4388,(R Z7761 u94 94),Z935⟩,⟨(R u4 Z1827 4),Z5333,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2684,Z6266,Z2684,Z2684⟩,⟨Z3486,(R (R Z7139 u31 31) u74 74),Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,Z7304,(R u68 Z167 68)⟩,⟨(R Z1155 u31 31),Z4696,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u121 Z2128 121),Z5552,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2896 128),(R Z6589 u31 31),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u65 Z427 65),Z3886,Z7477,(R u65 Z427 65)⟩,⟨Z1312,Z5112,Z1312,Z1312⟩,⟨Z2313,Z5830,Z2313,Z2313⟩,⟨(R Z3050 u91 91),(R Z6895 u74 74),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z4278,(R Z7645 u94 94),(R (R u15 Z729 15) u31 31)⟩,⟨(R u96 Z1638 96),Z5232,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6050,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z7032 u110 110),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u4 Z978 4),Z4416,Z7801,(R u4 Z978 4)⟩,⟨(R u68 Z1863 68),Z5393,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2716,Z6328,Z2716,Z2716⟩,⟨Z3539,Z7185,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3548,(R Z7192 u94 94),(R u1 Z5 1)⟩,⟨(R u4 Z987 4),Z4592,(R Z7828 u110 110),(R u4 Z987 4)⟩,⟨(R u102 Z1962 102),Z5398,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u53 Z2724 53),Z6340,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3749,Z7340,(R u68 Z172 68)⟩,⟨Z1163,Z4706,Z1163,Z1163⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z5557,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨(R u128 Z2905 128),(R Z6638 u110 110),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R Z461 u14 14),Z4126,(R Z7484 u110 110),(R Z461 u14 14)⟩,⟨(R Z1336 u94 94),Z5159,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2321,Z5835,Z2321,Z2321⟩,⟨(R Z3073 u64 64),Z6905,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z767 15),Z4290,(R Z7650 u94 94),(R u15 Z767 15)⟩,⟨(R u96 Z1649 96),Z5281,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2581,(R Z6066 u31 31),Z2581,Z2581⟩,⟨Z3323,(R (R Z7043 u74 74) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3591,Z7221,(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),Z4624,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2021 103),Z5414,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2748 117),(R Z6414 u31 31),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3793,Z7409,(R Z249 u14 14)⟩,⟨Z1186,Z4725,Z1186,Z1186⟩,⟨Z2220,Z5575,Z2220,Z2220⟩,⟨(R u121 Z2935 121),Z6720,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4167,(R Z7518 u110 110),(R u4 Z551 4)⟩,⟨Z1404,Z5176,Z1404,Z1404⟩,⟨Z2413,Z5851,Z2413,Z2413⟩,⟨(R u128 Z3096 128),Z6934,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z859,(R Z4314 u91 91),(R Z7691 u94 94),Z859⟩,⟨(R (R Z1737 u38 38) u42 42),Z5297,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2639,(R (R Z6130 u74 74) u94 94),Z2639,Z2639⟩,⟨Z3372,(R Z7083 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3642,Z7246,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1081,Z4654,Z1081,Z1081⟩,⟨(R Z2056 u38 38),(R Z5477 u91 91),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z6493 u94 94),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨Z334,Z3837,(R Z7435 u31 31),Z334⟩,⟨(R u96 Z1226 96),Z5072,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2241,Z5793,Z2241,Z2241⟩,⟨(R u57 Z2955 57),Z6787,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z599,Z4198,Z7575,Z599⟩,⟨Z1453,Z5192,Z1453,Z1453⟩,⟨Z2458,Z5867,Z2458,Z2458⟩,⟨(R Z3179 u64 64),Z6976,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z911,(R Z4355 u91 91),(R (R Z7734 u31 31) u94 94),Z911⟩,⟨(R Z1791 u39 39),(R Z5313 u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2669,Z6206,Z2669,Z2669⟩,⟨Z3424,(R Z7115 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3724,Z7280,(R u4 Z155 4)⟩,⟨(R Z1124 u94 94),Z4680,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2099 57),(R Z5497 u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6549 u94 94),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3875,(R Z7458 u31 31),(R u68 Z372 68)⟩,⟨Z1288,(R Z5096 u91 91),Z1288,Z1288⟩,⟨(R u106 Z2272 106),Z5818,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3011 57),Z6827,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4246,Z7620,(R u15 Z706 15)⟩,⟨Z1507,(R Z5217 u91 91),Z1507,Z1507⟩,⟨(R u128 Z2490 128),(R Z5989 u94 94),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨(R u128 Z3247 128),(R (R Z7005 u31 31) u110 110),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z944,Z4398,(R Z7779 u31 31),Z944⟩,⟨(R u4 Z1836 4),Z5338,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2694,Z6286,Z2694,Z2694⟩,⟨Z3495,(R Z7160 u74 74),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3568,Z7197,(R u1 Z10 1)⟩,⟨(R u68 Z1002 68),Z4600,(R Z7838 u110 110),(R u68 Z1002 68)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z5402,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨(R u53 Z2729 53),Z6358,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3761,(R Z7359 u94 94),(R u1 Z176 1)⟩,⟨Z1172,Z4710,Z1172,Z1172⟩,⟨Z2189,Z5562,Z2189,Z2189⟩,⟨(R u57 Z2918 57),(R Z6658 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4133,Z7499,(R (R Z466 u14 14) u42 42)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5164,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R Z2346 u101 101) u110 110),Z5839,(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,⟨(R u128 Z3084 128),Z6909,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4298,(R Z7657 u31 31),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5285,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2600,(R Z6086 u110 110),Z2600,Z2600⟩,⟨Z3331,(R Z7051 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R Z7229 u31 31),(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),Z4632,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 (R Z2025 u101 101) 103),(R Z5422 u91 91),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R u53 Z2754 53),Z6440,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3799,Z7417,(R u78 Z262 78)⟩,⟨Z1198,Z4730,Z1198,Z1198⟩,⟨Z2224,Z5579,Z2224,Z2224⟩,⟨(R u121 Z2940 121),(R Z6734 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4175,(R Z7526 u94 94),(R u4 Z560 4)⟩,⟨(R Z1417 u32 32),Z5180,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2428,Z5855,Z2428,Z2428⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6938,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z882,(R Z4338 u91 91),(R Z7699 u31 31),Z882⟩,⟨(R u102 Z1744 102),Z5301,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2648,(R Z6148 u74 74),Z2648,Z2648⟩,⟨Z3380,(R Z7087 u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3649,(R Z7254 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1093,Z4662,Z1093,Z1093⟩,⟨(R u103 (R u102 Z2060 102) 103),(R Z5484 u91 91),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨(R u53 Z2807 53),Z6510,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3854,Z7441,(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),Z5080,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2250,Z5799,Z2250,Z2250⟩,⟨(R u121 Z2977 121),Z6798,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4222,Z7585,(R u78 Z632 78)⟩,⟨Z1472,Z5201,Z1472,Z1472⟩,⟨Z2465,Z5871,Z2465,Z2465⟩,⟨Z3183,Z6980,Z3183,Z3183⟩⟩,⟨⟨Z916,(R Z4360 u91 91),(R (R Z7738 u31 31) u94 94),Z916⟩,⟨(R u103 Z1803 103),(R Z5321 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2674,Z6222,Z2674,Z2674⟩,⟨Z3463,(R Z7125 u74 74),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,(R Z7287 u110 110),(R u68 Z160 68)⟩,⟨(R Z1128 u94 94),Z4688,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5503 u91 91),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2878,(R Z6561 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z379 68),Z3879,Z7466,(R u68 Z379 68)⟩,⟨Z1299,(R Z5101 u91 91),Z1299,Z1299⟩,⟨(R u106 Z2282 106),Z5822,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3015 57),(R Z6845 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4251,(R Z7628 u110 110),(R u15 Z712 15)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5221 u91 91),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u128 Z2500 128),(R Z6014 u110 110),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7014,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨Z966,Z4403,(R Z7785 u31 31),Z966⟩,⟨(R u68 Z1851 68),Z5386,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2704,Z6306,Z2704,Z2704⟩,⟨Z3503,(R (R Z7168 u74 74) u110 110),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3577,Z7204,(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),Z4608,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),Z5406,(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨(R u53 Z2736 53),Z6374,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3776,(R Z7368 u31 31),(R u65 Z202 65)⟩,⟨Z1177,Z4714,Z1177,Z1177⟩,⟨Z2198,Z5566,Z2198,Z2198⟩,⟨(R u57 Z2927 57),Z6680,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4156,Z7507,(R u15 Z512 15)⟩,⟨(R Z1364 u31 31),Z5168,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R (R Z2374 u14 14) u38 38) u42 42),Z5843,(R (R (R Z2374 u14 14) u38 38) u42 42),(R (R (R Z2374 u14 14) u38 38) u42 42)⟩,⟨Z3088,(R Z6913 u110 110),Z3088,Z3088⟩⟩,⟨⟨(R u1 Z814 1),Z4303,Z7673,(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z5289,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2608,(R Z6102 u74 74),Z2608,Z2608⟩,⟨Z3339,(R Z7070 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,Z7233,(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),Z4640,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,(R Z5426 u91 91),Z2030,Z2030⟩,⟨(R u53 Z2760 53),(R Z6454 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u102 (R u78 Z274 78) 102),Z3823,(R Z7424 u94 94),(R u102 (R u78 Z274 78) 102)⟩,⟨(R u96 Z1210 96),Z5059,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2232,Z5583,Z2232,Z2232⟩,⟨(R u121 Z2944 121),Z6750,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4181,(R Z7537 u31 31),(R u4 Z566 4)⟩,⟨(R u96 Z1432 96),Z5184,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u103 Z2438 103),Z5859,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6943,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z892,(R Z4344 u91 91),Z7712,Z892⟩,⟨(R u106 Z1752 106),Z5305,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2660,Z6174,Z2660,Z2660⟩,⟨Z3388,(R (R Z7098 u31 31) u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3691,(R (R Z7261 u31 31) u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1101,Z4668,Z1101,Z1101⟩,⟨(R u102 Z2067 102),(R Z5488 u91 91),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u53 Z2819 53),Z6526,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3861,(R Z7448 u94 94),(R u4 Z351 4)⟩,⟨(R u57 Z1251 57),Z5084,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2264 u42 42),Z5805,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2981 121),(R Z6809 u31 31),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4228,(R Z7594 u94 94),(R Z651 u79 79)⟩,⟨Z1487,Z5205,Z1487,Z1487⟩,⟨(R Z2475 u64 64),(R Z5958 u74 74),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z6992 u31 31) u94 94),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z926,(R Z4364 u91 91),(R (R Z7755 u94 94) u110 110),Z926⟩,⟨Z1818,(R Z5326 u91 91),Z1818,Z1818⟩,⟨Z2680,Z6246,Z2680,Z2680⟩,⟨Z3471,(R (R Z7132 u74 74) u94 94),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3735,Z7296,(R u68 Z164 68)⟩,⟨Z1152,Z4692,Z1152,Z1152⟩,⟨(R u121 Z2123 121),(R Z5507 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2884 u64 64),(R Z6580 u31 31),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z3883,Z7474,(R u1 Z392 1)⟩,⟨Z1305,Z5109,Z1305,Z1305⟩,⟨Z2299,Z5827,Z2299,Z2299⟩,⟨(R u121 Z3036 121),(R Z6886 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u15 Z720 15),Z4257,Z7641,(R u15 Z720 15)⟩,⟨(R u96 Z1588 96),Z5229,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6034,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7028,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z970,Z4410,(R (R Z7791 u31 31) u110 110),Z970⟩,⟨(R u68 Z1859 68),Z5390,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2713,(R Z6316 u31 31),Z2713,Z2713⟩,⟨Z3531,Z7177,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3583,Z7212,(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),Z4616,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2010 103),Z5410,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2741 117),Z6402,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3786,Z7400,(R u65 Z213 65)⟩,⟨Z1181,Z4718,Z1181,Z1181⟩,⟨Z2214,Z5570,Z2214,Z2214⟩,⟨(R u121 Z2931 121),Z6702,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4163,(R Z7512 u94 94),(R (R Z544 u79 79) u91 91)⟩,⟨Z1396,Z5172,Z1396,Z1396⟩,⟨(R u15 Z2405 15),Z5847,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3092,Z6921,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z845 65),Z4309,Z7679,(R u65 Z845 65)⟩,⟨(R Z1706 u101 101),Z5293,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2613,(R Z6118 u74 74),Z2613,Z2613⟩,⟨Z3353,(R Z7074 u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3635,(R Z7238 u94 94),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),Z4646,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2052 u38 38) u39 39),(R Z5430 u91 91),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u117 Z2783 117),Z6470,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z304 u39 39),Z3829,(R Z7430 u110 110),(R Z304 u39 39)⟩,⟨(R u96 Z1217 96),Z5067,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2237,Z5789,Z2237,Z2237⟩,⟨(R u57 Z2948 57),(R Z6755 u31 31),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4186,(R Z7562 u110 110),(R u68 Z589 68)⟩,⟨(R u96 Z1438 96),Z5188,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2450 u79 79),Z5863,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3158,(R Z6962 u31 31),Z3158,Z3158⟩⟩,⟨⟨Z901,(R Z4348 u91 91),Z7725,Z901⟩,⟨(R Z1787 u39 39),Z5309,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2665,(R Z6193 u94 94),Z2665,Z2665⟩,⟨Z3417,(R (R Z7108 u74 74) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3716,Z7272,(R u4 Z146 4)⟩,⟨Z1115,Z4672,Z1115,Z1115⟩,⟨(R u102 Z2072 102),(R Z5493 u91 91),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u117 Z2836 117),(R Z6541 u94 94),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3866,(R Z7454 u31 31),(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),(R Z5088 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2268 u42 42),Z5813,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3001 57),Z6823,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110),Z4238,(R Z7602 u31 31),(R (R (R u78 (R Z701 u74 74) 78) u94 94) u110 110)⟩,⟨(R Z1497 u94 94),(R Z5213 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2485,Z5974,Z2485,Z2485⟩,⟨(R u128 Z3243 128),(R Z7001 u31 31),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z938,Z4391,(R (R Z7763 u94 94) u110 110),Z938⟩,⟨(R u4 Z1828 4),Z5334,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2689,Z6270,Z2689,Z2689⟩,⟨Z3488,(R (R (R Z7141 u31 31) u74 74) u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3743,(R Z7322 u94 94),(R u68 Z168 68)⟩,⟨Z1156,Z4700,Z1156,Z1156⟩,⟨(R u106 Z2164 106),Z5553,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u128 Z2900 128),(R Z6590 u31 31),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u65 Z428 65),Z3938,(R Z7479 u110 110),(R u65 Z428 65)⟩,⟨Z1313,Z5113,Z1313,Z1313⟩,⟨Z2316,Z5831,Z2316,Z2316⟩,⟨Z3052,(R Z6898 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4282,(R Z7646 u94 94),(R (R u15 Z730 15) u31 31)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5233,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6054,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R u128 (R u96 Z3310 96) 128),Z7034,(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u4 Z980 4),Z4418,Z7818,(R u4 Z980 4)⟩,⟨(R u68 Z1864 68),Z5394,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2717,Z6330,Z2717,Z2717⟩,⟨Z3540,Z7188,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R Z7193 u31 31),(R u1 Z7 1)⟩,⟨(R u4 Z989 4),Z4594,(R Z7833 u110 110),(R u4 Z989 4)⟩,⟨(R u102 Z1963 102),Z5399,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2725 53),Z6342,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3756,(R Z7344 u31 31),(R u68 Z173 68)⟩,⟨Z1165,Z4707,Z1165,Z1165⟩,⟨(R u106 (R Z2186 u74 74) 106),Z5559,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨Z2908,Z6642,Z2908,Z2908⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4127,Z7486,(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5161,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2334,Z5836,Z2334,Z2334⟩,⟨(R Z3074 u64 64),Z6906,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4292,(R Z7654 u31 31),(R (R Z784 u14 14) u32 32)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5282,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2582,(R Z6068 u31 31),Z2582,Z2582⟩,⟨Z3325,(R (R Z7044 u31 31) u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,Z7224,(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),Z4626,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2022 103),Z5415,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2750 117),Z6422,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3794,Z7411,(R (R Z250 u14 14) u38 38)⟩,⟨Z1189,Z4726,Z1189,Z1189⟩,⟨Z2221,Z5576,Z2221,Z2221⟩,⟨(R u121 Z2936 121),(R Z6721 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4168,Z7519,(R u4 Z554 4)⟩,⟨Z1409,Z5177,Z1409,Z1409⟩,⟨(R u15 Z2414 15),Z5852,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨(R u128 Z3097 128),Z6935,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨Z864,(R Z4316 u91 91),(R (R Z7693 u94 94) u110 110),Z864⟩,⟨(R (R Z1738 u38 38) u42 42),Z5298,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2645,(R (R Z6134 u31 31) u74 74),Z2645,Z2645⟩,⟨Z3373,(R Z7084 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R (R Z7248 u31 31) u94 94),Z88⟩,⟨Z1087,Z4656,Z1087,Z1087⟩,⟨(R u103 (R u102 Z2057 102) 103),(R Z5478 u91 91),(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u117 Z2788 117),(R Z6494 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3839,Z7436,(R u4 Z335 4)⟩,⟨(R u96 Z1228 96),(R Z5073 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2242,Z5794,Z2242,Z2242⟩,⟨(R u121 Z2974 121),Z6790,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z613 15),Z4218,Z7576,(R u15 Z613 15)⟩,⟨(R Z1469 u31 31),(R Z5193 u91 91),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2459,Z5868,Z2459,Z2459⟩,⟨(R Z3180 u64 64),Z6977,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z913,(R Z4356 u91 91),(R (R Z7735 u31 31) u94 94),Z913⟩,⟨(R u103 Z1792 103),(R Z5318 u91 91),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨Z2671,Z6210,Z2671,Z2671⟩,⟨Z3425,(R Z7116 u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3725,Z7281,(R u4 Z156 4)⟩,⟨Z1125,Z4682,Z1125,Z1125⟩,⟨(R u57 Z2100 57),(R Z5498 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2847 117),(R (R Z6553 u94 94) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3876,(R Z7459 u31 31),(R u68 Z373 68)⟩,⟨Z1289,(R Z5098 u91 91),Z1289,Z1289⟩,⟨(R u106 Z2279 106),Z5819,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z3012 57),Z6831,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4248,Z7621,(R u15 Z707 15)⟩,⟨Z1509,(R Z5218 u91 91),Z1509,Z1509⟩,⟨(R u128 Z2497 128),(R Z5990 u94 94),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3263,(R Z7006 u31 31),Z3263,Z3263⟩⟩,⟨⟨Z947,Z4400,(R Z7782 u31 31),Z947⟩,⟨(R u4 Z1837 4),Z5339,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2699,Z6294,Z2699,Z2699⟩,⟨Z3498,(R Z7161 u74 74),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R Z7198 u110 110),(R u1 Z11 1)⟩,⟨(R u68 Z1004 68),Z4602,(R Z7843 u110 110),(R u68 Z1004 68)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z5403,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨(R u53 Z2731 53),(R Z6361 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3762,(R Z7365 u31 31),(R u1 Z180 1)⟩,⟨Z1173,Z4711,Z1173,Z1173⟩,⟨Z2191,Z5563,Z2191,Z2191⟩,⟨(R u57 Z2920 57),Z6662,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,Z4134,Z7501,Z493⟩,⟨Z1343,Z5165,Z1343,Z1343⟩,⟨(R Z2347 u101 101),Z5840,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨(R u128 Z3085 128),Z6910,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u78 Z799 78),Z4300,Z7664,(R u78 Z799 78)⟩,⟨(R u1 Z1663 1),Z5286,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2601,Z6090,Z2601,Z2601⟩,⟨Z3333,(R Z7065 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3599,Z7230,(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),Z4633,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 (R Z2026 u101 101) 103),(R Z5423 u91 91),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u53 Z2755 53),Z6442,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3800,Z7420,(R u102 (R u78 Z263 78) 102)⟩,⟨(R Z1203 u32 32),Z4732,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2225,Z5580,Z2225,Z2225⟩,⟨(R u121 Z2941 121),(R Z6736 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4176,(R Z7528 u94 94),(R u4 Z561 4)⟩,⟨(R Z1419 u32 32),Z5181,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u103 Z2429 103),Z5856,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6940,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z885,(R Z4340 u91 91),(R Z7702 u31 31),Z885⟩,⟨(R u106 Z1746 106),Z5302,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2649,(R (R Z6154 u74 74) u110 110),Z2649,Z2649⟩,⟨Z3382,(R Z7089 u74 74),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3651,(R Z7257 u31 31),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1098,Z4663,Z1098,Z1098⟩,⟨(R u103 Z2062 103),(R Z5485 u91 91),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2808 53),Z6512,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3858,Z7442,(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),Z5081,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2252,Z5800,Z2252,Z2252⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6799,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4223,Z7586,(R u78 Z633 78)⟩,⟨(R Z1473 u31 31),Z5202,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2467,Z5872,Z2467,Z2467⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z6983 u31 31),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z917,(R Z4361 u91 91),(R (R Z7739 u31 31) u94 94),Z917⟩,⟨Z1805,(R Z5323 u91 91),Z1805,Z1805⟩,⟨Z2677,Z6224,Z2677,Z2677⟩,⟨Z3465,(R Z7126 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3730,(R Z7288 u110 110),(R u68 Z161 68)⟩,⟨Z1129,Z4689,Z1129,Z1129⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5504 u91 91),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2880 u64 64),(R Z6562 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z384,Z3880,Z7468,Z384⟩,⟨Z1300,Z5106,Z1300,Z1300⟩,⟨(R u106 Z2284 106),Z5824,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3026 121),(R Z6853 u31 31),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4252,(R Z7633 u94 94),(R u15 Z714 15)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5226,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R Z2502 u110 110),Z6018,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7020,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R Z967 u91 91),Z4404,(R (R Z7787 u31 31) u110 110),(R Z967 u91 91)⟩,⟨(R u68 Z1853 68),Z5387,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2705,(R Z6309 u94 94),Z2705,Z2705⟩,⟨Z3505,(R Z7170 u74 74),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3578,(R Z7205 u94 94),(R u1 Z16 1)⟩,⟨(R u68 Z1012 68),Z4609,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5407,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 Z2737 117),Z6378,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3778,Z7389,(R u65 Z206 65)⟩,⟨Z1178,Z4715,Z1178,Z1178⟩,⟨Z2207,Z5567,Z2207,Z2207⟩,⟨(R u57 Z2928 57),(R Z6690 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z517,Z4159,(R Z7508 u110 110),Z517⟩,⟨(R Z1366 u31 31),Z5169,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2401,Z5844,Z2401,Z2401⟩,⟨(R u128 Z3089 128),Z6914,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z833,Z4304,(R Z7674 u110 110),Z833⟩,⟨(R u1 Z1677 1),Z5290,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2609,(R Z6106 u74 74),Z2609,Z2609⟩,⟨Z3341,(R Z7071 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R Z7234 u110 110),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),Z4642,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2047,(R Z5427 u91 91),Z2047,Z2047⟩,⟨(R u53 Z2762 53),(R Z6456 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z281,Z3826,(R Z7425 u31 31),Z281⟩,⟨Z1212,Z5064,Z1212,Z1212⟩,⟨Z2233,Z5584,Z2233,Z2233⟩,⟨(R u121 Z2945 121),Z6751,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4182,Z7540,(R u68 Z577 68)⟩,⟨(R u96 Z1433 96),Z5185,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2439,Z5860,Z2439,Z2439⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6944,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z895,(R Z4345 u91 91),Z7720,Z895⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5306,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2661,Z6182,Z2661,Z2661⟩,⟨Z3412,(R Z7104 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3692,(R Z7262 u31 31),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,Z4669,Z1103,Z1103⟩,⟨(R u102 Z2068 102),(R Z5490 u91 91),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u53 Z2821 53),(R (R Z6533 u31 31) u94 94),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3862,(R (R Z7449 u94 94) u110 110),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),Z5085,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2265 u42 42),Z5807,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6815,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4230,(R Z7595 u94 94),(R u78 Z680 78)⟩,⟨Z1490,Z5206,Z1490,Z1490⟩,⟨(R Z2477 u64 64),Z5962,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z6995 u94 94),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z928,(R Z4366 u91 91),(R Z7756 u94 94),Z928⟩,⟨(R u4 Z1822 4),Z5331,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2681,(R Z6253 u94 94),Z2681,Z2681⟩,⟨Z3472,(R (R Z7134 u74 74) u94 94),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3737,(R Z7297 u94 94),(R u68 Z165 68)⟩,⟨(R Z1153 u31 31),Z4694,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u121 Z2125 121),(R Z5508 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2885 u64 64),(R Z6582 u31 31),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z3884,(R Z7475 u110 110),(R u1 Z398 1)⟩,⟨Z1310,Z5110,Z1310,Z1310⟩,⟨Z2300,Z5828,Z2300,Z2300⟩,⟨(R u121 Z3037 121),(R Z6889 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4258,(R (R Z7643 u31 31) u94 94),(R u15 Z723 15)⟩,⟨Z1594,Z5230,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6042,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7029,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u4 Z973 4),Z4412,(R (R Z7792 u31 31) u110 110),(R u4 Z973 4)⟩,⟨(R u68 Z1860 68),Z5391,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2714,Z6322,Z2714,Z2714⟩,⟨Z3534,(R Z7178 u94 94),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R Z7217 u94 94),(R u65 Z21 65)⟩,⟨Z1018,Z4618,Z1018,Z1018⟩,⟨(R u103 Z2011 103),Z5411,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2742 117),Z6406,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3787,(R Z7401 u94 94),(R u65 Z218 65)⟩,⟨Z1182,Z4720,Z1182,Z1182⟩,⟨Z2215,Z5571,Z2215,Z2215⟩,⟨(R u121 Z2932 121),(R Z6713 u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4164,(R Z7513 u31 31),(R (R Z545 u79 79) u91 91)⟩,⟨Z1397,Z5173,Z1397,Z1397⟩,⟨Z2407,Z5848,Z2407,Z2407⟩,⟨Z3093,(R Z6922 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z849 65),Z4310,Z7680,(R u65 Z849 65)⟩,⟨Z1712,Z5294,Z1712,Z1712⟩,⟨Z2623,(R Z6122 u74 74),Z2623,Z2623⟩,⟨Z3355,(R Z7076 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3637,(R Z7239 u31 31),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1070,Z4648,Z1070,Z1070⟩,⟨(R (R Z2053 u38 38) u39 39),(R Z5473 u91 91),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u117 Z2784 117),(R Z6478 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u103 Z317 103),Z3830,Z7431,(R u103 Z317 103)⟩,⟨(R u96 Z1219 96),Z5069,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2238,Z5790,Z2238,Z2238⟩,⟨(R u57 Z2950 57),Z6761,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4188,Z7567,(R u68 Z590 68)⟩,⟨(R u96 Z1439 96),Z5189,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2454,Z5864,Z2454,Z2454⟩,⟨Z3175,Z6968,Z3175,Z3175⟩⟩,⟨⟨Z903,(R Z4352 u91 91),(R Z7727 u110 110),Z903⟩,⟨(R Z1788 u39 39),Z5310,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2666,(R Z6194 u94 94),Z2666,Z2666⟩,⟨Z3418,(R (R Z7109 u31 31) u74 74),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3718,(R Z7274 u110 110),(R u4 Z147 4)⟩,⟨Z1118,Z4676,Z1118,Z1118⟩,⟨Z2083,(R Z5494 u91 91),Z2083,Z2083⟩,⟨(R u117 Z2843 117),(R Z6542 u94 94),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3868,(R Z7455 u31 31),(R u68 Z366 68)⟩,⟨(R u121 Z1279 121),(R Z5093 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2269 106),Z5814,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3002 57),Z6824,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4240,(R Z7603 u31 31),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R Z1498 u94 94),(R Z5214 u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u128 Z2486 128),Z5978,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨(R u128 Z3244 128),(R Z7002 u31 31),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z940,Z4392,(R Z7766 u94 94),Z940⟩,⟨(R u4 Z1831 4),Z5335,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2690,(R Z6278 u110 110),Z2690,Z2690⟩,⟨Z3489,(R (R Z7142 u31 31) u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3745,Z7329,(R u68 Z169 68)⟩,⟨Z1158,Z4702,Z1158,Z1158⟩,⟨(R u106 Z2176 106),Z5554,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u128 Z2902 128),(R Z6592 u31 31),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u65 Z430 65),Z3970,Z7480,(R u65 Z430 65)⟩,⟨Z1316,Z5114,Z1316,Z1316⟩,⟨Z2318,Z5832,Z2318,Z2318⟩,⟨Z3061,Z6901,Z3061,Z3061⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z4283,(R Z7647 u94 94),(R (R u15 Z731 15) u31 31)⟩,⟨(R u96 Z1640 96),Z5234,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6058,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u128 Z3311 128),(R Z7038 u74 74),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨(R u4 Z982 4),Z4419,(R Z7819 u110 110),(R u4 Z982 4)⟩,⟨(R u53 Z1888 53),Z5395,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2718,(R Z6334 u110 110),Z2718,Z2718⟩,⟨Z3543,Z7189,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3563,Z7194,(R u1 Z8 1)⟩,⟨(R u4 Z990 4),Z4596,Z7834,(R u4 Z990 4)⟩,⟨(R u102 Z1966 102),Z5400,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2726 53),Z6350,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3758,Z7350,(R u68 Z174 68)⟩,⟨Z1167,Z4708,Z1167,Z1167⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z5560,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u57 Z2914 57),Z6646,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4128,(R Z7491 u94 94),(R Z464 u42 42)⟩,⟨(R Z1338 u74 74),Z5162,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R (R Z2342 u101 101) u110 110),Z5837,(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨(R Z3075 u64 64),(R Z6907 u94 94),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4294,(R Z7655 u31 31),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5283,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2585,Z6074,Z2585,Z2585⟩,⟨Z3326,(R Z7047 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,Z7227,(R u65 Z26 65)⟩,⟨(R u53 Z1041 53),Z4628,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2023 103),Z5416,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 (R Z2752 u101 101) 117),Z6426,(R u117 (R Z2752 u101 101) 117),(R u117 (R Z2752 u101 101) 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3795,(R Z7414 u31 31),(R (R Z253 u14 14) u38 38)⟩,⟨Z1192,Z4727,Z1192,Z1192⟩,⟨Z2222,Z5577,Z2222,Z2222⟩,⟨(R u121 Z2937 121),(R Z6722 u31 31),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4172,(R (R Z7522 u31 31) u94 94),(R u4 Z555 4)⟩,⟨Z1410,Z5178,Z1410,Z1410⟩,⟨(R u15 Z2417 15),Z5853,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3098,(R Z6936 u94 94),Z3098,Z3098⟩⟩,⟨⟨Z869,(R Z4334 u91 91),(R Z7694 u94 94),Z869⟩,⟨(R u106 Z1740 106),Z5299,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2646,(R Z6142 u74 74),Z2646,Z2646⟩,⟨Z3375,(R (R Z7085 u74 74) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3645,(R Z7252 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1088,Z4660,Z1088,Z1088⟩,⟨(R u103 (R u102 Z2058 102) 103),(R Z5481 u91 91),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z6498 u31 31),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3840,Z7438,(R u4 Z339 4)⟩,⟨Z1231,Z5074,Z1231,Z1231⟩,⟨Z2248,Z5795,Z2248,Z2248⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6791,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4220,(R Z7578 u94 94),(R u15 Z615 15)⟩,⟨(R Z1470 u31 31),Z5194,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2461,Z5869,Z2461,Z2461⟩,⟨(R Z3181 u64 64),(R Z6978 u110 110),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z914,(R Z4358 u91 91),(R (R Z7736 u31 31) u94 94),Z914⟩,⟨(R u103 Z1796 103),(R Z5319 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2672,Z6212,Z2672,Z2672⟩,⟨Z3427,(R (R Z7119 u31 31) u74 74),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3726,Z7284,(R u4 Z157 4)⟩,⟨(R Z1126 u94 94),Z4684,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2102 57),(R Z5499 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z6557 u94 94),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3877,Z7462,(R u68 Z377 68)⟩,⟨Z1290,(R Z5099 u91 91),Z1290,Z1290⟩,⟨(R u106 Z2280 106),Z5820,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3013 57),Z6836,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z709 15),Z4249,Z7624,(R u15 Z709 15)⟩,⟨Z1518,(R Z5219 u91 91),Z1518,Z1518⟩,⟨Z2498,(R Z5994 u31 31),Z2498,Z2498⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7007 u31 31),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨Z956,Z4401,(R (R Z7783 u31 31) u110 110),Z956⟩,⟨(R u4 Z1838 4),Z5382,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2701,Z6298,Z2701,Z2701⟩,⟨Z3500,(R Z7165 u74 74),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,Z7199,(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),Z4604,Z7846,(R u68 Z1006 68)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5404,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u53 Z2732 53),(R Z6362 u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3763,(R (R Z7366 u31 31) u110 110),(R u1 Z182 1)⟩,⟨Z1175,Z4712,Z1175,Z1175⟩,⟨Z2194,Z5564,Z2194,Z2194⟩,⟨(R u57 Z2921 57),Z6664,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z499 15),Z4135,(R Z7502 u94 94),(R u15 Z499 15)⟩,⟨Z1349,Z5166,Z1349,Z1349⟩,⟨Z2351,Z5841,Z2351,Z2351⟩,⟨Z3086,Z6911,Z3086,Z3086⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4301,Z7667,(R u96 (R u78 Z800 78) 96)⟩,⟨(R u1 Z1666 1),Z5287,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2602,Z6092,Z2602,Z2602⟩,⟨Z3335,(R Z7068 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3601,Z7231,(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),Z4635,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 (R Z2027 u101 101) 103),(R Z5424 u91 91),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u53 Z2757 53),Z6450,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3803,Z7421,(R u78 Z268 78)⟩,⟨(R Z1207 u32 32),Z5057,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2226,Z5581,Z2226,Z2226⟩,⟨(R u121 Z2942 121),(R (R Z6738 u74 74) u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4178,(R Z7533 u31 31),(R u4 Z563 4)⟩,⟨(R Z1420 u32 32),Z5182,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u103 Z2432 103),Z5857,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6941,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z887,(R Z4342 u91 91),(R Z7703 u31 31),Z887⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5303,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2658,(R Z6158 u74 74),Z2658,Z2658⟩,⟨Z3384,(R Z7092 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3663,(R Z7259 u31 31),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1099,Z4664,Z1099,Z1099⟩,⟨(R u103 Z2065 103),(R Z5486 u91 91),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2810 53),(R Z6518 u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3859,(R (R Z7444 u31 31) u94 94),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),Z5082,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,Z5801,Z2259,Z2259⟩,⟨(R u121 Z2979 121),Z6801,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4224,(R (R Z7588 u31 31) u94 94),(R u78 Z634 78)⟩,⟨Z1484,Z5203,Z1484,Z1484⟩,⟨Z2469,(R Z5914 u94 94),Z2469,Z2469⟩,⟨Z3211,Z6989,Z3211,Z3211⟩⟩,⟨⟨Z922,(R Z4362 u91 91),(R (R Z7750 u94 94) u110 110),Z922⟩,⟨(R u103 Z1808 103),(R Z5324 u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2678,Z6226,Z2678,Z2678⟩,⟨Z3467,(R (R (R Z7128 u31 31) u74 74) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3732,Z7290,(R u68 Z162 68)⟩,⟨Z1135,Z4690,Z1135,Z1135⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5505 u91 91),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2881 u64 64),(R Z6574 u31 31),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z387,Z3881,(R Z7470 u110 110),Z387⟩,⟨Z1301,Z5107,Z1301,Z1301⟩,⟨Z2293,Z5825,Z2293,Z2293⟩,⟨(R u121 Z3027 121),Z6860,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4254 u91 91),Z7635,(R u15 Z716 15)⟩,⟨(R u96 Z1581 96),Z5227,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6022,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7024,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R Z968 u91 91),Z4406,(R Z7788 u31 31),(R Z968 u91 91)⟩,⟨(R u68 Z1854 68),Z5388,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2706,(R Z6310 u94 94),Z2706,Z2706⟩,⟨Z3506,Z7173,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,(R Z7206 u31 31),(R u1 Z17 1)⟩,⟨(R u68 Z1013 68),Z4611,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2008 103),Z5408,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2738 117),(R Z6386 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3780,(R Z7392 u110 110),(R u65 Z207 65)⟩,⟨Z1179,Z4716,Z1179,Z1179⟩,⟨Z2210,Z5568,Z2210,Z2210⟩,⟨(R u57 Z2929 57),(R Z6692 u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4161,Z7509,(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1367 u31 31),Z5170,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2402,Z5845,Z2402,Z2402⟩,⟨(R u128 Z3090 128),Z6915,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4306,Z7675,(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5291,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,(R Z6110 u74 74),Z2610,Z2610⟩,⟨Z3351,(R (R Z7072 u74 74) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3632,Z7235,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1065 117),Z4643,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2050,(R Z5428 u91 91),Z2050,Z2050⟩,⟨(R u117 Z2780 117),(R Z6458 u31 31),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u15 Z289 15),Z3827,Z7428,(R u15 Z289 15)⟩,⟨(R u96 Z1213 96),Z5065,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2234,Z5585,Z2234,Z2234⟩,⟨Z2946,Z6752,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z580 68),Z4183,Z7555,(R u68 Z580 68)⟩,⟨Z1435,Z5186,Z1435,Z1435⟩,⟨(R u103 Z2441 103),Z5861,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6950 u31 31),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z897,(R Z4346 u91 91),Z7721,Z897⟩,⟨Z1765,Z5307,Z1765,Z1765⟩,⟨Z2662,Z6186,Z2662,Z2662⟩,⟨Z3413,(R Z7105 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3694,(R Z7263 u31 31),(R u4 Z144 4)⟩,⟨Z1108,Z4670,Z1108,Z1108⟩,⟨(R u102 Z2070 102),(R Z5491 u91 91),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u117 Z2833 117),(R (R Z6534 u31 31) u94 94),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3863,(R Z7450 u94 94),(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),Z5086,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2266 u42 42),Z5811,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z2999,Z6818,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z4232,(R Z7599 u31 31),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R Z1495 u94 94),Z5207,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2478 u64 64),Z5966,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z6997 u94 94) u110 110),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z932,(R Z4368 u91 91),(R (R Z7759 u94 94) u110 110),Z932⟩,⟨(R u4 Z1825 4),Z5332,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2683,(R Z6254 u94 94),Z2683,Z2683⟩,⟨Z3475,(R (R Z7135 u74 74) u94 94),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,(R Z7298 u31 31),(R u68 Z166 68)⟩,⟨(R Z1154 u31 31),Z4695,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u121 Z2126 121),Z5551,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u128 Z2893 128),(R (R Z6588 u31 31) u110 110),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u65 Z424 65),Z3885,Z7476,(R u65 Z424 65)⟩,⟨Z1311,Z5111,Z1311,Z1311⟩,⟨Z2304,Z5829,Z2304,Z2304⟩,⟨(R u121 Z3039 121),(R (R Z6892 u31 31) u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z4259,(R Z7644 u94 94),(R (R u15 Z728 15) u31 31)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5231,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6046,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R u128 (R u96 Z3308 96) 128),(R Z7031 u110 110),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u4 Z976 4),Z4414,(R Z7794 u31 31),(R u4 Z976 4)⟩,⟨(R u68 Z1862 68),Z5392,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2715,Z6326,Z2715,Z2715⟩,⟨Z3536,(R Z7179 u31 31),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3586,(R Z7218 u31 31),(R u65 Z22 65)⟩,⟨Z1023,Z4620,Z1023,Z1023⟩,⟨(R u103 Z2012 103),Z5412,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2743 117),(R Z6409 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z225 u101 101),Z3789,(R Z7402 u31 31),(R Z225 u101 101)⟩,⟨Z1183,Z4722,Z1183,Z1183⟩,⟨Z2216,Z5572,Z2216,Z2216⟩,⟨(R u121 Z2933 121),Z6716,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z546,Z4165,Z7514,Z546⟩,⟨Z1398,Z5174,Z1398,Z1398⟩,⟨(R u15 Z2408 15),Z5849,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3094,(R Z6923 u31 31),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z851 65),Z4311,(R Z7682 u110 110),(R u65 Z851 65)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5295,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2634,(R Z6126 u74 74),Z2634,Z2634⟩,⟨Z3357,(R Z7079 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3639,Z7243,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1076,Z4650,Z1076,Z1076⟩,⟨(R (R Z2054 u38 38) u39 39),(R Z5474 u91 91),(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6481,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u103 Z323 103),Z3833,Z7432,(R u103 Z323 103)⟩,⟨(R u96 Z1222 96),Z5070,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2239,Z5791,Z2239,Z2239⟩,⟨(R u57 Z2951 57),Z6781,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4190,(R Z7568 u94 94),(R u68 Z592 68)⟩,⟨(R Z1444 u91 91),Z5190,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2455,Z5865,Z2455,Z2455⟩,⟨Z3177,(R Z6972 u94 94),Z3177,Z3177⟩⟩,⟨⟨Z905,(R Z4353 u91 91),(R Z7728 u110 110),Z905⟩,⟨Z1789,Z5311,Z1789,Z1789⟩,⟨Z2667,(R Z6197 u31 31),Z2667,Z2667⟩,⟨Z3420,(R Z7112 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3719,Z7275,(R u4 Z153 4)⟩,⟨Z1121,Z4678,Z1121,Z1121⟩,⟨(R u57 Z2095 57),(R Z5495 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z6545 u94 94),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3873,(R Z7456 u31 31),(R u68 Z367 68)⟩,⟨(R u121 Z1280 121),(R Z5094 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2270 106),Z5815,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3003 57),(R Z6825 u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110),Z4242,Z7615,(R (R (R u78 (R Z703 u74 74) 78) u94 94) u110 110)⟩,⟨Z1499,(R Z5215 u91 91),Z1499,Z1499⟩,⟨Z2487,Z5982,Z2487,Z2487⟩,⟨(R u128 Z3245 128),(R Z7003 u31 31),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z941,Z4395,(R Z7770 u31 31),Z941⟩,⟨(R u4 Z1833 4),Z5336,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2691,Z6282,Z2691,Z2691⟩,⟨Z3491,(R (R Z7143 u31 31) u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3746,(R Z7333 u94 94),(R u68 Z170 68)⟩,⟨Z1160,Z4704,Z1160,Z1160⟩,⟨(R (R u106 Z2183 106) u110 110),Z5555,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u128 Z2903 128),(R Z6594 u31 31),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4122,Z7481,(R u65 Z431 65)⟩,⟨Z1329,Z5157,Z1329,Z1329⟩,⟨Z2319,Z5833,Z2319,Z2319⟩,⟨Z3068,Z6902,Z3068,Z3068⟩⟩,⟨⟨Z758,Z4284,(R (R Z7648 u94 94) u110 110),Z758⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5277,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2560,(R Z6061 u94 94),Z2560,Z2560⟩,⟨Z3317,(R Z7041 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z984 4),Z4420,Z7820,(R u4 Z984 4)⟩,⟨(R u53 Z1891 53),Z5396,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2721 53),(R Z6336 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3546,Z7190,Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39000 ok39000)
