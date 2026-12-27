import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s32990 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 8781505959233624260750) (lf 1144009973467955246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564352197) (lf 8855355991966666555450) (lf 14564352197) (lf 14564352197)) (node (lf 16040911023) (lf 1044926379994693652) (lf 16040911023) (lf 16040911023))) (node (node (lf 95667176464518) (lf 9060335621) (lf 95667176464518) (lf 95667176464518)) (node (lf 9076653869361651826838) (lf 1035953269224816740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844770185298) (lf 8855464088253328293964) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 16577781943) (lf 1044925280483049504) (lf 16577781943) (lf 16577781943))) (node (node (lf 12819095703) (lf 1116988374160179246) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 9371927868729675431980) (lf 13624713411) (lf 13624713411)) (node (lf 811075) (lf 9371972930014716657754) (lf 811075) (lf 811075)) (node (lf 17249067249) (lf 1153035864956862502) (lf 17249067249) (lf 17249067249))) (node (node (lf 7046897705) (lf 1035947770123173978) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140421) (lf 9150666020136072118318) (lf 51132727140421) (lf 51132727140421)) (node (lf 8855486620552901755048) (lf 108858295500860) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178801) (lf 8560289163674697580624) (lf 3178801) (lf 3178801)))) (node (node (node (lf 106663500726406) (lf 3228009) (lf 106663500726406) (lf 106663500726406)) (node (lf 11879686313) (lf 981886983952089146) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038939215151174) (lf 8486484160886587736122) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132506789224625) (lf 936853181466918932) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1543675923) (lf 117658348077063) (lf 1543675923) (lf 1543675923)) (node (lf 16711622825) (lf 7895990184446622285868) (lf 16711622825) (lf 16711622825)) (node (lf 53332690034767) (lf 1144031961552699470) (lf 53332690034767) (lf 53332690034767)) (node (lf 141303956054201) (lf 1044936275599491104) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2617548835) (lf 102263641718842) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 9372080991117006307372) (lf 1630279) (lf 1630279)) (node (lf 1044961022799544484) (lf 9298194964217533874272) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3514795) (lf 1153049059767681072) (lf 3514795) (lf 3514795))) (node (node (lf 3959775243) (lf 1080989263955099748) (lf 3959775243) (lf 3959775243)) (node (lf 52232238784527) (lf 8412634131997808754742) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941731) (lf 1044913185855012878) (lf 1941731) (lf 1941731)) (lf 3195197))) (node (node (node (lf 598023) (lf 3391859) (lf 598023) (lf 598023)) (node (lf 12282388627) (lf 1135019266887614540) (lf 12282388627) (lf 12282388627)) (node (lf 8191327264458147414166) (lf 9298194943326812946490) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811059) (lf 140752387293204) (lf 811059) (lf 811059))) (node (node (lf 118208171548823) (lf 918828887084204037) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819325111) (lf 9371765739143089799212) (lf 12819325111) (lf 12819325111)) (node (lf 140202699612375) (lf 1135039055815114830) (lf 140202699612375) (lf 140202699612375)) (node (lf 68727329235005) (lf 140750776483872) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15369281699) (lf 1035940071326973957) (lf 15369281699) (lf 15369281699)) (node (lf 1035945575462789254) (lf 9297996778346138517550) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8781695141208057757862) (lf 9150666050922397696102) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277077) (lf 999917870841004092) (lf 3277077) (lf 3277077))) (node (node (lf 97318390292645) (lf 1135039056553410672) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192777) (lf 9150548930943806783542) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194605) (lf 140747018305550) (lf 7584194605) (lf 7584194605)) (lf 3440973))) (node (node (node (lf 900812294652559494) (lf 3416479) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 93696104730989123407855654) (lf 1117010365936238678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711885015) (lf 8486466156383682871372) (lf 16711885015) (lf 16711885015)) (node (lf 8121147479) (lf 1153025968278323222) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825475609) (lf 1116987274648551468) (lf 3825475609) (lf 3825475609)) (node (lf 140200551768223) (lf 981879282807193644) (lf 140200551768223) (lf 140200551768223)) (node (lf 53332555800609) (lf 9371972927815693402198) (lf 53332555800609) (lf 53332555800609)) (node (lf 115457101795695841518534718) (lf 1153030367264423972) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127005875364007) (lf 139647037456462) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638012103) (lf 1144009971320078382) (lf 15638012103) (lf 15638012103)) (node (lf 108807751456828358694338600) (lf 17181925396) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227941) (lf 936857580318883910) (lf 3227941) (lf 3227941))) (node (node (lf 34637770711055) (lf 1035922482899238956) (lf 34637770711055) (lf 34637770711055)) (node (lf 1080987069898621072) (lf 9371972910223507357750) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 15906480301) (lf 82465519747092) (lf 15906480301) (lf 15906480301)) (lf 3211609)))) (node (node (node (node (lf 548871) (lf 3375461) (lf 548871) (lf 548871)) (node (lf 62125695688721) (lf 963870386419318838) (lf 62125695688721) (lf 62125695688721)) (node (lf 1720516) (lf 981886979388588090) (lf 1720516) (lf 1720516)) (node (lf 62129856913457) (lf 882802288551657492) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473615) (lf 136348502523909) (lf 3288473615) (lf 3288473615)) (node (lf 66524279136281) (lf 1144039660281905252) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610245066955) (lf 8855473095452583051340) (lf 122610245066955) (lf 122610245066955)) (node (lf 66528306077785) (lf 999890383049900064) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14966841503) (lf 918834388602028086) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 9298167914032467279916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859779) (lf 9298239996915272777818) (lf 1859779) (lf 1859779)) (node (lf 141304224686305) (lf 1153049059096592422) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15637749927) (lf 1144034161180262490) (lf 15637749927) (lf 15637749927)) (node (lf 12249124504285802504266) (lf 9372080992216517935150) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 909421) (lf 122052435230780) (lf 909421) (lf 909421)) (node (lf 3408183) (lf 140751984623704) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3391851) (lf 1105927) (lf 1105927)) (node (lf 132503030833297) (lf 1080966175754420282) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110882003) (lf 9371927876426256826426) (lf 122610110882003) (lf 122610110882003)) (node (lf 8892402629997261095088) (lf 140750642249748) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161207443) (lf 125354929872996) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751533025091634) (lf 8855220876281263800364) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825498701903) (lf 1117012562409111630) (lf 69825498701903) (lf 69825498701903)) (node (lf 1153058410315055288) (lf 122052099407904) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 11476983971) (lf 1008908580172857402) (lf 11476983971) (lf 11476983971)) (node (lf 56630151012419) (lf 8855256906177794457646) (lf 56630151012419) (lf 56630151012419)) (node (lf 65427854647335) (lf 9298276029010826690656) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211529) (lf 8191246182614638837816) (lf 3211529) (lf 3211529))) (node (node (lf 11745452195) (lf 1144039658738401380) (lf 11745452195) (lf 11745452195)) (node (lf 100949364644900102929465358) (lf 9298077847537477845046) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056431) (lf 792711602964267022) (lf 2056431) (lf 2056431)) (lf 3547567))) (node (node (node (lf 598057) (lf 3539315) (lf 598057) (lf 598057)) (node (lf 12349489316) (lf 123155906297934) (lf 12349489316) (lf 12349489316)) (node (lf 9076798001593970114710) (lf 9372026955618059157562) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 936831191234117654) (lf 2023603) (lf 2023603))) (node (node (lf 7895918115861830975622) (lf 963864884028997637) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819292335) (lf 8486340038001930223660) (lf 12819292335) (lf 12819292335)) (node (lf 1144037465621479638) (lf 1144052852273938510) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 14020088513050675216444) (lf 140751447654432) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1026915284316102818) (lf 1135019264605519877) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5436416071) (lf 8265060175009817395246) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 9372081023002843512934) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211543) (lf 140753058463804) (lf 3211543) (lf 3211543))) (node (node (lf 130304007577765) (lf 1144052852273938437) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461298454544) (lf 9150566945342316298294) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389501005) (lf 1153030365788028942) (lf 8389501005) (lf 8389501005)) (lf 3359055))) (node (node (node (lf 1679505) (lf 3539325) (lf 1679505) (lf 1679505)) (node (lf 101717107957911) (lf 1026940572411920474) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509721) (lf 9371909871923351961676) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800631) (lf 1153030366324899862) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877015) (lf 1144008872412823596) (lf 14563877015) (lf 14563877015)) (node (lf 17248542897) (lf 1116987273641574444) (lf 17248542897) (lf 17248542897)) (node (lf 12986944728738600517664) (lf 9372026971011221946454) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9445881521099734106334) (lf 828753594928267302) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486322024707362447494) (lf 1026938371845161046) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14564335817) (lf 8855419035764380090414) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803303) (lf 90166597550112) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211559) (lf 1153040265150922822) (lf 3211559) (lf 3211559))) (node (node (lf 97318524510351) (lf 1144008873956327468) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839151123) (lf 9150666024534118629430) (lf 5839151123) (lf 5839151123)) (node (lf 7584211023) (lf 972859988789870612) (lf 7584211023) (lf 7584211023)) (lf 3342681)))) (node (node (node (node (lf 286739) (lf 3506533) (lf 286739) (lf 286739)) (node (lf 11216124826914660876304) (lf 1035927980457377846) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106587159) (lf 1080966172667134010) (lf 48934106587159) (lf 48934106587159)) (node (lf 13577312605488510992432) (lf 999895880608120852) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5436219409) (lf 100066161770501) (lf 5436219409) (lf 5436219409)) (node (lf 1405189058262794264) (lf 1144040759793533030) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 68725987057755) (lf 9372026965513663807564) (lf 68725987057755) (lf 68725987057755)) (node (lf 13872496543863466033208) (lf 855780690384781344) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 999903581552427150) (lf 1008906381149601846) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11953940559313576148996) (lf 9150611975841031946284) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 107598678076773038304280644) (lf 9372081016405773746266) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 17249018097) (lf 1153025970023153712) (lf 17249018097) (lf 17249018097))) (node (node (lf 12416589993) (lf 1080987064931844192) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323589) (lf 8486340043499488362550) (lf 130306155323589) (lf 130306155323589)) (node (lf 909411) (lf 140750239850558) (lf 909411) (lf 909411)) (node (lf 3227961) (lf 140753058463836) (lf 3227961) (lf 3227961)))) (node (node (node (lf 581639) (lf 3539307) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 112160789872716) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 9150593969139103825978) (lf 135804250415303) (lf 135804250415303)) (node (lf 974965) (lf 140750776483860) (lf 974965) (lf 974965))) (node (node (lf 151734215417860) (lf 136350046150776) (lf 151734215417860) (lf 151734215417860)) (node (lf 1126004372998078634) (lf 7896026213243641315372) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825364418639) (lf 1117015860944044110) (lf 69825364418639) (lf 69825364418639)) (node (lf 1040507) (lf 1044939574134423584) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 1080966174210916410) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 837765193437495342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777095) (lf 9298194966416557129828) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326217) (lf 140750239547452) (lf 3326217) (lf 3326217))) (node (node (lf 1417261) (lf 1117019160485757030) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 1026920777310126134) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859755) (lf 140747018076174) (lf 1859755) (lf 1859755)) (lf 3260741))) (node (node (node (lf 1384583) (lf 3424633) (lf 1384583) (lf 1384583)) (node (lf 1507492) (lf 136350046027854) (lf 1507492) (lf 1507492)) (node (lf 53332287348761) (lf 1008918473160114252) (lf 53332287348761) (lf 53332287348761)) (node (lf 1728691) (lf 747680005542428694) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 1008900883591462956) (lf 1253401) (lf 1253401)) (node (lf 17114325167) (lf 8043699245025388494892) (lf 17114325167) (lf 17114325167)) (node (lf 1144036915530088606) (lf 9298140915524447191126) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 140754468946156) (lf 17180622880) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 88858040197222780681601030) (lf 119855827861582) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 9298077843139431333934) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755017) (lf 9372081032898448162936) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326231) (lf 8560226103384309628990) (lf 3326231) (lf 3326231))) (node (node (lf 1433647) (lf 819749700785061932) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 8855446061760190873654) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980517101) (lf 1153035863346249742) (lf 16980517101) (lf 16980517101)) (lf 3490127))) (node (node (node (lf 43433863553039) (lf 3441023) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802102669463) (lf 1135026963469008986) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272217) (lf 9298140910026889052236) (lf 15101272217) (lf 15101272217)) (node (lf 17114800375) (lf 1153035863883120662) (lf 17114800375) (lf 17114800375))) (node (node (lf 1532063) (lf 95666571952174) (lf 1532063) (lf 1532063)) (node (lf 17181425848) (lf 8855401020266358947884) (lf 17181425848) (lf 17181425848)) (node (lf 141302345490641) (lf 8412724223781565628506) (lf 141302345490641) (lf 141302345490641)) (node (lf 9408965512754617893054) (lf 7674701309857208188966) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3288670247) (lf 1117010363385823237) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 8412724199592309817390) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 138002668584992) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326247) (lf 1153043563685855302) (lf 3326247) (lf 3326247))) (node (node (lf 105015240155279) (lf 95668115456046) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794259) (lf 9372062982216054931510) (lf 1794259) (lf 1794259)) (node (lf 7449927727) (lf 101158828113940) (lf 7449927727) (lf 7449927727)) (lf 3473755)))) (node (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 132503030849705) (lf 1144014371514466358) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232641470487) (lf 8486466146488078221370) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303419347121) (lf 1044936275599491092) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1450129) (lf 102265185689658) (lf 1450129) (lf 1450129)) (node (lf 16711622839) (lf 1135043456143425656) (lf 16711622839) (lf 16711622839)) (node (lf 1567320846489067610) (lf 981902372551442510) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141303956299993) (lf 1044931877552914464) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 158336117121040) (lf 1116992772206690358) (lf 158336117121040) (lf 158336117121040)) (node (lf 125907840344261) (lf 9298194935630231552044) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132933) (lf 9298185957018279116896) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195139) (lf 1153035865627951152) (lf 3195139) (lf 3195139))) (node (node (lf 3154485291) (lf 1144037459715145824) (lf 3154485291) (lf 3154485291)) (node (lf 1062963875027697860) (lf 918834384776822838) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 811051) (lf 140752387334238) (lf 811051) (lf 811051)) (lf 3440955))) (node (node (node (lf 1630343) (lf 3441009) (lf 1630343) (lf 1630343)) (node (lf 1466531) (lf 1026932875830526028) (lf 1466531) (lf 1466531)) (node (lf 122609976533143) (lf 8855464078357723643962) (lf 122609976533143) (lf 122609976533143)) (node (lf 974947) (lf 140751447654420) (lf 974947) (lf 974947))) (node (node (lf 10256777027746147745798) (lf 139648580960261) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638576148527) (lf 8486322023603420708908) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195679) (lf 1080990361923141710) (lf 123710025195679) (lf 123710025195679)) (node (lf 2089211) (lf 936857579513495584) (lf 2089211) (lf 2089211))) (node (node (lf 10773348923200854310916) (lf 112159246368844) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023044291) (lf 8412553062806469427246) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 9372026978707803340900) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326223) (lf 114355383959612) (lf 3326223) (lf 3326223))) (node (node (lf 59927477755949) (lf 1144040758250029158) (lf 59927477755949) (lf 59927477755949)) (node (lf 62127843434569) (lf 1135007169977630774) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941613) (lf 1153012773601722382) (lf 1941613) (lf 1941613)) (lf 3227975))) (node (node (node (lf 1646737) (lf 3187075) (lf 1646737) (lf 1646737)) (node (lf 34638441930775) (lf 1008923974879150166) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691900403601495359512) (lf 1144026463994495052) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8389566565) (lf 828744798835245078) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972893719) (lf 1035922479140667397) (lf 5972893719) (lf 5972893719)) (node (lf 140200551866543) (lf 9150503889449974857772) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018385) (lf 9298167937122211463254) (lf 53332690018385) (lf 53332690018385)) (node (lf 14093884496544902529118) (lf 1153012775078117412) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 127005338443943) (lf 126452897726542) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047159881) (lf 1035923578652573742) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738601) (lf 140754333843470) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277089) (lf 1153049060707205182) (lf 3277089) (lf 3277089))) (node (node (lf 26941189316623) (lf 963864888861179948) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080987069898653896) (lf 8486529194683838267446) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 15906676941) (lf 140747018567694) (lf 15906676941) (lf 15906676941)) (lf 3424599))) (node (node (node (lf 9961593105863934074886) (lf 10604306437) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 135801968320663) (lf 1080987066475348064) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930329) (lf 9150593979034708475980) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114783975) (lf 1153043560464629782) (lf 17114783975) (lf 17114783975))) (node (node (lf 1794235) (lf 1026916381612605486) (lf 1794235) (lf 1794235)) (node (lf 1597507) (lf 8412697176895033917484) (lf 1597507) (lf 1597507)) (node (lf 140752589668560) (lf 9371954915616207143002) (lf 140752589668560) (lf 140752589668560)) (node (lf 141304358969585) (lf 1153030367398641702) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 3825541157) (lf 1144031962157006934) (lf 3825541157) (lf 3825541157)) (node (lf 14698520779) (lf 9371954891426951331886) (lf 14698520779) (lf 14698520779)) (node (lf 136905372803273) (lf 96763667513392) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408175) (lf 1153040265822011472) (lf 3408175) (lf 3408175))) (node (node (lf 8781505959783715651750) (lf 1035923582410866734) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134467) (lf 8043699252721969889338) (lf 14430134467) (lf 14430134467)) (node (lf 16175194343) (lf 936838887815544852) (lf 16175194343) (lf 16175194343)) (lf 3277149))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 155653) (lf 155653)) (node (lf 1450033) (lf 837769596852715574) (lf 1450033) (lf 1450033)) (node (lf 14497235140) (lf 9150503897146556252218) (lf 14497235140) (lf 14497235140)) (node (lf 17114718383) (lf 140748628738068) (lf 17114718383) (lf 17114718383))) (node (node (lf 95668115988614) (lf 117656804573189) (lf 95668115988614) (lf 95668115988614)) (node (lf 9076653868811560468630) (lf 1080989265498603620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844770185290) (lf 9150611993433217990732) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 16577650871) (lf 140748494503968) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966579351) (lf 1135002772669693998) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 8412724198492798189612) (lf 13624729795) (lf 13624729795)) (node (lf 811043) (lf 8855473103149164445786) (lf 811043) (lf 811043)) (node (lf 17249067233) (lf 1153040263003439142) (lf 17249067233) (lf 17249067233))) (node (node (lf 11342766245) (lf 1080983766396960858) (lf 11342766245) (lf 11342766245)) (node (lf 59929625501773) (lf 9298239972726016966702) (lf 59929625501773) (lf 59929625501773)) (node (lf 9150634525732254580904) (lf 114355853721660) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211569) (lf 1153043564356943952) (lf 3211569) (lf 3211569)))) (node (node (node (lf 172037) (lf 3309929) (lf 172037) (lf 172037)) (node (lf 132503030833321) (lf 1008908581716361274) (lf 132503030833321) (lf 132503030833321)) (node (lf 103367511432038939215151126) (lf 8855419042361449857082) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419117745) (lf 1044939574134423572) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3422740499) (lf 117658348478550) (lf 3422740499) (lf 3422740499)) (node (lf 16711622809) (lf 8043564137036567134252) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701915) (lf 1008926169741606990) (lf 69825498701915) (lf 69825498701915)) (node (lf 136904835801273) (lf 114354578489376) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11208532131) (lf 963872583899070522) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 7527091332868290822190) (lf 47834058006599) (lf 47834058006599)) (node (lf 1062975421309026468) (lf 9150666047623862812768) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3547567) (lf 855785088431390776) (lf 3547567) (lf 3547567))) (node (node (lf 11745468587) (lf 1117018060974129252) (lf 11745468587) (lf 11745468587)) (node (lf 43435743043599) (lf 8486421108292781178934) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056429) (lf 140747017977870) (lf 2056429) (lf 2056429)) (lf 3244349))) (node (node (node (lf 204817) (lf 3424627) (lf 204817) (lf 204817)) (node (lf 12550824099) (lf 1144026466142371916) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571222) (lf 9371981919621785370682) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 679987) (lf 140753058463764) (lf 679987) (lf 679987))) (node (node (lf 118208171532435) (lf 918828887084204039) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819325103) (lf 7527109346167288709164) (lf 12819325103) (lf 12819325103)) (node (lf 122610245099679) (lf 1144046255204073550) (lf 122610245099679) (lf 122610245099679)) (node (lf 68726792364093) (lf 972891874627551264) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11611218085) (lf 1035940073541779532) (lf 11611218085) (lf 11611218085)) (node (lf 1035945575395639430) (lf 9371783754641110941742) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076843046387410583718) (lf 9298240003512342544486) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293461) (lf 140751984590908) (lf 3293461) (lf 3293461))) (node (node (lf 11879686315) (lf 1144046255808168048) (lf 11879686315) (lf 11879686315)) (node (lf 62128917192721) (lf 8265123229802647207990) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389501029) (lf 1153025967741452302) (lf 8389501029) (lf 8389501029)) (lf 3457357))) (node (node (node (lf 2885804043) (lf 3441021) (lf 2885804043) (lf 2885804043)) (node (lf 93696104730989123407855638) (lf 1135024764445753430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384921) (lf 8855401037858544992332) (lf 14564384921) (lf 14564384921)) (node (lf 8121147447) (lf 7674737329858134196246) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972959257) (lf 1135001672419213317) (lf 5972959257) (lf 5972959257)) (node (lf 9371806279240076607646) (lf 1026915279751987244) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 53332555735073) (lf 9150621006130030886998) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358756543) (lf 1153049058962374692) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6715398561535624495238) (lf 981902375571374166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027399365) (lf 8855401021365870575662) (lf 14027399365) (lf 14027399365)) (node (lf 108807751488355205353373736) (lf 82470016352278) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260709) (lf 8191291226307494019142) (lf 3260709) (lf 3260709))) (node (node (lf 91277957943850287122169894) (lf 1080958479173025836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8855446076609772716176) (lf 9150620988537844842550) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1957999) (lf 792716001010696212) (lf 1957999) (lf 1957999)) (lf 3227993)))) (node (node (node (node (lf 155659) (lf 3391845) (lf 155659) (lf 155659)) (node (lf 62125695672337) (lf 981884784928833590) (lf 62125695672337) (lf 62125695672337)) (node (lf 1769668) (lf 1008908577555464250) (lf 1769668) (lf 1769668)) (node (lf 62129722695761) (lf 891809487940616212) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435957263) (lf 138547525812229) (lf 5435957263) (lf 5435957263)) (node (lf 1405154423445192728) (lf 1080990365010231398) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14967070923) (lf 9371981929517390020684) (lf 14967070923) (lf 14967070923)) (node (lf 66527500640313) (lf 1044926379994693664) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 105014031999119) (lf 100064618463286) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 9371954890327439704108) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 9372026973210245202010) (lf 1859747) (lf 1859747)) (node (lf 17249050865) (lf 8191183127821809025072) (lf 17249050865) (lf 17249050865))) (node (node (lf 11879653541) (lf 1026943869403299936) (lf 11879653541) (lf 11879653541)) (node (lf 12249124504285601153092) (lf 7527109351664846848054) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 893027) (lf 127550328954940) (lf 893027) (lf 893027)) (node (lf 3424567) (lf 1153043564893814872) (lf 3424567) (lf 3424567)))) (node (node (node (lf 122887) (lf 3441003) (lf 122887) (lf 122887)) (node (lf 16174686377) (lf 1116994972773449786) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881991) (lf 8412724206189379584058) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445818464107209818288) (lf 936857579513495572) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1466515) (lf 126454441230341) (lf 1466515) (lf 1466515)) (node (lf 11585104751533025091626) (lf 9297942734051098345516) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 52232909938767) (lf 1135026961187029070) (lf 52232909938767) (lf 52232909938767)) (node (lf 1121531562716496056) (lf 127550328635424) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013854883) (lf 1026922978682372154) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 9150404811357684154414) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 9372063005305799114848) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227913) (lf 1153030368606601272) (lf 3227913) (lf 3227913))) (node (node (lf 12550791339) (lf 1080990361923141637) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644899552838074382) (lf 9371864823832450269238) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958091) (lf 936826793187606542) (lf 1958091) (lf 1958091)) (lf 3178821))) (node (node (node (lf 79791760605869320014184452) (lf 3252619) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1507506) (lf 125354929586254) (lf 1507506) (lf 1507506)) (node (lf 1777753) (lf 9372062984415078187066) (lf 1777753) (lf 1777753)) (node (lf 2056371) (lf 999881586956828694) (lf 2056371) (lf 2056371))) (node (node (lf 7896026202252887867526) (lf 963864887317676076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292319) (lf 8855274919476792344620) (lf 12819292319) (lf 12819292319)) (node (lf 1008928926708973726) (lf 8265123247394833252438) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 14020088513050138345532) (lf 1044953867785797664) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1368103) (lf 1135019265344110668) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 8412634127599762243630) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755045) (lf 9298276037806919712880) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227927) (lf 1153030369009254462) (lf 3227927) (lf 3227927))) (node (node (lf 15906250925) (lf 1144052852273938439) (lf 15906250925) (lf 15906250925)) (node (lf 123709085556937) (lf 9298140897932261146678) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389500973) (lf 936826793993306126) (lf 8389500973) (lf 8389500973)) (lf 3408207))) (node (node (node (lf 1679533) (lf 3359103) (lf 1679533) (lf 1679533)) (node (lf 105015777091735) (lf 1035947771666677850) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762043081) (lf 8412697194487219961932) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986798679) (lf 936831192039817238) (lf 7986798679) (lf 7986798679))) (node (node (lf 14564139161) (lf 819750798753185838) (lf 14564139161) (lf 14564139161)) (node (lf 17248493745) (lf 1135001672419491884) (lf 17248493745) (lf 17248493745)) (node (lf 12986944728738600452128) (lf 9298276023513268551766) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 9445881521099734106302) (lf 855775192826740774) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8486322024707295297670) (lf 1035945568885194757) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638077641) (lf 9150566940944269787182) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404873) (lf 96763667415072) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227943) (lf 999907975236386886) (lf 3227943) (lf 3227943))) (node (node (lf 105015240155303) (lf 819750800296689710) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107586627) (lf 9298239977124063477814) (lf 6107586627) (lf 6107586627)) (node (lf 7584210991) (lf 1044917583901540372) (lf 7584210991) (lf 7584210991)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702701) (lf 1080963976731164726) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721031) (lf 1116994970222968890) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488510795824) (lf 1044931877552914452) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187983) (lf 100066162434102) (lf 1187983) (lf 1187983)) (node (lf 1515703) (lf 1117024659587399792) (lf 1515703) (lf 1515703)) (node (lf 68725718605901) (lf 9298276018015710412876) (lf 68725718605901) (lf 68725718605901)) (node (lf 113643491687329514818043960) (lf 936845484885409824) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 158331889188880) (lf 1026920779659116598) (lf 158331889188880) (lf 158331889188880)) (node (lf 13758931139) (lf 9298185928430976794668) (lf 13758931139) (lf 13758931139)) (node (lf 107598678076773038304280612) (lf 8486529217773582450784) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 17249018081) (lf 1153029268558086192) (lf 17249018081) (lf 17249018081))) (node (node (lf 15637815465) (lf 1117015861950873696) (lf 15637815465) (lf 15637815465)) (node (lf 14027432133) (lf 9150422830154240180278) (lf 14027432133) (lf 14027432133)) (node (lf 909387) (lf 140750776721478) (lf 909387) (lf 909387)) (node (lf 3309881) (lf 1153049062854688862) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1171591) (lf 3285391) (lf 1171591) (lf 1171591)) (node (lf 3959873587) (lf 963882481047224396) (lf 3959873587) (lf 3959873587)) (node (lf 119311441649815) (lf 9298167921729048674362) (lf 119311441649815) (lf 119311441649815)) (node (lf 958563) (lf 114355383959572) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 138549069316101) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 8043600165833586163756) (lf 68723570860077) (lf 68723570860077)) (node (lf 12913288357932668993614) (lf 1135030259721961550) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 1007707) (lf 140750239547424) (lf 1007707) (lf 1007707))) (node (node (lf 10773096719422698307588) (lf 1116994971229945914) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 98531217821735768226848774) (lf 7896044228741662457902) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777063) (lf 9371981942711529554020) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162383) (lf 140750642249788) (lf 3162383) (lf 3162383))) (node (node (lf 26941055131685) (lf 1135033558256893957) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843434573) (lf 1035927976699084854) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056363) (lf 1153011674090078222) (lf 2056363) (lf 2056363)) (lf 3342661))) (node (node (node (lf 1646727) (lf 3449251) (lf 1646727) (lf 1646727)) (node (lf 1499191) (lf 138549069316174) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 1026932871938031692) (lf 66526426882073) (lf 66526426882073)) (node (lf 1126035161941164210) (lf 1153012774138593302) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1677910037) (lf 1026915279751708677) (lf 1677910037) (lf 1677910037)) (node (lf 17114325151) (lf 8265060173910305767468) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 9371927891819419615318) (lf 1843297) (lf 1843297)) (node (lf 17181942010) (lf 1044957166320730144) (lf 17181942010) (lf 17181942010))) (node (node (lf 88859811084653856798556166) (lf 123154362794062) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 9371864819434403758126) (lf 7047028805) (lf 7047028805)) (node (lf 66527500754985) (lf 16845135932) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178785) (lf 1153035866567475262) (lf 3178785) (lf 3178785))) (node (node (lf 26941189349415) (lf 837764099294576684) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178579089) (lf 9150593966940080570422) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177933) (lf 8191327224318187470862) (lf 16175177933) (lf 16175177933)) (lf 3244369))) (node (node (node (lf 9961448974183116652550) (lf 3473791) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015642841239) (lf 1144034162723766362) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885001) (lf 9371927886321861476428) (lf 16711885001) (lf 16711885001)) (node (lf 16712130791) (lf 8560262110191096102934) (lf 16712130791) (lf 16712130791))) (node (node (lf 1794207) (lf 963865986829303854) (lf 1794207) (lf 1794207)) (node (lf 17181425840) (lf 9150548925446248644652) (lf 17181425840) (lf 17181425840)) (node (lf 141302345441489) (lf 8855446081551400173658) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304359002361) (lf 8191210143922015158310) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 3825541159) (lf 1117010363385823239) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 8855446057362144362542) (lf 6107537483) (lf 6107537483)) (node (lf 132506789388457) (lf 138004279394336) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457325) (lf 1153049061244076102) (lf 3457325) (lf 3457325))) (node (node (lf 131403519221903) (lf 963865988372807726) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728707) (lf 9372080996614564446262) (lf 1728707) (lf 1728707)) (node (lf 8523735119) (lf 114354578259988) (lf 8523735119) (lf 8523735119)) (lf 3490139)))) (node (node (node (node (lf 1335443) (lf 3506535) (lf 1335443) (lf 1335443)) (node (lf 11879702673) (lf 918836589168787514) (lf 11879702673) (lf 11879702673)) (node (lf 47834326425623) (lf 8855401027962940342330) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507057660081) (lf 114354578489364) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1712273) (lf 112160790339660) (lf 1712273) (lf 1712273)) (node (lf 1515689) (lf 1144050655398183032) (lf 1515689) (lf 1515689)) (node (lf 1567320846489067596) (lf 1008923970718318670) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 136905775456473) (lf 140749299908640) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1297089471455625232) (lf 1135007170716205110) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15369576645) (lf 9150666019036560490540) (lf 15369576645) (lf 15369576645)) (node (lf 128108474179749) (lf 9371972933313251541088) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227907) (lf 1153040263674527792) (lf 3227907) (lf 3227907))) (node (node (lf 3959791659) (lf 1035953265466703877) (lf 3959791659) (lf 3959791659)) (node (lf 44535523139599) (lf 7896125297933001785398) (lf 44535523139599) (lf 44535523139599)) (node (lf 614443) (lf 792711602964168718) (lf 614443) (lf 614443)) (lf 3473723))) (node (node (node (lf 139271) (lf 3457393) (lf 139271) (lf 139271)) (node (lf 1466515) (lf 1035940075085283404) (lf 1466515) (lf 1466515)) (node (lf 135804653068439) (lf 9150611983537613340730) (lf 135804653068439) (lf 135804653068439)) (node (lf 974931) (lf 127550328897556) (lf 974931) (lf 974931))) (node (node (lf 84023517546404981246148614) (lf 139648581034110) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823216705591) (lf 8855256905078282829868) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862871) (lf 1117019159478976590) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056411) (lf 108857825738784) (lf 2056411) (lf 2056411))) (node (node (lf 10773348923201055662084) (lf 963882479503720524) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 963880284776317062) (lf 8486340039101441851438) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 135805189808295) (lf 9298276031209849946212) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178773) (lf 999913472794427452) (lf 3178773) (lf 3178773))) (node (node (lf 90673421238059478307651620) (lf 1117024658043895920) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62128917192783) (lf 1144014369366589494) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194661) (lf 7674638246268285353998) (lf 7584194661) (lf 7584194661)) (lf 3260743))) (node (node (node (lf 1384601) (lf 3219847) (lf 1384601) (lf 1384601)) (node (lf 31339772698647) (lf 1026938373388664918) (lf 31339772698647) (lf 31339772698647)) (node (lf 12691900407449987383320) (lf 8043744298613848326220) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2023543) (lf 1153022669743390742) (lf 2023543) (lf 2023543))) (node (node (lf 2214797333) (lf 1035922481355735084) (lf 2214797333) (lf 2214797333)) (node (lf 105015642808479) (lf 9298077842039919706156) (lf 105015642808479) (lf 105015642808479)) (node (lf 53332690018337) (lf 9371954913417183887446) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093884496544902529086) (lf 1153018272636338212) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 127005875314855) (lf 131950455947342) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512069) (lf 1080959575597367342) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642313) (lf 6644269076) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326241) (lf 1153040265016705092) (lf 3326241) (lf 3326241))) (node (node (lf 34637904994319) (lf 981879287370694700) (lf 34637904994319) (lf 34637904994319)) (node (lf 1008921229187940496) (lf 8855464076158700388406) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 15906676909) (lf 8560289127390813863950) (lf 15906676909) (lf 15906676909)) (lf 3473751))) (node (node (node (lf 96217938927759) (lf 94567060045829) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010591510958326464662) (lf 1117015863494377568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9150593986187843141784) (lf 9298167931624653324364) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114783959) (lf 1153049058022850582) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698373279) (lf 1035923578652311557) (lf 14698373279) (lf 14698373279)) (node (lf 4765294659) (lf 8855419034664868462636) (lf 4765294659) (lf 4765294659)) (node (lf 140752589619408) (lf 8855464095949909688410) (lf 140752589619408) (lf 140752589619408)) (node (lf 141304358969569) (lf 936839988132839462) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 7046766629) (lf 1008926172358901850) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 9298185929530488422446) (lf 14698504387) (lf 14698504387)) (node (lf 136905372803241) (lf 101161714024504) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440943) (lf 999913472794525776) (lf 3440943) (lf 3440943))) (node (node (lf 8781442908838841073806) (lf 1080959578684653614) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134419) (lf 8265060181606887161914) (lf 14430134419) (lf 14430134419)) (node (lf 17114734831) (lf 1044925280483049492) (lf 17114734831) (lf 17114734831)) (lf 3162463))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 548869) (lf 548869)) (node (lf 62125695688749) (lf 918834390145531958) (lf 62125695688749) (lf 62125695688749)) (node (lf 1769682) (lf 9298077849736501100602) (lf 1769682) (lf 1769682)) (node (lf 1974385) (lf 96761050169364) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 125353386082309) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 1117018062517633124) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191374922) (lf 9298185946023162839116) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9372063017957162926262) (lf 792724797103849504) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12819095695) (lf 1144009971924451374) (lf 12819095695) (lf 12819095695)) (node (lf 14161600707) (lf 8855446056262632734764) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 9298194960918998990938) (lf 1876195) (lf 1876195)) (node (lf 141304224751857) (lf 140748629180454) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11879653543) (lf 1117012563415990362) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947140) (lf 9372026949020989390894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579047833768) (lf 118753900298300) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260721) (lf 1153049061915164752) (lf 3260721) (lf 3260721)))) (node (node (node (lf 303109) (lf 3342697) (lf 303109) (lf 303109)) (node (lf 11879686289) (lf 1026922980225876026) (lf 11879686289) (lf 11879686289)) (node (lf 103367511405016791359471638) (lf 9150566947541339553850) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9445818464107210014928) (lf 140750239547412) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1237139) (lf 119857371734106) (lf 1237139) (lf 1237139)) (node (lf 1531963) (lf 8264925065921484406828) (lf 1531963) (lf 1531963)) (node (lf 53332690001999) (lf 1035947767908483150) (lf 53332690001999) (lf 53332690001999)) (node (lf 1153058410315186392) (lf 118753161871392) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 11476967587) (lf 981886982408585274) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 819750794927980590) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 9298240000213807661152) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 140749836877880) (lf 3383707) (lf 3383707))) (node (node (lf 11611234467) (lf 1135032458745249797) (lf 11611234467) (lf 11611234467)) (node (lf 52232104501263) (lf 8855355989767643299894) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941707) (lf 8191029986742780477454) (lf 1941707) (lf 1941707)) (lf 3309885))) (node (node (node (lf 598033) (lf 3473779) (lf 598033) (lf 598033)) (node (lf 12550824083) (lf 117658348077134) (lf 12550824083) (lf 12550824083)) (node (lf 9076770979996205891734) (lf 9150666026733141884986) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 111830139851395718072385586) (lf 792716001010778134) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118209782210711) (lf 918828891043889196) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325087) (lf 8264979109117012951084) (lf 12819325087) (lf 12819325087)) (node (lf 140202699612319) (lf 1135043453861691470) (lf 140202699612319) (lf 140202699612319)) (node (lf 14020088513050675347548) (lf 999913472794427424) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15369314469) (lf 1080976069815566412) (lf 15369314469) (lf 15369314469)) (node (lf 1646665) (lf 7896125293534955274286) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 9372026979807314968678) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326229) (lf 17180622908) (lf 3326229) (lf 3326229))) (node (node (lf 11611234469) (lf 1135043454599921784) (lf 11611234469) (lf 11611234469)) (node (lf 101553310987325458780586000) (lf 8412697182392592056374) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7315693645) (lf 1153029266276384782) (lf 7315693645) (lf 7315693645)) (lf 3490125))) (node (node (node (lf 5033287691) (lf 3473789) (lf 5033287691) (lf 5033287691)) (node (lf 93696104703966975552176150) (lf 1144031963700510806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622509769) (lf 9150548943038434689100) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800679) (lf 8191246163922941165590) (lf 8523800679) (lf 8523800679))) (node (node (lf 5973155865) (lf 1135001672419213319) (lf 5973155865) (lf 5973155865)) (node (lf 12819308721) (lf 1035922479140945964) (lf 12819308721) (lf 12819308721)) (node (lf 53332287299617) (lf 9150666042126304673878) (lf 53332287299617) (lf 53332287299617)) (node (lf 140204310257855) (lf 8191147093527231856678) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8486285992611741450374) (lf 1008923973335646294) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 9150548926545760272430) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404901) (lf 1130517865746268182) (lf 132506789404901) (lf 132506789404901)) (node (lf 3309861) (lf 1153035867104346182) (lf 3309861) (lf 3309861))) (node (node (lf 91277957943849737030778894) (lf 1116987276192055340) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 9298194941127789690934) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 828744798566531092) (lf 7584211047) (lf 7584211047)) (lf 3277145)))) (node (node (node (node (lf 286731) (lf 3424613) (lf 286731) (lf 286731)) (node (lf 11215841098488869093392) (lf 1008906382693105718) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 1026922976333381690) (lf 1761367) (lf 1761367)) (node (lf 62129454063665) (lf 936845484885409812) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288604689) (lf 94568604295212) (lf 3288604689) (lf 3288604689)) (node (lf 11511308765289750265880) (lf 1117019162029260902) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1126021967331868874) (lf 9150666036628746534988) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 13872496543863466164312) (lf 140748628738080) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 122606218043535) (lf 963870384875814966) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953832472922519257092) (lf 8486529189186280128556) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876069) (lf 9298276025712291807322) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 1153022671488221232) (lf 17249050849) (lf 17249050849))) (node (node (lf 12416524453) (lf 1035951066443415557) (lf 12416524453) (lf 12416524453)) (node (lf 14027432139) (lf 8264979114614571089974) (lf 14027432139) (lf 14027432139)) (node (lf 893003) (lf 17180680252) (lf 893003) (lf 893003)) (node (lf 3473719) (lf 1153049062452035672) (lf 3473719) (lf 3473719)))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 16174686353) (lf 1135009371282964538) (lf 16174686353) (lf 16174686353)) (node (lf 135804653084887) (lf 8486511182484352008250) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445818464106941382832) (lf 999907975236206612) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1728659) (lf 126454441500774) (lf 1728659) (lf 1728659)) (node (lf 11585104750433446281258) (lf 7527091331768779194412) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 69825364451415) (lf 1144034160575987790) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153058409375531192) (lf 17180360736) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 12013887651) (lf 1035930175722176517) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 9297978763947629002798) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 9372081019704308629600) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260681) (lf 936849883737489464) (lf 3260681) (lf 3260681))) (node (node (lf 12550758563) (lf 1080990363466727526) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 981884780365332534) (lf 1712209) (lf 1712209)) (node (lf 1958059) (lf 999877188910317582) (lf 1958059) (lf 1958059)) (lf 3195205))) (node (node (node (lf 1187975) (lf 3375481) (lf 1187975) (lf 1187975)) (node (lf 12349489316) (lf 126454441230414) (lf 12349489316) (lf 12349489316)) (node (lf 53332287348809) (lf 9372080998813587701818) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859795) (lf 1044917583901622294) (lf 1859795) (lf 1859795))) (node (node (lf 7896026205551489900678) (lf 981879285827190828) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 17114325175) (lf 918828887218683948) (lf 17114325175) (lf 17114325175)) (node (lf 1144037465621479582) (lf 8855419057754612645974) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 114852565098911132447113276) (lf 140751984590880) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 56628540153895) (lf 1144026464598868044) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047028807) (lf 8855355985369596788782) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 9372063014101892137072) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277079) (lf 936853182272372798) (lf 3277079) (lf 3277079))) (node (node (lf 15906218149) (lf 1144052852877934716) (lf 15906218149) (lf 15906218149)) (node (lf 132505178579145) (lf 9371927874227233570870) (lf 132505178579145) (lf 132505178579145)) (node (lf 7315497005) (lf 8191291195521168441358) (lf 7315497005) (lf 7315497005)) (lf 3440975))) (node (node (node (lf 13691617424) (lf 3383707) (lf 13691617424) (lf 13691617424)) (node (lf 101717107859607) (lf 1080983767940464730) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 8855419052257054507084) (lf 15101272265) (lf 15101272265)) (node (lf 7986798647) (lf 8191291199919214952470) (lf 7986798647) (lf 7986798647))) (node (node (lf 118759605084310) (lf 837765197262700590) (lf 118759605084310) (lf 118759605084310)) (node (lf 12752191664) (lf 1144008871808450604) (lf 12752191664) (lf 12752191664)) (node (lf 123710025179345) (lf 9372062999808240975958) (lf 123710025179345) (lf 123710025179345)) (node (lf 9445881521099733975230) (lf 140748628918310) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1384489) (lf 1035945571099918422) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 9298140893534214635566) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404841) (lf 96765278027808) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260711) (lf 140750776664134) (lf 3260711) (lf 3260711))) (node (node (lf 97318524477583) (lf 837765198806204462) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586579) (lf 9372026953419035902006) (lf 6107586579) (lf 6107586579)) (node (lf 8523735143) (lf 140747554865172) (lf 8523735143) (lf 8523735143)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 132503030849709) (lf 1116992773750194230) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775720983) (lf 1135009369000886330) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507192074449) (lf 140749299908628) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456911) (lf 102265185058821) (lf 11879456911) (lf 11879456911)) (node (lf 12416639145) (lf 1135039058096914544) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057741) (lf 9372062994310682837068) (lf 68725987057741) (lf 68725987057741)) (node (lf 13872496543862660726840) (lf 96763197653024) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1297089471455625232) (lf 1035927978913873974) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15369543875) (lf 9371972904725949218860) (lf 15369543875) (lf 15369543875)) (node (lf 107598382910851810972958756) (lf 8855464099248444571744) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 17248952545) (lf 1153030368069730352) (lf 17248952545) (lf 17248952545))) (node (node (lf 15637881001) (lf 1135030259721961477) (lf 15637881001) (lf 15637881001)) (node (lf 15906513101) (lf 9297996782744185028662) (lf 15906513101) (lf 15906513101)) (node (lf 909355) (lf 999913473130086480) (lf 909355) (lf 909355)) (lf 3359035))) (node (node (node (lf 1237127) (lf 3375473) (lf 1237127) (lf 1237127)) (node (lf 1499315) (lf 981896879556739148) (lf 1499315) (lf 1499315)) (node (lf 135804250415255) (lf 9371954898024021098554) (lf 135804250415255) (lf 135804250415255)) (node (lf 958547) (lf 999913472794427412) (lf 958547) (lf 958547))) (node (node (lf 47832447000599) (lf 138549069316103) (lf 47832447000599) (lf 47832447000599)) (node (lf 173731159187500) (lf 8264961094718503436332) (lf 173731159187500) (lf 173731159187500)) (node (lf 123710025195735) (lf 1144037459110920270) (lf 123710025195735) (lf 123710025195735)) (node (lf 1007675) (lf 936856480001851424) (lf 1007675) (lf 1007675))) (node (node (lf 88255274378863047984037892) (lf 1135009369739460666) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 8043618181331607306286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805324288167) (lf 9150666049822886068324) (lf 135805324288167) (lf 135805324288167)) (node (lf 3244303) (lf 140750776483900) (lf 3244303) (lf 3244303))) (node (node (lf 33538124898341) (lf 1135033558995271782) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523155985) (lf 1080963973643878454) (lf 44535523155985) (lf 44535523155985)) (node (lf 1663147) (lf 7010510423617259749390) (lf 1663147) (lf 1663147)) (lf 3162439))) (node (node (node (lf 1253521) (lf 3473785) (lf 1253521) (lf 1253521)) (node (lf 31339772796967) (lf 139648580960334) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769369) (lf 1080976068271784012) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389599349) (lf 8191147084731138834454) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797335) (lf 1026915279751708679) (lf 2214797335) (lf 2214797335)) (node (lf 105015911309487) (lf 8412634126500250615852) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690051153) (lf 8855446079352376918102) (lf 53332690051153) (lf 53332690051153)) (node (lf 16980590828) (lf 140752387293216) (lf 16980590828) (lf 16980590828))) (node (node (lf 88859811120682653817520134) (lf 125353386082382) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 981880382318821422) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642341) (lf 78071969841166) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211553) (lf 140750239793214) (lf 3211553) (lf 3211553))) (node (node (lf 26941189349391) (lf 918828892587393068) (lf 26941189349391) (lf 26941189349391)) (node (lf 132506252353737) (lf 9298167919530025418806) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177901) (lf 1153040261392826382) (lf 16175177901) (lf 16175177901)) (lf 3260753))) (node (node (node (lf 9961593089371192508422) (lf 3506559) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 100617327796375) (lf 1026943870946803808) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711884953) (lf 8412724216084984234060) (lf 16711884953) (lf 16711884953)) (node (lf 16712130775) (lf 1153040261929697302) (lf 16712130775) (lf 16712130775))) (node (node (lf 1532051) (lf 981880385338818606) (lf 1532051) (lf 1532051)) (node (lf 140750240546992) (lf 9298122878036193493036) (lf 140750240546992) (lf 140750240546992)) (node (lf 123709958062288) (lf 9150593986731289870426) (lf 123709958062288) (lf 123709958062288)) (node (lf 141304359002353) (lf 1153025969352065062) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 7046766631) (lf 1117010364392734806) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 9150593962542034059310) (lf 6107553867) (lf 6107553867)) (node (lf 136904835899593) (lf 90166597746724) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522861) (lf 8191327260602071187536) (lf 3522861) (lf 3522861))) (node (node (lf 105015105872015) (lf 981880386882322478) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 918836583800078394) (lf 1728659) (lf 1728659)) (node (lf 8523735087) (lf 127550328406036) (lf 8523735087) (lf 8523735087)) (lf 3539291)))) (node (node (node (node (lf 1597587) (lf 3539303) (lf 1597587) (lf 1597587)) (node (lf 16174686383) (lf 102265185222714) (lf 16174686383) (lf 16174686383)) (node (lf 52232641372183) (lf 9150548933142830039098) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303419314385) (lf 127550328635412) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14027202705) (lf 10604306510) (lf 14027202705) (lf 14027202705)) (node (lf 1515673) (lf 1144052854421438588) (lf 1515673) (lf 1515673)) (node (lf 1826911) (lf 1080981565829988430) (lf 1826911) (lf 1826911)) (node (lf 141303956185305) (lf 936849882931986464) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1297089471455625232) (lf 1144014369970962486) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15369609413) (lf 9298239971626505338924) (lf 15369609413) (lf 15369609413)) (node (lf 1062977070778040516) (lf 8855473106447699329120) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3293443) (lf 140749300269104) (lf 3293443) (lf 3293443))) (node (node (lf 3959808043) (lf 1035953267681312868) (lf 3959808043) (lf 3959808043)) (node (lf 52232238784583) (lf 8043699250522946633782) (lf 52232238784583) (lf 52232238784583)) (node (lf 109412288176133264657432618) (lf 936826793187508238) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3506491))) (node (node (node (lf 204807) (lf 3482023) (lf 204807) (lf 204807)) (node (lf 12550856883) (lf 1080976071359070284) (lf 12550856883) (lf 12550856883)) (node (lf 135804116066455) (lf 8855473085556978401338) (lf 135804116066455) (lf 135804116066455)) (node (lf 974899) (lf 17180622868) (lf 974899) (lf 974899))) (node (node (lf 10256777044238889312262) (lf 783720902222528556) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 69823216705583) (lf 9150404810258172526636) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025162911) (lf 1135033558256894030) (lf 123710025162911) (lf 123710025162911)) (node (lf 2056379) (lf 999907975236206624) (lf 2056379) (lf 2056379))) (node (node (lf 11611185315) (lf 981896878013235276) (lf 11611185315) (lf 11611185315)) (node (lf 1035937878814244998) (lf 8855274920576303972398) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870068535266394310) (lf 9372063007504822370404) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195157) (lf 140751447654460) (lf 3195157) (lf 3195157))) (node (node (lf 11068532859376786292772) (lf 1135039055815114757) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53331750412305) (lf 8412679167994082541622) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389533805) (lf 1153018271159943182) (lf 8389533805) (lf 8389533805)) (lf 3342663))) (node (node (node (lf 1646745) (lf 3375485) (lf 1646745) (lf 1646745)) (node (lf 34638307680279) (lf 1035945572643422294) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272279) (lf 8265105227498765598796) (lf 15101272279) (lf 15101272279)) (node (lf 8523817079) (lf 855766396733718550) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410069) (lf 1080958476085460997) (lf 3825410069) (lf 3825410069)) (node (lf 140200551833775) (lf 9371864818334892130348) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332689952801) (lf 8855464093750886432854) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093884496544902398014) (lf 140748494700580) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 127005338427555) (lf 136348502523982) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399367) (lf 1116988373153202222) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642281) (lf 138002668584980) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 140750642446404) (lf 3178789) (lf 3178789))) (node (node (lf 25841409253391) (lf 1008900885134966828) (lf 25841409253391) (lf 25841409253391)) (node (lf 1080978823225868432) (lf 9150611981338590085174) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16980484301) (lf 1153043559927758862) (lf 16980484301) (lf 16980484301)) (lf 3490135))) (node (node (node (lf 783713206245908614) (lf 95666571689989) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9076653869361651925158) (lf 1135030262003892320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 9371954907919625748556) (lf 1794139) (lf 1794139)) (node (lf 17114783927) (lf 792723697592205344) (lf 17114783927) (lf 17114783927))) (node (node (lf 119859250970770) (lf 1035923580867362862) (lf 119859250970770) (lf 119859250970770)) (node (lf 5570601027) (lf 9150566939844758159404) (lf 5570601027) (lf 5570601027)) (node (lf 827491) (lf 9150612001129799385178) (lf 827491) (lf 827491)) (node (lf 17249067257) (lf 8191291208715307974694) (lf 17249067257) (lf 17249067257))) (node (node (lf 3825606697) (lf 1026940570868416602) (lf 3825606697) (lf 3825606697)) (node (lf 119860459299010) (lf 9371972905825460846638) (lf 119860459299010) (lf 119860459299010)) (node (lf 9150666052579048063176) (lf 104460248924220) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3457327) (lf 1044949469739319376) (lf 3457327) (lf 3457327))) (node (node (lf 8781505959783715651726) (lf 1116988375703683118) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14698569923) (lf 8412634134196832010298) (lf 14698569923) (lf 14698569923)) (node (lf 16175194287) (lf 828753594659684372) (lf 16175194287) (lf 16175194287)) (lf 3318163))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 62125695688745) (lf 100066161967158) (lf 62125695688745) (lf 62125695688745)) (node (lf 14497235140) (lf 9371864826031473524794) (lf 14497235140) (lf 14497235140)) (node (lf 62129856913489) (lf 855780690384781332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2214731791) (lf 131950455947269) (lf 2214731791) (lf 2214731791)) (node (lf 66524279136297) (lf 1135032461027147876) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696389844703002698) (lf 9371972922318135263308) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2039929) (lf 936839987327189024) (lf 2039929) (lf 2039929))) (node (node (lf 14966579343) (lf 837769595309211702) (lf 14966579343) (lf 14966579343)) (node (lf 14161633475) (lf 9150593961442522431532) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 9150666044325327929434) (lf 1892579) (lf 1892579)) (node (lf 17249050873) (lf 1153043561538371622) (lf 17249050873) (lf 17249050873))) (node (node (lf 12416524455) (lf 1135026961925505114) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386436) (lf 9372062977818008420398) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150666052578913616040) (lf 6644531260) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3309873) (lf 1044953867785830488) (lf 3309873) (lf 3309873)))) (node (node (node (lf 565253) (lf 3359083) (lf 565253) (lf 565253)) (node (lf 16174686381) (lf 1035930179480633402) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215052822) (lf 9298140900131284402234) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445818464107210014896) (lf 1044942872669356052) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013723795) (lf 123155906617440) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665770) (lf 8412499018511429255212) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701911) (lf 1080983764853276750) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315186360) (lf 6174507040) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013838499) (lf 1008908577555300357) (lf 12013838499) (lf 12013838499)) (node (lf 47834057990211) (lf 8264961095818015064110) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731273252903) (lf 9372026976508780085344) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178761) (lf 7674737348549831868472) (lf 3178761) (lf 3178761))) (node (node (lf 12550774955) (lf 1135032459483644004) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929465414) (lf 9150503894947532996662) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941675) (lf 1153003977508569102) (lf 1941675) (lf 1941675)) (lf 3350935))) (node (node (node (lf 598041) (lf 3506547) (lf 598041) (lf 598041)) (node (lf 12416606373) (lf 119857371365454) (lf 12416606373) (lf 12416606373)) (node (lf 9076798002144061472918) (lf 9298239979323086733370) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023635) (lf 828744798566613014) (lf 2023635) (lf 2023635))) (node (node (lf 6715326495144419672198) (lf 94567060324396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 17114325179) (lf 8412553061706957799468) (lf 17114325179) (lf 17114325179)) (node (lf 140202699579551) (lf 1144050653250650190) (lf 140202699579551) (lf 140202699579551)) (node (lf 14020088513050675347516) (lf 1044949469739221024) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15369347237) (lf 1117004866834595916) (lf 15369347237) (lf 15369347237)) (node (lf 4899528773) (lf 8043699246124900122670) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 9298276032309361573990) (lf 1908841) (lf 1908841)) (node (lf 3162391) (lf 140752387293244) (lf 3162391) (lf 3162391))) (node (node (lf 11879686309) (lf 1144050653854679160) (lf 11879686309) (lf 11879686309)) (node (lf 101553901283135817486237712) (lf 8855419040162426601526) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7315693613) (lf 891790797719519246) (lf 7315693613) (lf 7315693613)) (lf 3539277))) (node (node (node (lf 1417361) (lf 3506557) (lf 1417361) (lf 1417361)) (node (lf 93696104730988573316399126) (lf 1008926173902405722) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930391) (lf 9298122895628379537484) (lf 136904298930391) (lf 136904298930391)) (node (lf 8523800663) (lf 8560181045397803286550) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416393367) (lf 1135001673158066220) (lf 12416393367) (lf 12416393367)) (node (lf 17248542905) (lf 1080958476085739564) (lf 17248542905) (lf 17248542905)) (node (lf 12986944728738600517712) (lf 9298239994716249522262) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140203773386943) (lf 1153018272770555942) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8486322021408760414342) (lf 1026938369496236037) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638012101) (lf 8265123225404600696878) (lf 15638012101) (lf 15638012101)) (node (lf 136904835916005) (lf 140754333909014) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162407) (lf 8191327255104513048646) (lf 3162407) (lf 3162407))) (node (node (lf 97318524510375) (lf 1135001674701570092) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107619411) (lf 9371981917422762115126) (lf 6107619411) (lf 6107619411)) (node (lf 8523751535) (lf 936831191234035732) (lf 8523751535) (lf 8523751535)) (lf 3293529)))) (node (node (node (node (lf 548875) (lf 3457381) (lf 548875) (lf 548875)) (node (lf 91882494582086001678942224) (lf 1026920781202620470) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106587207) (lf 1035930175722340410) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577312605488510992464) (lf 96763197653012) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436088337) (lf 95668115922990) (lf 5436088337) (lf 5436088337)) (node (lf 11511308765289750265880) (lf 1135033560538775654) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332555817037) (lf 9298239989218691383372) (lf 53332555817037) (lf 53332555817037)) (node (lf 13872496543863466164280) (lf 96761050169376) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122608365592719) (lf 981884783385329718) (lf 122608365592719) (lf 122608365592719)) (node (lf 97926681079912863791333380) (lf 8855464070661142249516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 9372063002007264231514) (lf 57731139018789) (lf 57731139018789)) (node (lf 141303956250849) (lf 140749300006960) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 15637749925) (lf 1035951068658057312) (lf 15637749925) (lf 15637749925)) (node (lf 13758980293) (lf 8412553067204515938358) (lf 13758980293) (lf 13758980293)) (node (lf 892971) (lf 17181925436) (lf 892971) (lf 892971)) (node (lf 3522871) (lf 140752387293276) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3506539) (lf 319495) (lf 319495)) (node (lf 8855234388183685070992) (lf 1144016570537721914) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122610110881943) (lf 8855446063959214129210) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445818463007429755056) (lf 1044943972181000212) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1243006692703223812) (lf 131951999639664) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11585104751532957909034) (lf 819749695416352812) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451407) (lf 1080987063388209230) (lf 69825364451407) (lf 69825364451407)) (node (lf 1024123) (lf 936853181466918944) (lf 1024123) (lf 1024123))) (node (node (lf 8338730055520019054755) (lf 1035930175722176519) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 7527109347266800336942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563297027211302) (lf 8855473108646722584676) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293449) (lf 1153035866164822072) (lf 3293449) (lf 3293449))) (node (node (lf 837765199746654370) (lf 1117019159478976517) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 44535523156041) (lf 1008906378532208694) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859787) (lf 1044913185855111182) (lf 1859787) (lf 1859787)) (lf 3227973))) (node (node (node (lf 1253511) (lf 3408249) (lf 1253511) (lf 1253511)) (node (lf 1458340) (lf 131951999451214) (lf 1458340) (lf 1458340)) (node (lf 66526963769431) (lf 963882476215320652) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859763) (lf 140747554947094) (lf 1859763) (lf 1859763))) (node (node (lf 7896026205551422750854) (lf 1008900880973791237) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819226783) (lf 7896125292435443646508) (lf 12819226783) (lf 12819226783)) (node (lf 1144037465621446814) (lf 9150566962934502342742) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 140754468946156) (lf 127550328897568) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 56628540203047) (lf 117656804573262) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416069) (lf 9150503890549486485550) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243881) (lf 9372081028500401651824) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293463) (lf 8191291221909447508030) (lf 3293463) (lf 3293463))) (node (node (lf 1062946280693907620) (lf 783720903766032428) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353741) (lf 8412724203990356328502) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175177957) (lf 8560226076996030562318) (lf 16175177957) (lf 16175177957)) (lf 3457359))) (node (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 135802102669479) (lf 1117012564959494234) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950553) (lf 9150566957436944203852) (lf 16711950553) (lf 16711950553)) (node (lf 7986667575) (lf 8560226081394077073430) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302675) (lf 918829990555516974) (lf 1302675) (lf 1302675)) (node (lf 140750240546992) (lf 8412679162496524402732) (lf 140750240546992) (lf 140750240546992)) (node (lf 141302345490649) (lf 9372081014206750490710) (lf 141302345490649) (lf 141302345490649)) (node (lf 9445881521099197104318) (lf 7305766428382346068006) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2751782949) (lf 1080981567373705302) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 9371927869829187059758) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 6644269088) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309863) (lf 8560289158177139441734) (lf 3309863) (lf 3309863))) (node (node (lf 131403519221927) (lf 918829992099020846) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761491) (lf 9298276005921082507318) (lf 1761491) (lf 1761491)) (node (lf 7449927759) (lf 96760244731924) (lf 7449927759) (lf 7449927759)) (lf 3440987)))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 11879702697) (lf 1135007172259708982) (lf 11879702697) (lf 11879702697)) (node (lf 48934106488855) (lf 1144016568389845050) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507191877809) (lf 936849882931986452) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940559) (lf 102265185058823) (lf 14026940559) (lf 14026940559)) (node (lf 12416639129) (lf 1144046257351671920) (lf 12416639129) (lf 12416639129)) (node (lf 1567305453124927564) (lf 9372081008709192351820) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 13872496542763149099064) (lf 999895880608120864) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 158336117121048) (lf 1080963975187660854) (lf 158336117121048) (lf 158336117121048)) (node (lf 13758963909) (lf 8855473077860397006892) (lf 13758963909) (lf 13758963909)) (node (lf 107598678076771388835266596) (lf 9150612004428334268512) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 9482770506747171700960) (lf 8191291214212866113584) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1400875) (lf 1135030260460388448) (lf 1400875) (lf 1400875)) (node (lf 15906480325) (lf 9371783759039157452854) (lf 15906480325) (lf 15906480325)) (node (lf 811083) (lf 17180680284) (lf 811083) (lf 811083)) (lf 3391803))) (node (node (node (lf 1368199) (lf 3408241) (lf 1368199) (lf 1368199)) (node (lf 1532083) (lf 1008918477321011276) (lf 1532083) (lf 1532083)) (node (lf 122609976631447) (lf 8486529196882861523002) (lf 122609976631447) (lf 122609976631447)) (node (lf 958515) (lf 1044949469739221012) (lf 958515) (lf 958515))) (node (node (lf 10256632912558071889926) (lf 138549069406332) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1564735) (lf 8412535047308448284716) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 1135032458745249870) (lf 140202833862875) (lf 140202833862875)) (node (lf 2072827) (lf 1044942872669356064) (lf 2072827) (lf 2072827))) (node (node (lf 10773348921001831055364) (lf 1144016568994218042) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023060679) (lf 8264979110216524578862) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 9298240002412830916708) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260687) (lf 972891874627551292) (lf 3260687) (lf 3260687))) (node (node (lf 33538393350181) (lf 1144040757645852677) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750412361) (lf 1116992771199713334) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224444023323630321834) (lf 8191102044336818536462) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3211591))) (node (node (node (lf 1384593) (lf 3506553) (lf 1384593) (lf 1384593)) (node (lf 34638441930791) (lf 981902377114878038) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691792317210438467608) (lf 1117004865827618892) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121131109) (lf 1153018271696814102) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825410071) (lf 1026915282100977708) (lf 3825410071) (lf 3825410071)) (node (lf 140200551866551) (lf 8855355984270085161004) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690051105) (lf 9150593984532266614870) (lf 53332690051105) (lf 53332690051105)) (node (lf 2089087) (lf 140753058463776) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120685952419553286) (lf 126450682937349) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047094345) (lf 1008901980485697582) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738633) (lf 140752723230734) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244321) (lf 1153043563148984382) (lf 3244321) (lf 3244321))) (node (node (lf 34637904994343) (lf 94568603828268) (lf 34637904994343) (lf 34637904994343)) (node (lf 132506252353681) (lf 9371954895824997842998) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980484325) (lf 999877188910809102) (lf 16980484325) (lf 16980484325)) (lf 3342673))) (node (node (node (lf 81605370723237347941498886) (lf 3539327) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015642742935) (lf 1035951070201561184) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930377) (lf 8855446073854818779212) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130743) (lf 140747555438614) (lf 16712130743) (lf 16712130743))) (node (node (lf 1794195) (lf 1008901983103090734) (lf 1794195) (lf 1794195)) (node (lf 17181376688) (lf 8265123224305089069100) (lf 17181376688) (lf 17181376688)) (node (lf 140752589668568) (lf 9298167939321234718810) (lf 140752589668568) (lf 140752589668568)) (node (lf 17249067261) (lf 8560181054193896308774) (lf 17249067261) (lf 17249067261))) (node (node (lf 3288670245) (lf 1135024762902249558) (lf 3288670245) (lf 3288670245)) (node (lf 13758980291) (lf 9298167915131978907694) (lf 13758980291) (lf 13758980291)) (node (lf 136904835899561) (lf 91266109374502) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359023) (lf 8560262142076933308496) (lf 3359023) (lf 3359023))) (node (node (lf 7010555477762724118670) (lf 1008901984646594606) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698602707) (lf 7896125300132025040954) (lf 14698602707) (lf 14698602707)) (node (lf 7449731119) (lf 17180131348) (lf 7449731119) (lf 7449731119)) (lf 3195229)))) (node (node (node (node (lf 1597603) (lf 3211625) (lf 1597603) (lf 1597603)) (node (lf 132503030849681) (lf 963872585442574394) (lf 132503030849681) (lf 132503030849681)) (node (lf 65427317907479) (lf 8265123232001670463546) (lf 65427317907479) (lf 65427317907479)) (node (lf 141303419314353) (lf 17180360724) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1204243) (lf 117658348077061) (lf 1204243) (lf 1204243)) (node (lf 2039993) (lf 6862972516317008347180) (lf 2039993) (lf 2039993)) (node (lf 53332690034775) (lf 1117010363385823310) (lf 53332690034775) (lf 53332690034775)) (node (lf 141303956185273) (lf 999900278654697504) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1335331) (lf 918836587625283642) (lf 1335331) (lf 1335331)) (node (lf 1026932878649893058) (lf 9372026947921477763116) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1062977070778040484) (lf 9150621011627589025888) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3416479) (lf 1153043562209460272) (lf 3416479) (lf 3416479))) (node (node (lf 3959775267) (lf 1080989262411497477) (lf 3959775267) (lf 3959775267)) (node (lf 44535523106831) (lf 8265060179407863906358) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958125) (lf 999877188910219278) (lf 1958125) (lf 1958125)) (lf 3522875))) (node (node (node (lf 335879) (lf 3359091) (lf 335879) (lf 335879)) (node (lf 12282388643) (lf 1117004868378099788) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571270) (lf 9150620990736868098106) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811091) (lf 1044957166320730132) (lf 811091) (lf 811091))) (node (node (lf 118207768879251) (lf 837764097751072812) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823216672815) (lf 9297978762848117375020) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862815) (lf 1117024657037197390) (lf 140202833862815) (lf 140202833862815)) (node (lf 2072701) (lf 1044943972181000224) (lf 2072701) (lf 2072701))) (node (node (lf 125905692565667) (lf 1008918475777507404) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466154191170060422) (lf 9150422825756193669166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 9372081021903331885156) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227925) (lf 118753430536252) (lf 3227925) (lf 3227925))) (node (node (lf 11068532865973856059428) (lf 1135039055815114759) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 62128917192781) (lf 8486466144289054965814) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194637) (lf 1153022669206519822) (lf 7584194637) (lf 7584194637)) (lf 3375437))) (node (node (node (lf 1646761) (lf 3391869) (lf 1646761) (lf 1646761)) (node (lf 34638307581975) (lf 1080981568917209174) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384969) (lf 8412679180088710447180) (lf 14564384969) (lf 14564384969)) (node (lf 8121147495) (lf 140747555176470) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893717) (lf 1080958477629521964) (lf 5972893717) (lf 5972893717)) (node (lf 140200551833759) (lf 963864884029276204) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332555800657) (lf 9150611998930776129622) (lf 53332555800657) (lf 53332555800657)) (node (lf 14093884496544365527102) (lf 1153025969217847332) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 127005875298467) (lf 138547525812302) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 1135002771931119662) (lf 14564270279) (lf 14564270279)) (node (lf 108807456308923179341512744) (lf 138004279394324) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195173) (lf 7969930297422576746566) (lf 3195173) (lf 3195173))) (node (node (lf 34637770743823) (lf 1026915283644481580) (lf 34637770743823) (lf 34637770743823)) (node (lf 1080987069898653840) (lf 9298185933928534933558) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16980484269) (lf 1153049057485979662) (lf 16980484269) (lf 16980484269)) (lf 3178841))) (node (node (node (lf 86871083442310) (lf 100064618266629) (lf 86871083442310) (lf 86871083442310)) (node (lf 9076653869361651925142) (lf 1144037461258649696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961290) (lf 8486529206778466173004) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781975) (lf 936838887815544864) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671546511) (lf 1080959577141149742) (lf 10671546511) (lf 10671546511)) (node (lf 13356277955) (lf 9298140892434703007788) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 9298185953719744233562) (lf 843875) (lf 843875)) (node (lf 141304358904033) (lf 8560226090190170095654) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 7046832169) (lf 1035947767908483077) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 8855473078959908634670) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 107758783856700) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522863) (lf 140751447752784) (lf 3522863) (lf 3522863))) (node (node (lf 8781505959783715618958) (lf 1135002774213197870) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698569875) (lf 8486421110491804434490) (lf 14698569875) (lf 14698569875)) (node (lf 17114718439) (lf 936839987327189012) (lf 17114718439) (lf 17114718439)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p32990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc424648298bd20ecc2ce8829074d429640387d0a14703ac0c890a1813a018284fc7a90f3d427610981f8a04b084c0fe478d8f1a206641e88189f4f12fc7d350238b3a40943cd486b8d6a0aec81146db90d61e5435886db0c7a0a9a84dcfbd10b942661f3849f08fd425e4308800a12b21743e4c86d0f9140ae27f902aa12719942f686d8a1230cac2955043900a410a847c31300411b462e8870b0da1423622e84d0a1170d9c03050898d7a1b4a843c759210b404c02550838eae1e464258790905320a443087ca8f271ff43c9508187ce108a83fc5d30c490ac632482b0a0fb179c36c507b8bfa18aa416c82d0b3941e62fd86e8a0ef17f40fc50758cf61ba2839c32b1ee11c7e38f885ea0e30ecc309503b8d660dcc2e4903a8e4b1c9442e86c6a0df06ac2db506d863a0e62833c6b3100a419c821506b8ca21012834c44b0809419e3f586d90e4a18c442e86c4a0cb21b43f550438d66120c240859320851b7e35886dea0c717cc36f50618bf61bba82fc6690db92016357886b10de1c9438f885d0fda417a390c7211009417e24184810b1a18d4362505d814a033a829c5cb20a61b6282dc3f307ea0082223c683018a0a0a220c4470c8e110282cc5f50d6219a415f86daa0af1ac4362877f20ab1ac433285ed0db514be27f852ea0a71dfc365505185b21baa16ec2dd0dd53eb67d686d8904f1c94413859c8ef316740f1882910c21de23f9c7210fe5413e2388060a09b1724249904b895e1ac482486c510ba1c943f5886b1fb9412625783750be61ac431886350db20f7c23f504790c21fb21bbc37700410f7e1ef87eca08b40c443850438c761b62820c5090a16008281fc66709621b623e1c83d0f8540f642f8861106d40b67d188348eef170481686110eee21b441a503b90de1c7c3f6886b0e4a217424986c50c6a11fa81cc5e7206f1ac436d50358d06031413f477fa03221aa391c7230efd40ce3bd903190a6205a817c19d03c540b60cc820503c53eae7d5859ca0570cac2975029903220f43ed50278b3a1fc4812c83d1059408e11982a6a043163c2cd861303aa0ea280fc19d04660aba80ec3f70d06130c06284488db31ac436c501b8fd64066436885c8efb20f43be501782c618040b35015806e058c3008fe6a02720cc39650118482194c054827e8a670bfc19e41ef806e14cc0f78164871f0e3c03641eb806e06140f58162a01f1cf442d8754a01b08dc158500b818e1a0c0645009846a09fa7ccc6811f31401e1ae83dca00b1924328843e885310a42168652a007400c76583571d85400e1ac83551d8d400629b83611fdd3ffe09181489ff300e47fc479785661e5a7fec5050a120c7a7fdc1850306073a7fcc30306753e5e7cb834106b60d741cc4ff782e205fc7454ff5839a0e540364fef806e3fba73ec17f02f639f27f9c037030e0182245c48b0b6d3fc61bc85b68f0705dc0068001036e04cc3c1820c9fdf059c00f833e9fdb0d741f04feb9dae18347644fe98a0e1ae433c86529d230b9c1758e908f071e0c3afc85b0ebd3f9e0c180370246059a7f2c1eb1fc700dc0c281688f6b21643da4fe18d7219c47ed43cb879601827edc60305a21baa7ecc6b70bae1b427e9c2a1054601827e7c36b00c13f363e2859d0e4220ba7dec86d0f29351635882330cd20abc7e286da9a5f3f4c27343df8e3e21ba1ecc3d900b20f7a65cc3b106e20e22644c0c508852c5e5458d451fb63f646a18b1710ba1c943f5886b19712c5e58b8fd91a8635143588c891f9a3ef469785c30d8a12547e74fbd8a0a176c0a385230a3e093c128831b032a08dc7de4fcd8caa19646a08d2f1f9a051c61e8fc1846e093a644cfc10cb234bc28285db028e148c18e8c890b9212543654fbd987a3ef42c24fd9962e3ed62ef86d58d6e1b5258bca8b162e3f627d9c44b1f430c2c2014f9d8a0a147258bcd45162e3e846a18fb51f3a21bc38f87ed09461ac47d94fdf8d06194a7d9c6b709060dcc7d94f9d89461ac47e88f9c9f6b2a2c0798d03091e3ed46444fd78d6e169436a4fa19fae1c9442e8a8b1a8a1ac47d084911fb13e862e586cb05663e8411b8c3c9faf35143f5886b1fae3f6c6a28a8b1a8632e63588cb90be61b6431d80f31a0612442404fdd8d6217cc1ba86d90c7611fa7edc4a919713f5e5458fd71fb303cc6814f9d9a8219747ce4fd78d6e35147d984a310d61fac358848f06e611fc31d8f9c9fab0d943524fd39f461ffa7e8c6b70e0e1b4a7e7c06b19113f361598fcd162d3ef67de86c90d8a0acc2e18b171a5e3f3614f8fcb828e09427dec49519123f041598fbc9f93051c7e3c505063a148a7e0c6c90d8e12542e58c891f7b01ac58b47978d623f04392885d1f7a1e5c38f886f0dba1b7c31885890d8d3ef615486371f793f164378fc390c21e5a7e0c6b10f2a21ac154863d0db93efe1d884e69f7b0aac2c786c69f771af41584fb986ce16127dbc6b10fd61fb4392871f10ba21bc36285890db13ed62488d431f631adc7d84fb399123ec62ee86d49f5f1ac42fa81990db63eb62ce886f1f5721844144fa98caa17243634fa78d721c0c16986ee9f4b08cc1564fa390da21aa7d0c5cb0d8a19546a08f9f853e092a7cec6d90be632e27cdc72110e93e66283860102c215127cbc30306853e5633e86f08aff12941b8832b074d15f62be805f0afd) (ReplayFast.packedGroup 6 0x20f601290aa85571ad4155483b8d664262419c2b9203d20ae358905e8a2313f4288452b89fe14aa09cc025027104d60128134826f009409b4133804a04ca187c027061d0c36013830c8623009c18840bb805a02ea05cc02d017102f601680bc816f00b405b4073805601ca03bc02b00ed01d6015807480f300ac03c4153805e054a0aac02f02a9054601781508163008c058413b804a04ea0abc02f02ad02be01180ae90431ad47d2432f80620cba198c03106610cb6018832c866b00c419a433380620cca36ec6b10db914b627f852c90172184405481390da20aa403c86d10251ec641987b08edb20cc3b6476390661d8a3c2c8330f091cde41987368fab20cc3ea47bb90661eea38dc84b0e351ee642588208f5f212c3d7476b90961daa3a5c84b0e951cfe425873e8f53212c3dc478f8f521e3a3bac7a90ee91f7640387dc8f8b201c3e2482d907a20b2412c83d1075203642988508f67214c40647a78f4e1eca411c7a710491fa63d387e88f7b1e9c3de47fd8ffa208a3d2c7fd0f491e1e3fe87868edf1ff43b747658ffa1d9238cc85b0e311fde42d87f68f5b216c3d647a190b61e823fdc8590ff51d9e42c87668c8b21243224831908e1912417c8450c8920ae41f86448b3b20c42ce4731905e1672397c82b0b39012e398804a8e531cbc02547278e52012a38ec7270095004e38e80128e371c6c00947198e32004a3cfc79f0f5221dc37047ed90de21843f68486a0c71ac483142a78d6a0a9a157c6b5055d0aa635a82a8855b1ad415646c58d5e1b12366c6af0d991b2e35786ca9f531abc7d446e18d621b82241c6b30905121e359848688ff1acc23f44818d661202242c6b30909144e27e85128a2b13f428a451789fa145a89bc039226d439e28490e6a1bb00d486e51118d72444287fc6b921fd43ee28390faa173068c85c50618d724182368c6b70da141e635c9078a0eb1ae483a500b806a402a0f7c18503dd40560c19014a02f00dc80b4533807214ca82ec03520b940fe2f9903ea01b1af48064fff83063ffa800c18920013fd604d8ff49fb71ae47ed4163806e058a0b2c03702c9059e01b816682d700dc0b5433f80720cfa1a1c03906850cf601c833c867700e419d434180720d02376c6b90dd91bae35c86ea8ddf1ae437746e98d721ba2378c6b90de13e5635c8f9482d300dc0b4448d8d761232853c6bb214d450635b86d2825f142c09743098a120c22040c0330101020e01980828a8b141c2a240c9806a0322065c0350195033e01a80ce819b00d4066407d806601f203fc03300fd031e01a80c68a3f141428f45218a0a14822a1c5070a85150628385408a7f141c29f453d8a0e14f2291c5050a4544e60199138a25f1abc89750f18b9e43c27f0c6fd1fc144fe1958f72a27b02340488e9ca2770cfc28483050ca516c62d881ad0ca60fe41fd80209f3717b429647d18d6217cc1d486e11f361f4289cc09700fd44de181833ca26b00cc01b81faa213141c0b09108a267294c2588a62a26315bc352512f8d661ac46885123a24644b601c8440a2570dc41d883a8a25311d43544c89897a32227eacdc303b23bd228ecfd50a39447688f911ca24f19d423086a8a24b118422051238cea11042218305067944861f78406a23f12a42518caaa23b32cc2578cf6a23738b427d50e786be0d941844e2d88ee439a6cfce351b3e0e7c7165119806a00dc141511788e61a92392c6af0e49425e27f85f10cda445a42fd09710bd445e0a7852c8db71abc36d51158cb2170c363c6af0d8d444e2839108a22319c487f4773907a1dca887c46f081544361428250a2170cac77c46c98d5e1b22884c5690ce643ea883c20303c544162b490198bf2189a36dc6c720321b6a3e7c83d0f9d1e5625686d88e4b1c943ca51038d6a067415c82a6a20316b4315477d8efa1e6a421c85307ca210a87fc5fb0dd543f614c82cb05e943ee2fc853ea1f3131c83c50f787e210223f5c7eb10da1ffc27350f58bfa087431350f3853219dc35350f18a0a43c240bc81710a61f32878c56f0a3943be230843e901f20f440750538922128c82947d78bda14aa395c84b0e56012a3adc7d7022a1e9c3ad47d38fa6012a876c80d10a6218a875c0e700c143a63ef874790b21d1a873c47900c1439640c87f0908321844208644a1c71244825472d8e5a012a867d0cf0e951cf642d873ca1c3124c63e50df8eae0472650c0a10171326e64d849f0942128c6504c9b993632d42558cda993712b42578c9a9997328c2588cca99a7334c2528cac9933129c2548c98a1bb03a406350db88f243661eb8060972b0afc5a04b2d972a2cb45f950d790e21e2e429878aa1ab214c421c8430c891f8e42587e2a1a71d4c399c8590e65434608a87e3219f212c3ab50cd90321e6a865c2b917e540a63358421205214aa864c2bb165b0af459650c7853e1a9a862c29f0c96092a861c32b12a925f64be80608e5b1cb405788330e81404e02590130fc91f4e3e9872aa1831f8c3e9c84b0fa51d864258760a17f025c03050bd81d6018285dc22d04560182155c19b05660aaa85cc215216f17f40fe50b5855642c424350b3860a0bfc20150518d72180c82850b18f3e1ea43fa50af8d7219e42ff86eaa15b1ad415d905e8d9f1aec36750ab8336067c09950a98d6e1b3a158c2b10dd51f6642987d8a14f)) (q (ReplayFast.packedGroup 6 0x15d62ec83991f3a026c2bb857500c14b061f88404a57f209430852bd9f461b6295dd02d0db14ae62938f90a3fb176c8fe45b18d7a16c295bd02d0c1d2c5e58b8d1c8af715ec03052b583c20542959c0cb256302a405386528e731ef439c52af8c0207e2906c581241a161a3adc08f0eb60f12956c0af25570a2c3c98742a5530d1c17d80af252e0c3228cc52702a504fe00f831f00da04fc2ed851e872314641c8831e8a6314c419e50d1a1a2115a941c3670ba64a0a953c5cf0b051e1e2ff86f0841f1ca43c3820ea54b13947c552a380b611ea7cdc05508f53e367cd8f8ca543026c1f04011816e00440a8529f86c20d0294ec379214d4a6e3238404a533180c17086eea52f1e9c3a252958d461612949c6810c02058429f52918b4a16d40e7528f85360bb2140c38d072a16da13dc2810c9209ea946c19506da1a8c2c3528b8d160a32944c47b0ce6194a943c4010ca54a1606980a1015e1cfc03a52838a320c7a940c09300d91cfe39f8734a4ff467c22e83da815702ac329527d814202ba34dc69b0b0e160c33f847b079e0f5c18f8019211509c628d858684d309c41348652a4f709d4329527988720cea93bc73d015d493e050924e8ebb1d9c3ae52758eca1d0a927c0af249e02e2939c09300fd49c681b926f9f8a0a9a936c24b049e06340a451f18922128c8f8526b901a1a3a934c4ad2385499e330844f093e10827a0cf411e6e13747525265a0b6101a931c589206d498604480871d25497e047808b1b51497613580cc8ac71ca43fe8562a4b7199482a90450fad4966332905522de495e4068870826704840995255838e0522929c5cb0d953f7e35e823d1fbd4946057924f8e7a1d22926c5f50dc105ee0bd9084a49719543645247a10a491a924c65d0db9491e3f28458a44f19dc913524582c20a0a921c0a5019111fe31d859308fd490643a8867247f1b7c36e85890c621b1291ec67d05ae1baa91dc5df215148e611e82c11f7548de142824aa46b166c1574013856a1e9400942dd8cfa180c16e52338cbe4352918c23f02c948be149922d846a092a8f7d1ef055948ae0d181fca453080c17651fb8b9247ea913c2990d5148962e185cb161d488e0a3824e8b6308dc2d8900ca4430dd42fb83aaa43f0f7c241521d8d8a1dfc36e521b846e3e7a90cc67f0ca5165e2cb847ea42f151c84b446b8b9231da1fdd12708c211ac1fd52158dfa484e33886eca3af180c8eb52118b961b12907c2c724034804377520d8ce615128f6c2c323d9482e33a9202a41319a43318d4ca40f17d45ad52058ce2480a8b2c5c922c9480e14f86a8a40316b480651ff9f6e410a8fec1470a3d47ee2e58ad6a3f3411484b51f78cfe14fa8fac66d029e425c3c6c78d04c147ce27f866d21a947c640286dca3df166c2414fa58bee3e928f6c1ab2019204e409885ca3d70d5c0479087a10e044a8f4c65522ad479e11982a8a3cb03a406651e3830e05a28f0c059063d3f5e7eb90a6a3bf0fbc20251dda036120a8edc237049547661d88f7aa3af0b4437851d58e7a1c9a8e9c1470bb6148a8e8c2c72379473e2c78516a39b20343cc51cb850a1a428e4c1a71f75471e11b86528fa70d5c0c087d3078d471614d8060a387197432a91b0a38321bc38f86c4a37f170c32c86c4a37b069c80651bb835a416a8dcc13d039d46de1bc848ca36b19e42ff86e8a3670b0c8b451b19f6e11fc2c685930d8a1dfc36c51af90021ffc38f8fa3235b1b142c486d8a3573e8c23f85930db146a61bc85d9063a45842768398a34f151c8d2c44b0d19468e3bf86c6a343180429e519f85fe0cea8cec3f123370c742045199892a455c1d8914510cd465e11c908f081120c63ee8830a32b01a403051938bfe19e41af836d0a7946462ff86790a8a14f40c48586a31f3b24760839f1b6146360c48162a317219c36251898256058a805c0a52015461e823847ea30b0c343d3804aa307195c288518190b21a348bfc807109945f6406917b8a8e1a3288bcecd1d82105c727451d8aea1472235c67508d60fbc88b8367080d0c662ec83191f3945e6437904721f145de1428248a2eb1fcc418517388e61aa28b8c71f109d448e05280e7018d0fee33a912301ce031c1fd801d067945be32b854b0d1d45b60fe81ff0352059a8b5c4210fb21fba8b4c1ab1f75459e0a38248a2cb406c3665163830205cc424516187e20c74201506d863a0fbc22e84028437176483642178436085c030515f891e0dcc41d515d891e436a8adc2d122b3180c3775157892a45562e486c4a2a7176418e8f9ca2a319ec7ed457f876215fa8a7c655229b172424990f92297406c3625149812e01f28a3c7cf0fe1451639084e6a287177485450f987ce124c86dc37308fd42d61ba847ea15708941108060a133029406350918e521e1c108505f8b92125482b43fb888210fc1fd80c6a0a70fdc2465029889e1a32810c19d055d1f363e6901f8fb210827eec09500f93e960cc882c9f373c0c2938f689f2f3eac40a4d458a961a32650c6b5216920a61b88828991317dc810486d89fe40a2430c6af20a5216e1ea90da8eef08143bb451d8a0a147242cc66b21211b4e35d86d285631ae4158485380723e5a428c4af1fb9212e15d8d448aff17bc2bf484989fe3e6a423c68319110b7635c82dc908b00b465047d789fe1f5a41fc6b921f1) (ReplayFast.packedGroup 6 0x16242c79270a7fb08d41499166a7f71a042a253f9898e1e1a9fbcbeb188e0ae45c150bd832242f29fac1930b0d4fce21a80caa7e30d54048871c903f1eb440f538f86ce4e3a9f7c67f0a854fb67ce8148a7d705d42878135824204d203bc00f00ed1ebe233844081cb0604072872a86330c647ff4009804e1ebc395800906194fa616781f6a7cf167c2d681cea7cb026c1c993e380c2006418f53e18f0a1d629efc61d0d3a161a9eec09701014a2e04d928a9f9f064c7e753db813a064c310822ea7b308e401053d7803e05229eac09707b54f4e2e4837309260e1299cd33906194f4633d90fea79f1be483c51c78d7a471a9e6c37107094f2e11a8248a7930d7419e53c794ca29542558a72a78b021c86f53c38ba242a29e0c7330e8e01d47cdc00b016d07fe02c8f9a83ef07fc2d681f6a77f159c94953bd8bae1b529ddd00d0b4e1b529dcc37918f54ede432880f0a2d4ed61fb84c109194ece10e90b6a76319549904f75833a212a6e9cdd31eea0e7c7b353af8bf214f29d6c7ff1f4640fa9d5c32b0a9621b2829c4c320a54ea626286eca69702849a553a781a649f29d2c70121fd09ae073826b018d4e8e2e7851ea5170e4c03640ada5161582055c0ad01553f1e2ec8fc6a74307142db5385873a4e129cfc4d702294e76013834f21094e6e1af8060a733043493953978f7a012a9c8c01d27214e5634c92b0a7271e4c148539188660cea932c015003649929c7c51b0b054ce699c845683e70cc40f98310a71b14dc0b3538b86ba0cea9c4c36106754e1e1c983daa6f3036c9bc538586920cb23a7c19500c10a3e06b8181016e0a3c3c9874ea697034c928934aa70715bc2e78626a7034ac4064537f8226420c147537d815e4dee39e87550225444637c9110a6f3028499b537787020c329bac0ff26bd4dce33e86eca6e322ec030536f802a01829b6c2470ca54dae081936a99e30c0418f4c7598ea33c42498d18a6d710bc9af4007804604743aa87570e7a1cac00380aea6d3146c18f5367874201d29b2c1e100e54d8e3ab81128e5b008c3965361820a01f299dc5d526754d7e0749242a6bb0fbc224535b86d213cc1f147b7868e0bec196830d03e71eb43db41e983d207cc2db535981360e34036427186ce09c2054c437015203229abc0a521b9493e069924e800b1eec84280050659467e1ad919e9f9f02747e75355804e0d4484253538a264d464058814a69f0374057534d81a64d2e05080b6a69320b43cd82ac9f9316ec7e4534781b2057a874c0b921d2115a9a2c73300e54d0e06a80b8a6830db42c1533f893e4cf61f38480a67708a4315528b8ffa1ca293bc363063d44ee11181950c4d41061b1809b07260f8a809d1352081404604d83da9aaf1d9c38e4ccb8962292230bc6d71936332a29cc2150c4d116e0a581fa88b31bd483c433f86d6188413cc09d07c109de07b802084eb179c32e9036807700b401d8da682bf404c22b40418b3e169c0fe403f88b21eec3f2403d81d210cc065403b8062372401e8433007636c201ec02f1b7200c46e48d591aae00f401f80e701d2185c6df8dd50a6e1a2c6ef403d800e00f401f80411b4649dc3f0403f807e00bc6dc80311b9200d46ac8d57067e09dc13c827504da404489d865302be0fcc0104041807a01040748db11baa14e422d403f806237241b08ddf06be37541ad805d005e36e4003803d007e368c20380af07de0fd43a180cb0f26094c136928b1b7d4ce63d887e4867f032c00e92b10a760cfa01dcdd50a72001c01d803d1b464cde08d92770ea949ee3c890de9ff30c141a1461780ba016c19f8fef060a09e493d4539805e36e40188dc91ab2355c26984e509b637446ee835d24f210e47fc8341003a007c18285370a7214ec32982750196016c02a81631fda0f6c2e9862703ce185a933c3e724cd090e12181ad1f7546362a2918d0a794cd6291818f1f394b1e32b92c68c37027417946178c36185c2db533393e212a44fb533187ce121a997c2270c4d4cb63349036a6574af44265329821213328bbc5c30a9645da993c5070cfe4c961f78652a647199c1f3931ea2cb43e42499164a643468c36c531d87ce4c7298fc491236118be85d862d8c5e167c316501b8ba60f3c312485989fe2162242d01b09094c76248931b8d8a406c85a53198dfa1baa98bc6610922113c98ac6c522e21a32989c4c10de146062f484ff0a9a4602988c80710b94c3e43288250c1d1e563338794a61b1cac86f530b8aaa1a32984c70722854c1e438880d0d194c1684f8877206d4c0e37a90a8a60312d48db517f8d1a45fc29552ffa06e165415352fd901a20e297dc67f0a794be611e8fbaa5ef15942fc8624a5eb17ec83a52f3905a20ba978d257206d4bbe28883850f8a2042374c4b70dd14bb61b3831ea5d7159c35552e9865640fc25892e790e61f3c1d352e5892242d4971c7f310ce1b2a970c32b10d94b7e35c867d25bb08d432952db877e183a96cc54704061842878c31d21e14b5e2a39152a56f048c0b14fc98bce19742aa92b7206d17862f08fc8a5ab0de41bd831ea2ef21cc438880f101a144c347813122ed4afe95f8872a5a7051c2ed81cea5a3202c41b52cfa4d621c2966c5550a264b16962868ea5970c748a9840b08120db4964c3ef08f54b1e2aa8510a58b202c42752c39f4640da2bbc23b0495))) (q (q (ReplayFast.packedGroup 6 0xa1417b54fd879e13e2a7dc21d282d53e617b82f1043a0b8aa7bc27510e620942f392cf0c220a14a7ac20305ed53ce81b85f3194d53ae14294ea9eeb17d47ba52918b6a16ac1099291226a04f4a1245b38b6607f2a78c6490a79468e9ff91a290d721742ca8fbd10d51dde2a6814f0eed48662839218a9df180497d54ed8cc6537c81b54bf8bf219fc2b2853c88b7116c29654b98baa189a961c2a721361b322c8c5f92971162ea5f858b0b224b0c36254eb82960982a4ac701292953a6a1c8544a04b180c81254e78b7a1b12a72c4ff0be2409aa71c055045d538614e829b217601841e9862a902713f440991bea9bf179c2f98caea9bb0afca4654dba1ae0982a6cc213299548661fb9218a9af0aec119848d093a531436e4597831a4f9c89d411980ae01ec8b6411790c6217486a90650b2d010e08b804302315356585806b18f9433641990cd212d534e2fe90f529a307dc0c4916ca973173ca5c54cf86d60f6a8e0c5e7238153360ce94b6a997068c96954c98b221b82a63c6b503360df61b8837ca98b3f1415754c3831205a2a60c14f28c152fe357884121aa21bc4319262a97b197483e52718b8e1cc283dc21d20f5120615e85f5033a49c21efc3df090140d6165903484fb08d4149827ca9770a4c17854b98aca189aa5bc5f706e2209aa5ac5470a59519e1ba9466a967089c17954b1843a07da867c5f3196502f686780bca03f407c43854af811e52b60c09086a957173c7ce5263a4c61b12a54c85d1f463ef497f54a78a962122a26c4ff289947ae0c091eaa94b155468954a386f24ed2957c1a304264abaa50c5bb1059527e91286c4a93b19f416693a4848308fc120549ba4e607eaa17c1a3285d52669da85ab28fd525e1bd8020a92b130497a54938cf6194a981c5d12605524624e921ca62719ec989477989fe17c40a78778a91f053c297548d8bea40daa45c18302c9332e6658a5896af17d45ab52c3a5862172a44c3df2169521e040811096af17cc5ab548594fe299c2578a48a83b17f4a0e548389fe0dd4a26506f8d72180c8375481898e1bb2a3fc4c120e951f633e86eaa8f719f416f90fea2d3159431442d985b245a214bc235052e092aa3cc5ff0a793f367e693cca8e719ec3019472a8ef21543465473898e51caa3ac67b087d51ce17086f0a8e304c4128546f89fe17bc1ba882ca8db1594949523389fe48ca1c4c3ad071151ae9ec8652a8d319cc29e54678bee20b23b6c76d0eb11d3601b80390a8905460a8876d0e9951062f29440a8cb0dcc1c4546382460592a30c5e50a9a197c2965167846e459a869d0d30229517e8078114a8bb153432f868ea8b70ecc9e6545986f64f64010813d0491515e42a881910b151562e38510a8a74f9c314545189fe17bc416544f87ee194aa26c5ef104d09061208020a897058413e54498b761554307503383c640cc296412f847204baa23c5ff0cf214faa22c6b50fde1fd486a909f0b320aba097c1a5025d510e00e80fc815702ac07e4ff18ba63fc287dc67f21f50df62e6882c84d70294135430186020df2838c5e920e151062a686109a6f352c69b854b1a85351e2aa8d46a87f2a3c50b814f13fd4b362dd92cca5a316ec2aa92c725a21842a1ec59f0b560e62a1dc09900d950e601c83390041201e4038834a55f058495752458d024912a1bc03500660442a1ac4ab19d150ce80290dd08914cd699a85851f39461e3ca83e7095a461c4375431844e506e2ea862aa37306948dc40c982c2506c141827d003a039c064525da4ba092aa17c5fd042a175431381cf0a8e04c4a15542d8b2a40daa15c5c30cb2144aa14c27707fb0ff41bd848ca3bb0dcc24991dd237d04be09e812e87970f441e554278b7615544078825258e0e04307542586f609da0d3c1a7039d508e2aa92cfa59e09d29a4c6b526914afe0ca8586a47b179c2dd82750aaa4afa16bd23d0b5a0b5aa10c6fb0ce21baa3c6c14f0f1a507e2a59096a83b068c2ea85b6a8373e649c49292a6030fdc98054198eea21a28d1d1a3206d43661ea90d8a82f0b3c1795415850a0bba003c0db000d15ee2bc857aa513141c94451c18b7a470299cc351267100160188004a66f036c99b52e589424b92956c0dd2559460633591808d370d9434d48298b7e20a2982c669260903961ac80e4a76319749d852e98be64ba293fc36324fd1dde2f58776a80f08cca0352f98bfe4be2996c5e72659504e06e80b0a7cb0d8c9f253df86da4f7aa08c29327954d9e0459366a81f141496e513b8baa44eaa06c0db015d14660ba8518a52b065494a516f8cbe45baa05c5d90da94fe633c93f8a7e703a49f9538f831e4e3a1c8c36b072109c60c78270a6d30d9c9b4538d83124e32099c16f02654b1e2dd92c68a630d8429848598bde216297bc5cf25ed49e61ae9278a4ab062c92a52618116498292fc09124bd4976073925ca2c719948b151fb8b7a47ea912c5bd24494d1637e920490931994424484581a621123ebc6650fad20fe33d883e90671ad44194781a68a1e02384c70927854ade0c192b6807700ac01d5409812602023c3c6790f0d44de1ae9136a02b048c80a453386b614ca982c2bb260a21aaa03c19b05760a9a97cc67923190b5e16b92f8a383470499653d984764f629e7c671279d501611d824ea807069c16382b0a803120c1ef86e0a7ff) (ReplayFast.packedGroup 6 0x195415d82a50e2a1f4411394b305ee26f4659c29d2a1526f614286d70cc6094c17180f3137a21c4406869108962a8e08484f6937b40dca6e85f316a91f4638a86d70fa20874a7d82f7050a26f4466953105360a7426890d909f126f633189bd10e2203434889bf88964b024dec2bb206e17cc4eb47d18e2a1b5c15282530fa203cc17194f905e64b0414e846d21763dd445e47d19eea2a8a1d7c715050a0a6c14e9504829b115415d8233196633646848f7517064474439887110de1f3c3c5880d1f86550458e806b191e2a541b981a3042626fc4de8663059e0bb466082850be612bc1308263029607e40fb860100de350c3e883ab029a0ed41d7852706564d1c34a511d85765462690c4fd0b8a53ca66cc45501e62a52668c3f125824a44277848c9967115433182330d6a32cc66894df044e17547ba8b77223a068c035887310e2073c407813119b2532c68c4cd998f617f427e86572a7643542a3854b07ce18a46908cd929de0cdc80854df88aa334465982bb04662c24aab911d88fa44748564cd199661c5422a82bb0dae198c11982a504a6537ca9b94fb0bfa087466894f910e20a143c58261029655544f3553f8a8e543aa9bc71508aa1b5c33182a504a634144378fc32a6e089ca5982f705c6165ca9f553785762aaaa6fc71508aa0aec33182330336537ca7d94c519a1537e0d882bb0cc634149dcc86f1f862aaa682c2bb16be40da668c2bb2a2a294a659c4550cc632cc6688cf716121aec1f882271a0a14149dc941d29ae06745bb53b98b6a4b4a867d0690d21341622a8cb319a233dc33182bb161217546828873101e089c1f88d19219e2ddc2fe81a300d6073c63d8067026254ec2a3862907b60da496050cf89fa067446994d70b8a4ee2682d0cf206d334622a82bb0cc608cc38a8cd10b9e537c438878b2a6e2bfc113859105ee341414282610296053caad8b6caa6f1c5422a82bb0dae198c11982a504a603cca7c828504c2052c4f3822729660b8c2fe81a32a6e41ea8d4d1a92539334638a84550576198c11986b52aba21c43c5880d2ab233fc57f84fd0cae089c86a82f7050a0984131916f0d221a3c0a58d050822151c87d8cd0aab31c5415d86d70cc608cc152825301e653e414282610296558411394b32ab20b8aab0c0f308aa279aaafc31f081132ce22a82bb0cc608ccaaf9561196617ccaab9036aac3066c15d8233298a537e38a903720aa17cc5af821d29bd557e0cd84550cc6557c67b83f12582535c204836525a9557e0cd84550576198c11994c52abb1c5415d9037215a12745af952529f644caaadd4fb2ab317f4aaac1a3293554663319518a9bf164465e542d8926455446ac85d1f463ef4a1648d3833a53cc1b794d68ab30acca9144558576198c11986b50ab2537c2f3827510e621c443a880f104a1c847d886d5277a16e42ef88432aaa128caac88d315aa23541df848f0c1e184c273845509d5556613a955790de3f0caa055558d6a08cc33194df057609d44388873101e210c36a85df277a551caaa8b029087203442155558576537c13a886f1f86554e119954088ab15742ad808d08a9537e2ac82bb046645047d886d50e16177ca6f84a3215a21bc7e195532a822b5aaa9c55929be128c856955190de411caa7c3732a9b123c24154df8daa177c2dc93bd22821c2caa38fb10ab20aec11986b51a2a2c1463b84fd03360dcc157879b29be20b2aa5d1fd028e151c886868ea9e71ad42fa819d105915662ac82bb0cc608cc35a94f304ea21cc438880f101a1b549de85df2a9a210e27e86571086552aaa6c27510de3f0caa08af8a9e7156415d86630466450436a870b0bbe2bec0cd94c529e5115622a9086a9e70aeca7951e785120a1c84351cb8d6a066c2e0882c85fb0aec13a8873101e21c433182330d6a13f432b923d28463f2496390d501220a2414383c105fa461241ed1cb05ed156636893bd0d7e0aec33186d507e216942dc85df214e535c24e80f3033642b4439887110de203c4068fc323ce1564aa589de8ab3198c1f894d703362c3c32b82b525821e8c204844b0ec20c2c34685170ab220f2aa5d2c71f664c2e32b930a98a70eec1df8c52aa9312a483155478e1a4502aa2c3650811550e0338060aa83066c1575489aa2a12bca44553f821213e427b83d507ae03ac03088331205500615785950b365002555c233055e20cc0cd8aaaaa7b0654316553b8cae17142895539853a4362a9bd13903f554d60d181ceaa67068c2fe821503f154c61f7845d080954be84f88770f3a1fcc1f384ad0dc254b62c98486aa1b0f3ca8654c9a13e21dc3cc83e7095a532486a552b8bfa07eaa94c3ef08ba1104221867f2a4f14cc203552588ba13daa91c6630caa21aaa90c4a322b9547e2a68858aa3b0efc7e449a5804a145c8fe89a4aa371c847dfc4a91f7d546613a90370be63302a8bc4a90776139aa8ac5f3095e1b82a89c5f309621b828d1d4310c4e15b486c4b5f8bea2d7a435c23305764ffc363886b234554462d285ab0c4d543e33f86010a7d54362e9907a839307040e485b696bf17cc5af542da85a0abaa85c1a30baa17f483d90f5039e44d4a855505aa0a1a3aa0bc213282d542e0c790d883d70bdc0f582f0aa1317e42a05507a33e1502a82c54721b218b2a81c0c1053a03b2a80c56b0cfe17e419b853ca9ff)) (q (ReplayFast.packedGroup 6 0x4e424a85bd057609d44378fc310e2203443988250bce198c11986b51eea0abc0cb8599092e43541f284050812112c1b2868d0d22151c2a68285049619240358b4b063e31fc17f91a0827309d4438880d1f92137c985401388aa004c15482bb029a09d44378fc30272554c58442a982721a1c36b8455029a18140098717057609d4438880d10e6203c33182330d6a19542ac85bd238223444218b0305522b4c2498af707e24b04204844b062a0ebe348828515990aa68a9854729ed04e622a814d00260aec13a8873101e21c433182330d6a0aa409c8cf7101a4b04421844b1a3247f40a3854702bf094414286948273115400982a9132a08cc33182bb029a09d4438878b04ce21cc0af8d1929b217845bb8c7b090216fc1b9813929e50aa615d814d0caa08cc331827510e21e2c133801305520ebc2de86870dae1154302871710de3f0c4068873104a179c35a8f75055e065c2cc90d507ca125c2028b710896084c41e42a98466198c15d865508fa05348e085bd002609d44378fc310e6209440788710bce115435a82af032e125c421806b18e9067e06c90e880271fe415d814d04ea21bc7e1904710e620942f3845504660abc0cb858f0b36004c38c819f0c6a195c24384af092e32da0cfc719002608cc15d814d04ea21bc7e182af0336067c0d085990b1e0aa43fc866310e21e2c13384550d6a43541f683eb07ce09d4439880f056a1e8c3f1871b0ec2009c2a389a48e331fe435a82330576053413a887110de3f0c15785990cc6195486a83e7285a163c009819710e6209440785e70e32009c96384972a62259a38cc2330cc60aec13a88710f16099c43988250bce057c24b953100d6317a009c2330576053413a886f1f860abc0cd85990ff221c433186b500261954a1690d507ce239438c953111911c6635a8233057609d443885990cc643541f383eb07da066c0cf81a10b1e1e2c133815f0e321f843b0854722a654c457748e5aa622b3a3b0c27510e2203443988250bce198c307868d259e0d541448456802708cc15d827510de3f0c157819b0b36411c22a80130c6a121c256953115e9004e11982bb04ea21bc7e182af033611540cf81a10b320aa433188710d6a43541f683eb002504e60d88503056a1e8c3d087610eaa04e402181471ad1004e471801284cf00bc01682668027239400947f9969205343fc8aa50b7a0aec13a886f1f8621cc41285e704660abc0cb849696cf1024202831b209d2d260a687f9154a0aec13a886f0caa3f0c438880d0cc608cc35a82af0b3243541f2840500d6141c225846d08e2019c00c869100c20a140a18250954b195455282bb04ea21bc7e18871101a198c11986b5055e166486a83e5080a1024225831d062a1a440368285009a2b369ec824a954b0aec13a855910e221cc407866304661ad442189bd95f203cc4ef47f9829a1fe44de82bb04ea21bc7e18873104a179c11982af032e163c24b49bd8ff20aec13a8873101e21c422a866304661ad47ba884319fe2d9c5bd47f988aa0aec13a886f1f8608cc157819b15fe03cc4f34497a3fa4b6496943af8caa470413a8871101a21cc40785e70cc648f4a118fc9258e4c2ca13809105120a1c9aa87f9092d057e15d827510e22034439880f0cc608cc35a84fd0cae48f4a118fc9258e4c2c86a809105120a1c1a883e702bd053615d86630466053432a8559075e26f45828aa519e650b40358c76954b05341d789bd0ab22c144c886550576198c1f892c10812112ca76830b10e621c4407880d0d221a3414285470aee0944a2c91fd0262535c8e78d14937b0ebc0a686550576198c11986b5154a2b34a16953100d626f46314acd8caa1b5c33182330d6a0a94129806b1eea2b340d1821325a62d245b3801d81fa00741fa850696cf084c0d192d300ce01ac1f892c119a2141c236847105ee00648e24b498426068c96980672a6203cc1678983199a33ec94782ed194e13f414e903f00c221c423690d507ca1012566c06716d223fc96080f308da11c417190ab251e0182552c14d075e156432a82bb0cc608cc35a953115e22a944de8afa954b03cc4f14507880a1024236831e875f053432a82bb0cc608cc283942d075e2a94566806b146e01ac11382cf2a660bb4628814b050a536ca8a4acd8cc60534283823305761954a1683af154a01ac7ba8b48954b053428383af0466198c15d8655285a15644688ad31eea2a942fe821d1542277416782ed251e2a8e14e91949543174c1e683170c5223161b6840a875f08cc33182bb0caa50b42ac8715075e089ca5982f70b2e32cc36b82a504a60b8c462806b02123dd427c88ef21b123162388aa2875f1c5415d86631542087417b8b57159a2314a8a9257075d2d5e38a950c95430aec33182330d6a54c47ba8aa1137b0f9c25694c9288a1f4691a84868a0f053433182a50fa226f411385d50a0e25ec5ab8b6700d6068ca6581cf027a416c66cc40508120d94a21831e96cf3dd45b34ca3aa8a10125abc227057608cc7ba8b67059e54cc1768ca302960a142f9826121ae40da283c14d0fa226f411385d504a61aec1f880f316ae17f40d181cf24e607ec96094cb1fce10241b292d50a0e50725abc14d01e6195415d86d70cc60a9412982e32582112c5ab903710e22034348828505d926f60a6855915ee03cc4ee47d18ab2) (q (ReplayFast.packedGroup 6 0x1e2e35c867b0ca6112480280e92562031a2c7c6ff0b1d1c6e547854d15291b0e33d82d32901166e11991028b1f12ec97a458b833a0a9a29cc5bf20e112062f483bb2891115687686c485fb06940b1426785fe0c7a0a6cfc3208e1f4209cc5d50bfa14e2009c4550026053413386c304660aec4378fc32a8221bc7e18139029a115415d8aab0272053422a826715fe21c440682bb0cc608cc35a82fd162613f432b90d507ca0f9c57a8481050a09441258fff047205240c7950f1632152c834868c8903195c406878b0cc645bc130868f1632052ca9f42fd8026134c34388e50272053422a801304ce2bfc25182330cc60aec4378fc315b6123ca004267829a1154331826705fa341222dc3bb0c250bf609c8267029a115415d93b884cf053422a82bb0cc6099c81b85f301e6294a133c6b5046621c422d84fd0cc6195c86a83e505761e2c13388730d760bf42fe821d09020de4a6b80f7032e404c7f8448188b6195c286871a85fb0f9409c814d00261154331848106fe0de4a6b819b11c60bf458e44818272053422a86b509022c740cd859a88b71aec09c814d08aa198c343845b06f2162c0cb819b162614142ec8fc722c2454c2db818f06da17f430085848b170de41f894d688b7198c009858b10e604e40a684550b1e0874461819703362b6c46087a30bfa20643e78b1315d615942f9912b163201bc22d458f802621cc4128139029a1154461858f0b2a066c58e92db15b523262f3860e918708cc15d94c48b171154331814d0272151c2c5837907e2454ca6b819b1625162e2a38139029a11542c5886f1f860aec11982af118308742fe86bb032e066c58985050b9e18a49ac85b68f4712a4575458b90de3f0c09c814d0026115415d82330b160aba2cdc63f163a323c660837d8be60df22c5c8730f86163c2cd819b163a2b6c1df8387061643da240c14d0026115415d951d12920bf20afc3bb191d04e60a684550272120432b858b0cc611540a6813929b23414438880d23fa051c96085470896057a240c139029a115433184811a0a23043318455029a341411986b507e2230c1bc94d70b1e06743d18b7a9187198c1f88455029a4b0438d840916f60d940ce8cf129ad230609c8871101a198c1f888c889035364035813909021c6e33182330d6a0fc4960840906ca0c7c67883fd29ae12742c787a3215912060a6801308aa0aec3318233090240dc2f98cb68903134c36b88710f161204543458b81e62a1a09cc14d0026115409c86350cae162c4c38cff0e3347f40a391d304a20d9c38c458b894642b4437904722ba162c8fe814723a60d9c2f0894b04a21c6614d829d2a85162e0358c848273198c22a8013029a23042c58871101a552c09c806b029a004c22a86630e3633fc63884fd0b8a23042c58b6d10e61c64a7948c1829a004c22a86c3029a115409c801309a61c6c15d86d7046621c43c5848114e11c6e00982bb0cc608cc25190ad10de3f0ca0044818426198c34382cf09021c5c1794139829a004c22a866302721c6c2c58871101a552a38dd4d902711b0e88f90ac827311540358013029a198c3618cff18e204e42c58b6d10e6348438cc371195504e60a684550cc60aec0098cff027234242ea8227130e0a9438c46c388aa01ac009814d0576198c152848f190a252c09c8c8f044e17547ba871916a1162e85694dd09462db22acc5f922d10fb6331868d0e361a420a6c14d0ab2195400982bb0cc60fb42c586c306f6235435d921d20ae12a425388c715ca4f6490c8ade8b17004c2ac814d11a20fb424a80f313a90fb61198663057619542ac814d11a2004c4b3858b07ca0fb4202844b0d1a1a444d285890b9240dc46188c115a221d425187210e352696154921d09522b824b3c491092a2b42468c14d0026134c34388d111ca259a361c2bb04661b0a4b3c6550ab20de433182330d6a0fc4960929d29ae112c07b849d0b1e42b443887a3101a235c3489197246d234600984d30d0e2344472c31d2596102420580eb0ca2092a468c8d111ab163c2c4884a91a3198c15d80130caa15640a682330d6a0aa457c87a3057640dc2f98ae08f4713f44398871101e203486a83e5080a1024225830b0f451c6e34584e909ce023c1ab91e68d87162c1f294d7091a163ca4843ed909e213438f8fa324c5053632a80130576198c11983ed0d86053432a801309a6198c1f894d9119203cc4268fa3215a537499946c3829a548c32a82bb0cc608cc38d85890d8640dc2c5887107ca2034464d1fd234e1012108c08d0422210e9f081128ff3454c18e8547234a100a38dc14d0caa004c15d866305523dd4a6c85e1168d053632a80130576198c119814d07db23548ab414d8cc60aec009865507da170c154814d00d61c6c1f892c10812112c1858365063e0ff424e90ad10e621c4407880d0f47145c34887618262443238dc2a5127a31b411385d50e323dd45a347198346073c0338143027a416c202840919b20d94167806101d60bb2240c227059e54cca7582ec87db053432a80130576198c11991f107da172424a91570b16219442e83e50f863e8c20490370616164c1c543ed8576198c1f686bb07e24b04204844b06ca4b54a6b8595033a40dc438880d0d220a14125864f00d63204a0e8b4a87db01ac63542a98946124490e414d8cc60aec00986552382) (ReplayFast.packedGroup 6 0x428c3534ac9889e3e22513c805208647c436f87f30c6216248c5492f862e102a496c39f1ce1211e16693728e9f0dac3a740ad944e02b401f954718590f462f99186807f303c1e880ad007e306425283b101e630848af848f0fe21fcc832882510ea1ffc81f84e71886112c2278c3f0ce21bcc3528547108e30f42df88c2908f00fc60c83d1076203cc610848f094a457c83287ff09ce02b43f98875207e310c2278c3f0de64f0a413c4a70cce41f21f6c6f722850f465ff8fb1015b31045bb8c4107a230b41f68c43007e306433384a7125e24b4564844b089e11342288c3f108e209c61e907d10e621bc43a88250e3e1c848df80ad09d5209e62083ed188600fc60c8aff186e46fc413885c95ff1c442b7829f0d5902b62f385bd0c26183c0bf808d0159211e62083d1185a211c42e91bf186e2bfc61e83bb181d2b2662083d1185a0fb4621803f1832199c2538ac9187a41f443a87212a2e303a564cc4107a230b41f68c43007e306433384a7125e24b456484e709d2023c423884d10ba46fc61b8aff187e1954346869106ae0604070908695ff303c1d890f117fd211e1f688471885209e7d1882695931ffc8d78fa30caa196436c8c3f186e178c2fa87112706087459d43ed98820f44616803f18322ddc57f8c3f089e0b4c1f6858d0b7a172c61e8ac90bf61c045a894310dde30841d6849d0fd620ea1f6caff187e195401f8c1907a230b45bb86c507da129460743ed95fe30fc01f8c190caa0f44616844f10c62034433872119122e445bb892f125a0fb2644caff187e19541e88c2d007e30642278b77293a303c61e84a510bf0eec2de84e710be1b125bbc3d1238230b257fc67107a230b4357803f18320b4c7f086fd242a4e943758b3b2752127461e85e31842303c1dd85bd09220f9c1ba916926361fc43f986330f9e2094644873088b30b4c88843d188b2310c3818459188612fc1e88c3f05a6484a1e8c459188612fc01f8c190caa0b4c7d386ed0b56191c60783d117fe3d3c2468c2087a3116462184bf25322cec8bb8c3d0b7a0b7c60782d30dda191c01f8c190cc21abc57f8c2109560dd46cc84f709f2112c1e8948716ee02cc56490811f4a1f6a16fc2df26e545de22c8c430bf63e9a7a7c4ab2299211e7d1803f1832209e81f8c0e88b311648bb474b88de13ea22ccc0f007e306421fc3e706ea17cc25886670fda1b621f5c70f2261077e32e86d8807f00fca988c2c807f077c62083eb007e310a1f5c4c7104d00fe01f8c3f03be3104607874b01e630841f58fb117fd0fae254865d0db221bc82383752a9900fe60781df188219d422c8c430e9610341f78461087e308401f8b91018a549c222403f895219a436c886f208e0dd43438847216a0fac01f8c3d0ba21c14854403f90ea1c8443987cf09520eeca8b83a709d60d2c19880e3007d211e247884688b3131c22c443f88c20fbc33a84c32a4e10fa0efcc0f1e9e2ffc0ef8c43234230fc8e091a710ba41947d1885118420fdc26191b6a34f11848df91a7186e41248b08c20a38312448bb51a7a37e1b1461b85bd21e230f28d0c1df18861d2c60784a90cba1b64437871f10e2203432a8f4f17fe0fbc8d084c3184212448df91a6a34319548d085c3234f1fe461b4f4f9e9e310c0efc4c70cf6077c8d2c70120f13d3e607904d22ed365624891be908f4c245ff48278cf6116622c81de8f9311741f7884683bf131c33d82d30dda1c0c26382d3181e51cc59d8c3d0e9630b41dd91a517fe0f642df83710f92310424a80f31842077c3df8cb88f93131c33d86f70dd9077e3e486b309423d3c6ca83a903be209a8d2d1a50b7616f461b940b18814696263867b0dda30b437b8c41098e303c1dd9215187e1d2c32a91a110ca209430785470aaa454c61b51a18d8a124494e8c208e971d2c61e85e70bd6310ca398b3a8e97178c3a58b3b0bea310c263870120e945de0798c208e9751cc62185f3181d079e0c2812903ce058a008c74b0ed600427cbcf97212d45d6359915f07ce45d28b4c3e7095642d28b2d42b21da46fa895c4ab22c9447e80780b09633174c58c441188221a4a88ec2b311a21b1a881c40b07e60c7a874c0a10e59435e0d1821525a541c61b9882ca0af1acca41504f8d6e4b727f8c6bb1fe1408e251932296a31c045a845598b9e1562809c6672a253f3616492ae9f9319eca404d6986da4a52690c65922ed2c2614d8b089a0b084c17b4cff897a549267bc2132a6933662e9862699a315948a94cb381b61cb25b6d15b096e2db2642c4b70b3e1694640c6e90c8e123263fc19d2046166a63dc4bf253131ae25d90748e5f47cc3974c5185ee18ac5bdc29b2a712dde17882f3044a521c0738b71814a032a5b6c5fb1fb60b4410e90f520f619e4a68836b27a92d4616984c520c12d2e2d5848c96930da41ed4b478b3e42a258ec67928f12c661e7862a8b331fbc3fa90d5213e16641564b09831e09422cbc2270b2d2bfe25b91b691c701744714af78bf650c257ac70120c12bae0c582f695cb0b4c8574ae1879e13ea56fd04710751096018802d08492b6e38092f495a701541ed4ad186e23f32555c3b127992a9641288c2934b16ec4b3c55526164bf4461494990662e12471c05507b9235640084e691a3426c2cd48c38bd20eec30748c1a37e4c44a0f47d1a8e629b23d1c2d327f1))))) (q (q (q (ReplayFast.packedGroup 6 0x1744691859f095620a4190832b1a3e19e429e919106ce23124c9c4fd294123961558d290dee0aac8548d288efb1bdc85442ab93260aaa156c85d0d950aaea008c31245e2f4c1198b070efa0aac63c82b30336239415647258e4a0ab2472d09f10d244544728d16932753243be82aba80230c415582b313262c1a155ca7b09261724a008c3105561b3442e8ffd19ae51cc3d18b751962347c27f93228557124c2e4940118620aac3f986330cb2345c9968b07033640747e68cd6a03b1ae4a008c310d6a19eca3983ef16ea503c5e9859b284e1e6a7fec2ab0fe63f368b48cb0932729ec4c993cd0926172415587f3280230c427e8659196245a466b947316ea4c8c42e86c49037172424994648efb1df42e58b070b9253223bed4011862206c1598b07265a1df2469d2db10b91df640d940118620acc583806b280230c468b86591a561df4691922f17a619a411982b3160e089c4698c79285a33d435d83f1258210241b28ffd19e250747ba8b7491a7500461882bd05762dd45e98a7b052648da40dcd2b280230c4a5d8d2b203a1df46918d2b280230c436d819d03362dd4583881b10ba3e8c81b90551f99206ea008c3103362c1c0ce881b16e91b6e36d88d30c6e49ba469d0370c621b6a3becd2b0efa179c2de940118621ad411982bb0cd240dc439887110de203c7e18639160e4bfc67a932d1a2e13f432c90d507ca234c5ba92c1042601ac204830b06ca145c288831f0262151c2a482ff049e4f9ca788d1ea65b264c38c52ffa80230c42f38669057640dc4378fc30c722c1c38f899300d64ff463c46398566501a155d401186221d41558d23245e2f4c31c8d2b21ef0aec99646398c7234a4a008c3125fe0acc58390f719ea5314a64c06b18f1531631c8d29280230c497f82b3160e219c4c993fd892646fc9e6c7191a2d43de87b899325820fc41278251081208e414e83652852130423d50f7a80230c431c8d2925fe0acc58382ab1a4616f443388110262051c68b8659237e145c185806b18f2124c87b8cf4a5ff4f345ba92ff160e18e46948867222a536468b53cda5fe2c1c31c8d290f3a219ca008c310b362f4c88a93fd1a2d4bfea008c3103360aac69186391a5216f443386b5222a1b1c6588d170c6617a49e687308c73520c69582ab1a4621d47d88c79298a40e431c92fea98b520c6959401186252ee15d877ca5ff52ec1558d23290634ac2f3940118621ad42df92ff0e6152eea0094bb18613f363348d1f1f9a2f4aa5dc19b29233ed458354838dee4502a40c5bd0d8d51e67d88c78a5ff0dc465850d78cd24bfa40dd0d7222a345a155c81b055653ec53d54618c6e0ab2a2cc5c50cb2512624986cca4e313f435a819b24e10aaea008c3116ea0aac5e9879d10650aaea008c31293a34ac15e879d28922c1c36882ab1a51512640d9448a89f13f42e283710e61512653d82cb2965206e43a87011a56206c5ba90590ef9206e3808d2b10ea5004618881b17a619a415d9037203b17cc658481ba8922c1c3808d2b10ea206c7e682c91a3e54cc2f68665029614bc53d8321196230dc1958cf5203a335aa24c70b1a521c04695879d280230c415994070efb48bc5e943038a8a14fc181938883c70ae42cd814f0efa078a84ec1a3213951160c78148a84f519c6585423862a1022a05cfa320ca0f9c256952d0f2940ae2f7902aa3630f9c256866723610ac62fd82c70e020ac284ec603213950060788a7aa7f31aeca2753e1a77a1b4436a8fb50526167c81a82488f3f190c31d82bd0f3e40829e6c37506e233d48ce8c7899a7326c66953ab828240d67ff8545206a14fa61ec2351879162e84d858a9ff717bc9d541699ff605a29dcc6ff21fd4e0e32f89a4a0ff17ec83f5359a93a2a529aac54b10b14d1e8df813110ca203ca15514b905a452a999c2b30556426c88a517f8cc20cac2f7917ea0531984814532f844e18b28c6c5f9231949ce27e9272a6471ad4a665311824a06ba985c37907314c262ea932e98131894313809d07b507ae0b1829b03d5143e789850f1db51f5e2a587d6975b2eb40098c08a5fb309c0098bcaa2ff152c8bf52db9f46416296cc17928554b3e76284f31da9305660a8013177146ae83291aaa55f2fac0098c46a52b087491b4bb380262eca939c5c71f49498e172862ca1071b642f985f516610a2e070811d21060a2a90cc2f724320bca8d1c5f90e2a17548d14d578cba52f492b930a82af355c0ab524193e247b450e523d945a47b44ff5237859e0bb2410c19b104121ae159886aa46b0af436f521985260b8a595cb2b05762cfa8f9c1991f55479e0ce946698a317541138c509a771bfc69d51cf858e4e928e2c5830c59470638a862ca36f17549f3862aa34f02840699250a3430b2ca5d518b8bce1b7a8bbc54910b1452e43291be985b1c0c1698c2ca26319a443550a38bfa3fc2840c2d1274940d61b0818f0b0d32261638c889a7717ec3744c898e061baa621c5fd043a18a2620c65f0b7a153498a4c3f8b7a518498886c4987b0a4c81a4c378be612bc36c43d186ea0f42616c4bf0dd9308625f82de983327fc10289e6981f17a42f58b6097ff15342a48d3a972311bc354451d8bf619c428e4b77a97a0efc6974b3b8b92123c31d86312296457257fc48f2076490436e87f30c76548228ec5cf0ade4e0c898851d0c4a) (ReplayFast.packedGroup 6 0x411c38f915d07a318d453d403f807e0f44494849d089610b42a089350e0a18d431884611016248c2ec84e710061ffc3ec8fa3084240fc19586f48bb324a424a85d9123d215e1b892e890170eec1d8893121e2247a382c42d007e0f44494849d0896466448f87050bb31764494804d00a61244492837921e20c741f083988e0b127422583d11252466448f842d007e1c14433872109ce0eec87889308e0b484403588be885b00fc1e88929093a013c029844b126611ec2168fd9126a19548cc891f22a6151c382868d109a3e8c0ef8937098e2262382c65d0cbe1bd649b8cd7015910b6499803f085a19549de8934885b013c1e8805308f610b4499803f125212742258541126a466448f91530a8e1bd449b865d260e077a37ac05100a6335c37193a50b0915069de803f87a212740268039006e0144029844b125615041f0803f126a202c37a93df0e0a24dca848933015a195c32e81df0a964c1a405c03f126a014c02683d10a821b3e8a183da807f24ac32c849d007200dc22586cf126e00fc40589330cba077c438880d0d1a151c2a593ef0159202e02683d100a615041f0892b006e444c68b80ac807f01341e880530a820f844958929009e00dc23d84cf2226345c01f46cf9256170c32c83d10a820eb4494849d0d9e1184491931d124a131444c46cf99ae02b432c83d1125212740278053089624cc23d865f0a961304346892510ae12448a2454192560f44494849d009e014c2258541126a1964367893308f6202c431885d101a3e8c0ef893719ae02b468fc65f1a89077e2f981de901724ac8df8491124a130c44c46cf9256150449a86cf006e444c0568d170df219641e88929093a112c8cc891f20fe174c2a3880b102a216423089229017170c32c880b0e3e14448df830b09220e641bc89249a2f0f44494849d126e424c437871f237e12442308925106f03cc26746cf9256150449a85c30d5e13f41e88929093a00e401b8033126217a41dd86cf126e2a9405686730a8615142a3869d0c02230c6e88f651e0223b441b83a31a0f07747d54aa58b86424c2a48aa510e51b3e1e8892912620eec495805100a6335c05685810a921bf47c2454192560f44494805100a6112c2a0893719ae02b43679303126216041dd85491f0933d61f392e08d9f335c05686f50de624c49c189328a8324ac24e844b0a821c1c4998d570da224c22a0c5f312560f44494849d08961504499865d19ea450c36c8925123e21d4247951a8a831b5c1e88929007200dc028805308c2450c49184c9123e1b3c1d883710b3e1744906854125d202b267ac49d0896355c49885d10d9d0f461e88925097222621e8c92107a213bc24e8ce588ba11bc4998039006e0144029844b12460f9c65f89351fb21c24854892b0b0e167c7fd8541015932fe1f38493123e32fc49b8cd7015a0cac2f78ffb10da4b5c4954cd78bfe19e43a64cbf8caa19841f38039006e17cc3ca88710fb22034210868d0656151c056950922a624c46ab892a87a3248444c84bf097a12e449b892307a22492658c56928d132362e591f298f30d7c9c8803c988b311425384ad19e5311666a84a3199930c601a803908912fa64ad802097a71924a194b8181f22c6e0798a289527104c20b8e78937700e49cd4993942a0afc4fe48e5a57a1efa2cac10126ad01de03b85951a0d23161d884951efd21261ba883b0c8743942ee40778c864ef469a80771f6a2c6a03bc643109201dc6a684a311ca31144628d4d215a424c5f48d410d0208d49f048c589fa2394622819b1092353432186b310e63ec4646837d197d2126a41864380ee190c2508cbe8f7b1acc972863f28cd190e32188e51889190e3de8b1b1a96190c42488c51a9921265498d4b0f7a2c6c32182b70566066c2e580770922264c42e906510921e1c6a09057197d190e159819b00ee12444c9885d20ca3ef41538643216a32fa424c4c719ca45a465f47bd9a9601ac64689bb0e32477469a407790922a4a025c04b0e561ef439a8077065d2c1e09e93aa90930aac58388491a99078e2f881e2960f0aac0788c452a8e352c5838b1b03360acc2e58cbf0be6231436d4b758566066c15e85f50db52c1eaa38d4b0b2a341c0358b071919212625f82d310912c1e8268cbe832306441174a7b892645524c9c6cb0d92196469a85cb0b922c6c2f08c8c91cb03c454948c5857648bc5f4459581e62a4a0a6c4ad07ce54bc0a682af10de165437048498f0e3504381915b0dde1bb49b98b810bc6196c33d8be9197e33940a785dd103a1c8c3c7826124023112130c2b9046640bc1308203282920a638186ec8c6f415482288488bbf18dc36345dd8cd640aa037c06f07550aae15585dd19e916be35d85af28d517760798a7a8baf199437045a19f8a404a155c5dd19ae0fbc1558d290bae34aca008c310d6a3ec43688c791a460dcc2f38fb50daa2c1c9de85a10336345c4c9887321ee2f4c341904e8bbb0aac6949491055634a42ee86d11a451776a008c3103360aac69485dd06e651e22eec5d71a56179c3ca8873055634a4a008c310d6a264c9de8d168baf32c41558d2911ca177463c83730bae345c27e94011862177c583819b0ba2348c2dc86b50bd23eac41b882919ae29eca398b75040a14e2414c8e5055634a42eb8d1709fa177463c940118621ad42ef8b070336)) (q (ReplayFast.packedGroup 6 0x48da735c67f0e992a961f788bb88c21012282c8bb0a0a39b455283f100a60064aaf4aa58a0a22a444e88a71cda3ec445b8e6b115e2a944568f2d2553133c94e4f2d807200dc028805307ee4fbca6685869cd714144548fb1116e170c32c8e6d06f2229c44e84a9007200dc2e9839906160fc494e84cf299a22c40ef8873101e14442a3854b2a1222b2462c0a101a64aa2282c8a729ba14147368037006a536ca6f8495113a226425488c5076253247358efb099e49bc449801304b622c479686a1299553ae4858f7511e1537e736889b06f2086aa6ed3bd116d536e07c8e6ca99700e401a83f72995533601c803508c2532e33a8444a4d3038c07086909cdb1334a659269114d3996732839f1cd949a6a669269113a5324a6bc8a5092222daa66d269299a2272a68c037006600d4164827b05d607daa66d4c9114a123c7d8889a9d7b00e40198ec51b5a0e7c75e54cb899a26644c48961094253242478491129a3ec44e654c9807200cc69154c586ce0c742c15147a2be451c2bf546183360acca3086c68877075c0b88010819b288c50d8495145902a607380a904d2031c066843b25611cde11a8736a97f17cc25483e706ea522421084df074d40662b690188f7732dca4284a114e51cde341932482f70d340bd400f8e6e1eec03a800f065952ee17d834706214dde17d9376a1df0fbc33a90eea9431af411b9326a9230cac93354798cc217a4195854d28d714ac918c817074d09fe13d923104fd51a62588a5692cf16ec330844f12cd4d469a88858988319d4620426b820209aa0bdc02502f502e606c80b8a8cb0b9c8e4545f80c242f40c986a6a867173c2b7851ea1d700d4875542d81160e7c03c542784b24d32a0ac2e504a2503e125818b2803049c0a453fd849615dc9fcc651232d4f862b58624a7bf50ec179509b8b36426c7d447bd83321ef29e6c2e504a14ede1cf8f72a75b377c7ac81e11e114c66338931883c706740f151758cc245d29d5c14f0bb932c62fc8cb08db70acc36d48c98a8e23229cdc873104a2322435c66910d54e462f386108c9b00b432653838ce615a435253738cb2455a996c46f0e1e1a9298bc3f109721232987c3730926461a3bfd2ff0efe47a2983c4a329794bfe25481dea5df12a42f993208a47173c29152e5889e198434852db8ca21022961c64708114af63288406a55b195498b502f8b9640ba937c683046a4fe2141c037006a19443238282840300dc01985b50b560802935c8a309622272934c89d095e2292803c097200d0d6e04b83dc84cf0d6c133520d83b20832900c2fb065905460a880b6a3e7023408e51dd869242128ecc34d2109475605891918e7a1d5402150f7a8be02c20cfc0a1033d43a604a90f6a1cb50241099280a183065484543c586aa0f1486084569a9b028412d92ac996f12a4a424c0d996e2b8c1598c0c8c9b034c874450b85661b32284d0e50c9e141428591910c9a14142848d4ca32301ac9364d4d9a9a0c7a0cfc417033d326612d890c8c2f326430b44558cb2170c22a517b806a00e4222514586d211ea892c5c525dd43de0f89360a1cb193420450e1811e045285fc0e110870234421820c954b12a4552505f806600dc10050578c2240f4a405055a85604c4124504f816200c41a691d4a05f066c961502b80e64076399875302253ff62e18659276e46fa7fdc91d1372053c4824fdf9ef634b27ebc5c9092a1b2a7e6c48f1a213efe3898b909ef73dec24890e09ef733e424a8c7288ab11542884f6b811a0a2a768c09300c1375e0c581489a9b0d9420245818d520db42c04d4b86d20f826a2c4bb0dd9350606d81129a6b0da485f4d2ba4d6218a694c5bd2095345e7688f7f09ba3e3a672c4bd290d32fe1f78fde8bb7176c2b3851e9883118435246f58afe205c42c46f387ce49a2369c5c90caa15349879154807f248437989290dea014c6728709124600fc0268039006631048a186d307ba249425588d498831bcc494870d0deb1bcc494845d188200cc01c803f124224d422589230dea24942558d17126632fc691cf7b1bae0e7c7b54d178de611bc4944c419242310444c8ce5124612ac079892499cb1bcc22e892898831bcc49484f3007e24847c7889901e633944924c319ba20e947b2492b8caa310246acf831ee20e7c6ee46f581e62262379c4d3007e013401c803700a2014c37a8935125624dc66b88bf11aa02b4498892512420f841dd84a11ec63e0c77e86f30a4e16147c0492b8dea24d47d886f5126a00fc48f892b091e3f5c492492b923e134c01f804d00a624841ed84a923b11bd601f8039006e00cc01a844b0dea249446a893712560fdc224867f0cea1a0c0568933120e195494e891f092a417c62082b7057e24c4a5888ec92571bd449288d5126e00fc2258923253a247c24a8921275a3efa46ac4d3007e013401c805319ae22fc056893112420f841dd8705124612941958f628e0b19ec1fb8c308deb1bd425089208deb248437a891f0922134c01f8039006a112c1ba870509ce0eec49888bf126e17cc8c3904b2092248c2e1892b297e02b4849866510e22034892915322f624ca45fc04f00a64f3c23d880b8cf60fbc618470586ea00e401a88010ffe411c7d190b5107621441f28923126e19ec22446f5889624842ecc4a107621506248842d11a900fe01f8920885b) (ReplayFast.packedGroup 6 0x9d417840fb991203ec57c4c89a1122c4c55b852b162a19a48f882bf23da2a9a07dc0fb13bd2f9655b852b162a16042518669161b19548ff4aef96222adc2958b1515cb004c4decbe5158d21b646b846f09f6217e1eb83d51fa61ab431082f48a5714ac42f87031605217e65e852b0e021bdc58986fd16221954436949f10ca20949128b0f10be2bbc57188c30a9a2c343d189de90bf14ac38086f716261bf4588865510da2c3c227892b161a1e1c24e885e90db14ac37b8b13092226f242fc85f15c51606248848f16263ec456a452b8b0219ec2958fdb154d16065778c890b022be426289de8b0314ac5538581160631ec4ef458195c614ac5538fe11622113c7ed8679161a0f9c644849d0bde451c1958ad50f9a21b41d683bb0a8e41fc587452b8b022adc64489df097e131c2628b0315de2be4571852b15ca2c32295c14f1092451c248852a8b0319f41668ae3215e2c34a4e8b0f1912160458889df097e1b0c9d48b0315de2be41dd844f0f991606166829921e616040c982f4991332244238ab6991332245888cbd242932266449061197b0b4c4ef4c898d0e456c55391b5161a053c1298b0f0afa153478491e302d63ffc095824898ab17fc64445af86f616ba295c52b15a92f9607889de8a57450c589440f8cc240c440692330a56103c3464bb98be2523a1c3c3872281160633890ff215e160435349af9ffe26bc7f34b93831e06541264b5f8b924b8c8af49b786a20c424d9c5ed261d26be2b294aa93570354089499fa3b60b9c806478388c211741554781811205dc0ed820d0f061e0217ec1a305f9266e9e59189049110ee21d9362931b1384071933892ff197425186d88fa7023c348868d24d21f4a36fc037024650a223fc4a302c2054636e86df0fe611fa008c18125b100360b880110e6a01cc005800d02a125061d080788fbb0af4926427588de09d22ebc1610fba429419594be82c3128c43a86dd094621d40b086de85b719cc2b386a682c3128c43a918b12fe25042f98161091e33047d88c5482c326342f986670cd2128c43a9249231625fc4a0807709a6175c36b8b17176a32749498161149e031416d827b0d3e3d524c6c4a310ea462c4bf89410be6481a4bfc87510ce128c248923e92d70d749ea494190ea128c36f894112fe1b4443a84a30be620ac4b5494192821b4425188750bae20ac5f24941894621d4831897f0da2128c43a85d7197a44244a0497f8da2128c43a924912fe1b7c2f98cc492ff128c43a924910ce12444bf406f864201ba4bfd0630dba1b7c31885890d8a33124b5cb5f22122ee24abc2cb05e125065af86de8baf17b42eb448586e629ec249848491f7060ca31424185b603147cc92450672090246ec237244514d629a8fe691b31acc83848ab91563aec26f8eb8915713842728f60901315bc31243eb8cea119c1f547c78b86536a3e0cee31dc2149c76c46a988de1bec33886a88f67221c4cf871911b91dd604d83dc8ee70d8c1ee460991c613d22ddc3d709f5145642c9045207d0f2e04c822e87170afc5c942a18e260a6433b8b9084eb0a8c1508713079613ea0dfc29f05ed06f60df89b3037a520c4db41bd837e26cc0de897f0da226ac01393bd13363f444d792c70f6620e44048fa30b76155407c80ad004a19742f38275259a184415e8285040622ac91b88fa837b06f40df89b31f6225042479547131906f60df89b3037a4ef44cd41bd837e26cc7d8894106e625ac0568025004e17141c587c10f8e1f147da86d10f661dd446c89ab0a2a066c938860903790e1e8ed82e7277506fe0df838711b20acc7fe41bf92ae21943b9838711b2172c01281bf03363ff64b580ac92af0e1c46c85cb1ffa25fc1f892c1299a10244ab86cb0d8e266c32a831d135e2504237849513193ff61c388d90b9625ac05682b312ae1b2c363899b0922124c32a898d128226bc18e910e92d703c445549578b86445487694dc870f25ac4ab80270a120094a6c899b0b863ff4a6e88110f8a01ac4a0837109260e1c4bf83b30d764a44a0e89aa92d7255c012802711f601ac4a085c912d6263424a8ffd1972266c3df87c310ca45548f48633135e4c8c14f9167015925ae03589411156255ca7889b705a63e9ca7987031a8a16ac4d7896b0caa3d3c98b897ea9e301ac4a088ab12ae4134a7854f38ce230b2a78c0f312fd53b614982cb05d9537e25b929ca9bb009401394db8cb2145aa66c2b301f202b2099c1330ec61d049d347cd8cd60cac2f784ab06ea0f9c3e683a69727053ca664b2b96560afc15e8b92a9271ae4a4954cd8bba411480941658c0617fc0b250a186d24282a65c0d7016d4c7624f931ca347089c8d14f2d80623cb2a30c5cb28c110ee12f843aa41b02249064c8d8d5e32320a6c66702992f4e3288bd299a7134c669517f8cae45fa57fc4a315fd479e35991e696db1c045b648138cb2204a0bdc03102f5142e2e5850a996f1b5c65b43038b560c0a3cfc5f50f3d30fe32a8c3ea4030d1c9004d458cf6351284ec2d12139303e2f38c0ea04b0b4481254c987de5332382c4c10e092db616e8b6c90271abc40941178d66045a3c6c66d0f19032634080c886fb1ac41be54678d66519a966c6572599516e17f938aa63f128c98f53678b7e516a812c1a3204947769b384dd21a53cb604791dc91a7234c8aa4e6d8426))) (q (q (ReplayFast.packedGroup 6 0x28405d4305a33e0cec1828408852302341484e2986b23da270cd3d90042048c1274e17853e1c5a6f4d01d00e91e1606a80e31bd10a567fb8ecb1d7e0d2c8764291811236c2106c12f20b50026082860501360a441b480eb00123bdc1f1865122a601ac127926d031a005c03040098c0a04144ef829101d6026c1b484d32a620a5400480eb06d23fcc14d87a516ee26ec7fb8ed71d82393c6d8834d01121932004c10501360a441b480eb2a620a5430284d313be3fcc721817f1c0637dc0468ded01aa47cc21d87570eb238943c2800900da06c4106920d03a24d846d1400986fe0e4c714835300110a56875829516e1277e14880eb06d213cc35092c91ded0a46202840b0ca20fcc1b1839325160476911831e820b047430681050522385c011817f1d3a44f406d80b10e8214f4793910f049514f601891d88523181429e82908f4b036c058900f23e514f629e87a49173105492747a5823a18340828e1709a63a7489e879181b643da29ec24b04a219442028409251611c40a191fd27c90a4612586511ded041608e817f0a7a037405887430f260a4434387a504961944082860d040618142028ca30f2222e4042808904160f841768ea31b560ad49b086bf223d22e608e81050a7a092c32884050f2205fc06e80b10e861e4c148855b0e82008c3068605210a00c477b824b1123443c75c479182fe442406e8251245e1834101953105ee0bb42798e191c921e4412d80891d0e36ac0fa92b68a7b080c08e860d020a14f412586510c0a10248208df28a7b092c32882f71be613cc202410581c2023408e817f04960944750802d0a7a04143c8c0b10c9a1d0c2ad9392820b18143069229049619440bf910f1dee38ac71c834d005a092c11c823504a215dc070808d23b604140708113210e1d5c4488879112a1e448c48291002622e2082c08d059e041484392b71b3a00046ff81d9205514f611a864901c2134c4ef910f0a9a156c98681bd0a7a40542a14ea181c20234838824b046a19442bb811d0c1a181475092291ed63bdc6f34f6b849608d432885770202461277bd04108113a86a98840508e2032c6f684f31bcd3866080905c823b04747508e191d170234733c0db20e10476125915d023a399c2698ef69ccf035c0be8e6722124e9c12d873d1d161d548f94ef78c0a035c0be86510812443c8208f6b004644249d3825b0e823a2c77b8f2d1dfd3dae6fa8e371c76138c733c17d1c0237d412d8f6a823b05f4302916b01ba02c439e87550e82008c12582350ca2080c2028409221e04748b39356823b3934733808d1e5a047473784d32081462616986e3285203f2887c039221d45ae12582350ca215dc6f5916b230b4374202516b8406459e08082eca2bb092c11a864904a200dc80a8fe7221e14f221cc439019d447e17682f705a21c5a887c65108120bfc9ec510981ba4aac05850ed9bea193472650d78142494284ac47b081a493a844c35f086641fe074847aa0e3447c0895067804e461282fc4a309521eee5d68ca88a5714ac3dd8a54a08b071ca1d4281850201b280bd29729753ff607489ba9f7f07b45e9c18502c509161228bd29f6701dc1df83bb18ad3e6633f84449327462ca5e899292ff128c90f897e801b07640064f7981aa034c6f74f4d91aa0e841ce8dc89c63368c1cf8e309dc7128422787eb22d13b8614f8fbe968f172c0cc86af06ea17dc5a3882d0fe2219485a863524212d1e31f863326351bde32486f7168e1baa76cc3bb0bd20dd424883a7212a539a2bec57d06c214cc99a4ebb8bde4b82290c3150a4134d614f871305e1334e1f3916b22d1217e04c81908bbf0acc0cd85cb0bbe0a9a42dc85f07aa0f5c42d8fd304560bd228ec6f90a391b6e0cd86da99973ef47d182330576435a65ec5e7196d2dd62e58b74996f066c1599304991347e482c4c818b6a16b425b8c8097cb0fbc22f840696ef00cc69a4b1582ce405c97d80ca9627146c9eb93689623026c1b19386961f038c8684b03848e4c920f7c09d0c420dac1ee41c9824607bc01b83670a363ffc0e4837719e12be602d94e295df04ac0b34ae59cf2097c7834ae3806a00dc13d4ad5806e0624030452b89a614aa563c5eb0bd217945ac4ab7820a0bca553d2a51f05277e0c080e124f60a424dec05900be08ba436c4dd09b63de2383c5a70b3e417a30bc617186a2f5c15c8b788c2f185c59b82bf1719185e15e82bb164d16fe0ce94508b03160452a8a7f094a29922c0cccb0952129c522438599360e12295ccb70946291a1c2c61719a633e213ac2b705e503ee4de852b162a03ec4ef82cb156e0b3c7ba8aa681f748bc2958b15156e03ec13a8b130e1a1c2c3838b03161e2c442f38013158e03e457c84a312fe1604439886f0f86411c7d88ad506e616fc1df915d16ee0e141f28fb284eb03ec2958b15156e09d42698ae315f203e4563801305762c44436871115aa2c3c24a83bf07b23d32571c27501f614ac58a8be50922128c5888711161e48942f3906684eb03ec2958b15156e2c0c3898ae5162103ee07d9141162503ee13a8af901f62bbc4368ad5092a2c0c46bc46f258121b646b829f27f909d607d8aef11ae12442498275160503ee55b80fb158e14ac58a82bb1ea903ee577852b162a03ec581908910da03e4589922515f232248258ae29913235c249827595aa) (ReplayFast.packedGroup 6 0x1944030840900324bb2103c405081619441f99369049d067e021829f1f3e094432882390812146ca2240438a8e18140218fb5040e067c225836d251a35a40758285032a474c911871911ba17842008649046a1a7c66b874d007e16b42d585e3060609c4246849d009a0c0c2de8271092e03cc41a8fa313264dc2181c90312363dd44e642718b7a125c41c880d04e2195434b427192ba271c4a3904d130908261b6847a80871e0418180090c0a0a74103836d041219441f7824f08f6134c42f804308760bcc9b0833c8413081c6b4928d053a06542048271049e102418e943b04111e06302819e8c1b3a6c78e833d09c63c622b3c5bd0caa415a19ecdbd1d363854043879086071814103836d1612161c2c2830308121944127814111210c0e103836d161209c43d0824e833f092c12886510c1900263c0829f0011037e1b382ff04ce159c19e4009833e22ac200860500121e0494691d301d60db41f78d6907e2191c328819501be45042a3824f028210ec448806d023e3fcc0308c0f0606086c1d688cd119620d430748cd8b7a170447348cb9196081447988f528162412465c8cb11d2502c46648ab80121814103419f80121e040ca82030c0a10149468d6901d6067c12382099f8e102418a8208833f1814004819f0811082632487a50412422a448c6470d3e416a3d2c04d27b11e8632485870b0a0c5434f93d88f0b04ec940478181be53d234fc6010e99183613884088a771924125449b8066049482d40df8012037c1018605008510ee02c804d257e10c60a0905a856b02246d540438d3e081c1b6928d1ad203ac15a8043028e050432383ef08f613cc82d804d0e9a01b42d5821a856b093ca028fc70c92194411c8409062a008402682098e9a4f9c0364207880a102c328819f84e2093a09dc23b27f1047e2c28cd700c1037e0048605049609443288043880a102434e8270801300240218feb01be047c09d860d1c723dfc45584d71eca3e0c1af842b060904ee7c284e31f21047e7f5811f0c1a1e9471c411f9fd61e94721410595de3f9c127404381be041435080eb00121424021813b0c1a37cc0cf82071c9242543068df3274e1d043d8873b0ece05fc029834506be0d94651864d1d723ad41f983f520b60824a5d8e19023e15240a98e86840f00243068d711d46037c082826b040e3abc1f784350e6e4db49ab8e7f01fe06dc3c08daa833f041400480df008604ec306953108da13bc96782071c92067c6b88df30a12493c9a5841d04a6097c75c88911d0e00e412781871fde048c29d905b26d9081e08280df01d63fda09dc5090d4203ac7638df51d9e04ec72693a70e821ec41039095068a0d7c1b28ebf26ee3ada103d53108da13bc7698df5249e10741828ebe827735cc755826b1d62400c1f784350e6e4db49ab8e8101fe06dc3c08dae8087037c08286a101d6002404682070c1a05fc021813b11560ad4218864d068a4252218c5091aca398c887835f08f60a562189324827702346f380d5027610ec14a8759022510ee06a8d5d011a1a841378dff0876126a137c50901d600dc091905b19464db423d826f0cfe3f9a09dc0d501d6134ca98846d09de47cc71a87530e6604ec24dc2e71c410a561278df9221e05ec715413b81aa023421d8dff1fe6024c6ce81db00f20e941828e2a808718340468009020a4dac02180db11561e1405890890e7a3d847b18755273d010e9b5817f0c1a142470d8e331aba38d426b80430ea61d543b3875f052a0fbc21a878326da15546fc81b702750a561358e211aba029401a80eb16e24dd4739825304d236746ff905b023e4ad2103c0df020a002414a8e8b040d0ad626987a4840f023406f8009020a181471b8e1d1c7637ac27180d523e61d4c3aa87330f421fdc1038d5f0d7e3ec47da849b056a4a041d9820500f236826afcdeb01aa38dc71d84e323e61d640168d5f011a03ac70b922f05ce388c01b8e0102ee37ec12381231fce416c8c99327251138069ce8e2f1c4e091c7f384011fd1081e6f580d5001238dc71d84e323e61d4c399808d020a037c075846d09de38fc7508171040e38044a08ff301263682750cdeb09de38fc23680d51c6e38ec27191f30ea61ccc3ac802d1abe023428480eb273a389c2008e2f26da0b9c7118ff304de024c95b8da103a22502717c24f1bf6443c0128f2d1c5d0a560468e6705291e162698790852b4dac01a808d0a1238dc71d8d5f1c7e138c02187530f6a1ccc14a840d07de10d421986531c5e4f6417c9384852b4dac71f80a526ea39cc6d08e0103b225020cfc2e71d5d037e004840508160fcc1fa83ef1c32467c06f860d033e3fac71c88ab1ec9067e06f860d080a0fbc004810520064a6c205919f0a8648bc173819f0f0a0a544558e491d0e3b0c7578527082e097c5df48ab804605fc04680db209d0a564558f5e81bf002406f8e431fd63c9c3d240df80123a8420283ef0816467c082900301be0a52793cf2709c613947c34f279efa13847bb40df9d420b9c79380df201f036c9bd500381ce3fde9178b709ce7039c739419f85ce1e143d28e491d72400c0cf8ec28f0b37cc6ff87851c42379c046843a9ed7041c07e4f278f0a388a70cc0371c313a8604680911d8d39ce13680ca9c4738dc6fa8deb1c02388c048843a81bf02c49d380df1ce53a7606a843a8177)) (q (ReplayFast.packedGroup 6 0x96c73447a1a76e3e122aed0af05ba15723c2c88f115a053c44942b5856a3c823c0c0d501c2396a15acee70a4e3c52137c2b504dd003678c8f011e5e39c46e8808901ae003213fc299059a09fa3a6c2b30159143e271930c84ff0b7413f43c18a1e3c821a7c3c1069e29042488a348e7f12445af46c181ae1b02095c54525f204ac7f4472d8e5a092a24dc377211e126a396d40104a11bde33086630cbe2efa327c24b04a2193c0e6413d827a0082360c25b0019093611c824c8d3f0ff4a21469781d22dc20b2c12302c91a5602f92a28c174fd4a2341cb87e20ff494e955e8387070c0e585b684e3416c305404b84e2012a1afc35f0681193634a86310d2d18360cd93488c17508c010455b8ab62c72303d36f01f9178630181fa8abb180c8b6455b88561e1a290ce591e46097c77441cd839a4e82283c0db210d126e010905b0611125e248849518dd107e5ff8d471a611066070937e8097012c6f080d71be10f0e2158544878328dc533849314f90e3e1fa83f101f90d3e247849514e109fe33e827e867b05f40b88dfc856b0234303426f84de181a138c0db04e102f606a80bd022509be04882b4841b403c9d34207806e061403041c59f3e192490140dd90da2a9a032c08f0ab5012e06e80db01a6391a021c34f06210026021804b23fa083403283690096123402191fd00121814035806707820f8c9ad84d308e22ddc19e406580961234917804323fa3ed4004806b00ce0f040e284d32a6211c4236846f16e226ec0cf80610c0e0064283831f0c1a1944277824b00ca081a0e2c04b008647f4033848d00d60e3c09e83c11f6a18140e283c31946067c07591db092e0bda0e2c04b008647f4033848d0782002430680090096010c8fe848d00ce0f04303806b071e071409e8fb50c0a267c24b829f053a106470b89bb0d722c7413782ab083e148224bc24b0aee0bb4328840919460c7c00c8061231211d438b448d82860a6c12843c38066416a1e0c06b038e0e3a106c06b080a102c1f983f51c320c7c029820c871f093c128865101d60c662048ca327c50a3612d828c86070c0c7c2834d1ec90c0e1ab83491ee5012e025805700a210ec09d806c84e3038406a8de484bb07fc03642079c1e38346f18e111c12382c1818381083a1eda0cfc0331da1012e0cf80430c0a125c103829d009600cc0499281091a01848a98fb1049e49b4651845f0632126c00d864707e209741388ab7010647b407e42719c2e267c7b591d72811097614e922f16e21814175885f21d247b47ed8f6b070a390473c8f5715ca4d2a025c605033e081c0218497053e0a74138800908320974025860c84e33bdc1b492c88097081c0cf8043092e106412e829d053e1814a1d885f01320dfc0e889bb04e2012c1c783c11cce0f0c2adc0871ba10f067278db11d923b049d3873f28590e3e6fb8e3d09c638e2025c03b05560e3c011869f1c9e36c476b8ec91d82034c2ad855d0a9a0e7c045804a871f37dc7218ded1c7238c42ad80d50eb509c677b90a10ca209c212ec043092e0a7c0cf80090c0a0b9c17589df04ba1ae4a41860704de178411b8fc101ea267c12182710b4e49b4010831527d909be303838f1cce36a47228e931d3200ac7bc80a107821cb473e817504de3a122f0c5e10555181e930925f1b751786290855d0ab617843c8864d1c8917867028de31bde00b47bc9087119e265415989268a433a643c88e12883f1534a52425d8c0a277c17582e7053e48bc02180090e2e3ec436a93bd277601b4020808504ba0e3c7338e931d323ecc2aa8c5284bb0bac173825c88330a7414f922f0896010c28480090c0a00d4052908916e243749b5810127e60fbc22f85b101e6102477b90eb0616021404c806905e6106420f824726da524c35b8716883f0a7c1558035053a48bc127823927b22c54290854303ee2b1c12e92d10dee31d4689892b1a3110661c78e671d2a3a4c26a8e96871f383c70684e31bdd097630b8e910f22381a103c043092e48bc0cf800909a654c4237954708da11c45b88207048e09c403080850132024c04d833d09de0b9c0328703071d019617381110f2236a474a8d6b1c8a3a4c74c8e911d2e0d5c30586070742493c942841900ca018c6b68e8f0c9a4d2c20f882d0aba097441786c115310e3e0888e131c1a378c6f78d9b1c22381c1ab802d1ef20e8408a91dd0ea61d5c000873327821cac03c855d057e2a6a103d531245e067c2388b710086125c12794051f821924328823908124a2c246838f040e13e461684b701f912360198784840f067c238824f0ca2102494582391f825014a98922f16e2134c021849700120e3c19e819f2a6248bc2388b71280a3f041278651047210241c7910f2a8e11bc26980432876454c8cb803f091a178434f8e4f1b623b0476b8ec91d06034c04582068d3f036c8ea45e19c3e390c71c8e310aaa3032246c9c711c2271465e8918871f13bc173811101fa50a4246804d071d125e128824b0ca208e4204814922a60c543d2806c833f1014328819f08770a6c125419f8086067a181ce111b360e947054207816205ec3a0419f880a1944205824f033e09c41038059062e01b2138c017009a49b48a9806c840f0fcc030905b00d2050418f419f880a194414e824a8087010c0cf806b00ce081c351836d08ea3f2c128824b031e) (q (ReplayFast.packedGroup 6 0x2cb471c8b94839b07346f24ea794a23a9c503427ba0124f2c13d868129153ade155898b0a96263a75ac0612a02059a21bc68325ba10dc8044eb18082534a74bc5fb1d2d3abe97b8e969d5745c46e54e7f8caa39fa754cd9b1539391638085fb1c893a9e50e801314a93a9611685ad0b4e42ec2b8862506c652aa751c077089e297a750c5a7025205aa74fd05b0809122e35d848a9d333a64331866915353a6650a865d14313a5e31692a70c552ea65d48c969d2b18b42fc85829d27132c9e884cc9377274c4f489d100262792221c3ef26ba26ec2214e5d8cba4bc43484e5182ea14f25f3c66317cd148672885211cba096c7754be586c62f925f8cbf11e223b9c0f08dbc82d705ac0b14e918b4e4402747d46710c905ae80c816a9ca3148412c82571ca13a2e1f784089d13118c0764e7b8ae2454a5f1c65d0cd22f8a6e3c65108892f9e32f8be689b33d0426c8e7a86130c241ed4be38cca2f8a001c02d0ea61d5c3a380030e552246448839d0742371a725c0c5059604426d6ce4b1d2e3a7c74486c11b592e1e33f8b869d0f128476c4e8589422d1a741c3ef2a4e51d226cc4db09b23a8a355c51b0d5538162648e049d03066c35a944c9cff1534a73903d118539f62a39457205139ee79d84e51d512b7e81492ad109e163456f4e738a8e0c8458e80ac82bf0ec40af4e638a8e40a2723c35f1c8d107e2a3841e9cb71ac42fa81991f591f4e274880d0fa539668a980fa9ca7195c8ba4e4f882e139a404c5cf1011393685d82ee9c93392425784ad1939392665384b11999236627f85f111b1391e8598342883f454c20f4e458b9e18aa721c5cb1f4933161958cc49c834f6c3564e3f88de13d271ec37506e62fd271dc19b033a2aa269bcad900262ab220fc41f1a6d38e68648d7296e32dc40884e378e2a41ea71ac6550d1933162ee81e1244132ee3879227053243f4165847908ee2b8c85d4c15982a33125b0c65d29192d7603090bb20312c965b08b5d00262c92321c14f0c852ece5d98cba9c6731940098b9a8bb7051c2ed4807900e5102207c2d315e90956a2e8255081d38be80691bb238d16662cc84869c570dd4813916893bf0cac4ef45998d6a1662713d1150d8e172c07d45678a9a159a711c30b26cd38862a38c889c3b08cc4094e1b8ce64baa70bd17d10e1384e2d583989c1f19bc11990d49c1b3f4c17b4e0b8bfa0854a0d4575863a15d2704c7dd1be33f146f84e07895632ba702c3851e8d380e23a8473042d1b0604486c08b5716942d586248c2f185c7984e01986642da082c187020937fe88184049bfb4db43964aa385fe4da202ac05d00a903766fe80dd154537f606e8ecc8ae315cc2b880609baf04946eb4dfb8b4a16ac314446b8b7a11aa619c5a70b5a18a2551ced509b23b22139c0a704e6033a218c711037d04f609e84050ca2102c125843b062e2a8a09ec13d080a30cc3288431049d37e60098bc298fb2fec63e8013173d015602a83e09bef3e2473b84171ed937d614e80609be7191c2014df1857a40826f6cded152d37be58f82b3189136866d08a969bdb284c15d8a289bd70acc5174de99e4e3b1c76784df1d9536866d080769bcf021c6f441af83560b0c9d9412da62206bc096824886130d8c1ae8308985b172c6164de5a62216da6f1c61d0c420bda5acc6d9212617cc2fa8b589753301464980131751378607992a89b9b1974995868e9b97195c3474d9b9b362a62619c40507e6102c8f0806c89c7138c61945df9f861c7c2ef4c339e7e3a9c2728f3887a70f4c1e6806095a7017456944e3986613842718f369b77026c0364dafa092408a6d5c659264136a61ba87ed2a2905860b087f3090d30ce75284df1d4504f6202865107ea0fcc09e824e8d871b0c6194da19452004c5094d9d8b4a16ac3154d9b945a004c50b4d739712432c6264d1b97f2004c5ce4c2b9a3630ac0098bce8d871b0c6964d718cfe46326b6cd27185e004c5e84d6b9b4607647014d658bf2345c8e2428181360a026afce691cf6149c7294d5d9ee23e4c2938f069a63172c6984d4786da0da43144d3183361c92690cda703b2394a68ccd0d25fa344268bc36d06d218b23dbcf5d0f6e3db2361c01317a908a637e86c2843f3db495c8f048433086410f80608447088c11480609a2729b42508a4e997b308c5b4859b178d312e2488c4a98eb17f403d922a98a740ec8494c4ba0921b2442e90651f462142618d1ab0ffd30b62e180fa981f308c15d8bc697ff128c24884e689ab345c26a8ec909ae3e0a26ac4d509c63b525f8cfd503ae076c6dc4bbf80262c9a5c3d43926b92d7e26e8114962b1ed4198471b8e362a62589c087022909368f1824c95df1acca374245847a09124a0c08b1281230e2de88c295cb12bca3440bb81a602ea563c3f32845060e0c78b12826b05bc09a41658306059255bc5d329c12a9e32f8d2093bf17bca3546d38bca1b4a4cac67f29d114ae29594848007000c9a14993811e4cda495c4e321c1249e595892718960ae45f8492796562e1a46ad039205a4e420fcc59f0b4e07e2467c8cf011e023478b48cf9d2e024476248cd811e021c6e6424da56e09340b548cba576184a1adc36906b522464488f6091570acc0f1486d9e9a30c446a400d90da00323d2c7a51df122461d28dca90db39c4780825b1e5d20e69ec824e8f4b) (ReplayFast.packedGroup 6 0xb4c16681bb0012284a0ddc6e511520b941748c5f059a0b4416983370786089c17282c7040628544f58ecb13a21954159947103750f0e1e19303059a0b4c50b477985ca18462bb80fc87870b4c16683c31fa2285a1e1c2d3059a0cdc16882e9078616e48548a1687870f0c50b8fd9141d0f0e50b8a15142627ac2aa84fd0d6a080c0ce85eb0c2220d450394b72286281219bc2d3059a0b1c501833705a60b1c0048a2886df46d42ff83c2866f0cdc45482e5044e08ac28e872c86c338b4720911a866f0b1c19b80ad06c208ac11382e505a20b340c294470aca1cb219bc361044e17ec19b86af05ca0b4c16882e9058e1ae410182b7145627b476589d3029e17c45fb85cb0ef61de4818836f283e425c51285470b9e07349d14361866e0b9416982d1059a0b1c1b0460b8b7a182a1b0c203145627b451485bd0c1602b42ff8679030a511c2a2819306c24fd41288147079506160c2899a8c17201ca604337a9060b4c1638a2c83d74be40f583370c1522a616982c711320b9416982d1059a0ba4630889319ae318c45482b3111a089c00488ae915301340288c67115231944814c67809a01444da8c658da248ec11748a9833a053c2f88bf70ef640c445b88b11fb2507c4544c63911e19c40ce8c630cda053c2f88bf70ef640c429685470d4d318e66b88ac98c30b4c168820318c631844474c63859a0b4c4494c6199ae078c4564c5fa25245cc85d4c5d889638d22a8c3250aa2496a627c6af1c8506ee2e58fcb283206ea5fbc2f105ee0adc8834b9b806a44b25a2cf23019d15e6388829f21e60a5c2bc90bb05ed2b3e18e91208e6f1ad463f43af875e131c25e82a5187a1b4435bc0091ad911a62f784ff06ea172c30643af8d6e130c25e84c7093a0ebc65a8cf91a5a26641f787371ef610142048ca308c60c4c23491948e6f0dd424187f310ce29ec28594d4875f004c25e83af187a2eba1d7c65d00260fbc35b84c3097a131c24e82a503be21c44068c3d17aa24445e1903b18fa477c204844b06260eba35bc4bd098e0a9432a86b7187a1b0a36fcd67249e358235bc4bd098e1adc32b82a50e6e4ef46154479a45e3f4423b84790dbe28ce368893b801201da36fc0090da2004c60080f1147911e65d39547277a2e7c3688ba1094e113c6ab8ba488ef1b7c1518c670e1a0a8c8a08c66854728cc62e8b450dbe1c548d086df18be31a423b8c4f0be6127449d8b9b1c6619a415d86e110de3f0c31c8acf08de0a8a23bc6df18be31a449d8b450e2a31840788bf71c6613dc27c847708f20f5c85d8e0c98c31b7c5a287152341317e25f840f168b002463146df8dbe520c5a24c5d81e22fda5a2cc690dbe3f446328c5d168a21cc4128c5d189e1b7c7e88c650da2318c24093bd18bd2d1697f8c4e8dbf319c36f8c69146603c45fb922f1736318400482b918c62d1438094fa98c303c45fb82d30012318c3808f3129660acc56746df98ce317436b8a3318c23fac5a280f117ee1b7c5ba91a105960a4c5678717044e0bb27f5cc6114661b5c62e91ed17ee1b7c8d08293252a1c5a630cc5d245e486c36f8bf698b7124482146fb8df612fc90946df97360aec3348e331fd62b3c7e88c670db618e4159886b0bce17b484f865918c63184434887718be444c92986dd2866124424e86df18b50ab69ff8ccb05593fae14f800918c6089c38882f69fb7424c58b46758cea3c9a7ead0d9217618aa13dc29304f5266e95b899a9f97172c36347958cce1e5425683e7203d1d6e1a4875a88d34f6421d446588ca11a485d4fc18caa4c527c8c6550a8e4c5276ccd171d2d2b961958cd28af74f1c7c893c715ca12b452242a38e1e089c76c82f70c5a0a8c033857a9f67382c89c90b89db31c3c42d83d707aa3b64706472f89fe1cba720ce4105ed3e9669b8ac29db307bc76c4f978cd6277a7c9c22705ed3e465728a469f0f0b947dd450989fe06747cb448b8a12122a21bc509086d0a5628482949c5f14247174dfd8a1237f27bfc5092145070e28481c29ef3142496e41cd8a120732140c50905013dde28492b2839314240e44b038a122c0a39bc5090e6d09a628482689ed71424a494f5f8a1249ba65fc509197d02ae28480aa8f1714243c54f4d8a1241ba7a0c5091fe13cfe284941c9e7714248e341e98a1207a279cc50927293cde284936c9e4f14249924f238a124ac278bc50925bd3bde28492868853142421445b78a1216da329c5090ca509ce13980ec9dd705042914ee9987e01da366c2fb0661045e08b86cc9db30b943564ed78b4e16b43124ed38f0e3a0a768c37528f1111650f80131411037e18a81488153142433a9127188202a406f84449d9f142480593809d9706740cc89d29d9351445484ec78b9e18a2762cba50026300261fcd0b178e004c6114bad975a32b212ac65529ce218c40686af0bca153412a8c3e9c3338640974095812a01fa761ca2b05762852750c65d0cce298274ec65d0d1d2f4e32e8d2a82d72f4c0b54e8981823a226d7c4911b5d09ce139925c83cf079c7504c75842a31d2146c0d70519375e0468e9c97cf19745f341c18382375a42dc71110b53afe0be90be98a31c54628427f8dfa09fa669c4ab19a51b6e2e586da851b05cc14645d78cd6175a58acb150e393ae6026805307c138e604e836921793796159902e972b014c02683da965b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa362cd81f513ed083653e86590b8604945118a0d046605bc2fd8f41032e01ac4ee82b30e4907d638082d11d26456a0b7c00914f104ce4318fca824b48bc0048a790da229f411b80f9141a049446e8a750cb2474403591b314fe04cc4fb4125941a002453c86d114fa27742e58237049e476c21d80f914ce03d4453921b23660a7415589f70cc605bc53a814909fa049412182b1056e29fc7d78375149105be36885cf02824b2c82d8021069e0c5420393ed08963e42099ca7d146e0d3c46940bb85de186c6fa403b807636c2057d017015d00ee01c8dc9006e36e401a8da7009a368c01d808d00ca041c0b78db3026606c494580bb00d905be01c8dc9006a369c0e39045251602ee1bf88c51b8900ee01a8da71b464e9c3a087b10e7a008c06a80bb1b7e00e46e480371b72005c01d8e511bbe05bc6d98247041a1c9c0b88107051a37140fa80371b7205c4083801724a90a3628d9254841b00e46e4804f00a235641a38349069637146e88dd50a361a6c77b416f806a369c6d193a70e821d8c01180d50072372401b8db9009e014401d816f024204dc79690850a1a37441a393e51b8903f61a4850e817700dc01a8da701fa083405d8da2841b083401a8da7051a0ba43a082b485d300e46e48dd1006e00d407e887f1b4e36e40b980d71e5a36c2146c037006a369c01c8dc9083a377420b8dd5081a36e402784ed228a1a1c14642b5a74e368a106c0351b4e00e46e4841d1bba105c6ea840d009e0ad4276820d22890ad601a8da70072372401b8db902e600ec6e883491b4636c405080651965083614286770d4e00e46e480351b4e105c6ea804f081a10746ee84ed041a36fc02791450d0e00dc6dc80351b4e0a366d193a70e861e4c14640bba34e02ea106c40d082e3754351914483eb1434a5d4107820e3a6a087cae31125041e70a8e67020e021c1748dbc820f3a6c1f5820d1b7a07d474d810f1e3213740838f1e821f07d474d82fb1cae03541068dbd056a2ddc0758e151e1a043c78890d7284d043e1068dbd1d36043c78f84d71e3907d617d8e57041a36f415a83371e322ddc0758e151e1a0d5ca13934d1e22096c77381f527b90d5e17d8e571c2a028478687490e7a4d3a19bc2fb1cae385405089931d350c3e2098b0e85f7083407f8dbc841b3a6c179810104190b6e050940c841b395c043820c856b53fc15a40278062009c1a3930c856b3c3474d82b51e32023c0ca8357031a3b6c012805700be016c7f98ee7005e05b416d90850eb224ac78e42b59e1a06541ab8e9b031a3b6c012805700be016c7f98ee7005e05b419b85331e260f0480892a106fe0e543028cd91e3a40642fe94091b7a021c15a93c910a60be4206830f131a1eb478d87270866035472b42b59e423c5415a82fb0abe207c1874533866e2c421abcf21066e0d5c1a98f1916223c4a221c0e306b2136c9864337866e0b6c74d43378886395c1b084431cae0cdc78d80e908ba490a19bc3371c29126e1b58ad4866f02c422584431cae134c39e87551d3613dc19b811488873a6c2698e1501aa464493e43eb9e3638542218dbd010e0faa221c10701fe3c7c45c8e5687d73c6c78e8e1509c24de472b836182020bca106c20d1c290d7e39e93a6866f021c9cc8dbc85d3021403f42db81b6385213cce651b49089650a814f13f908862f78cf483d70f5c99d40a987d6119c0f1870f218a0fbc0f58267015243ba0f5c467224102a625e80a8818f19b406341e38e1e11bc57041cd8716223a0ddc71105ee0874115822d06c104be30186ea81db0db4584806081bb12ec27b40c78be2053c81940bf85d202fc8da82e505a60b3435c80ed01ba19ec89383ef1e4e41d43c5823b0b3e14cc2be8f9d282a0894110812f018e110a097c4631d05037607682cd05d202fc8da8fe503760cdc45482e505a60b4410182b701ba551c27b800908e211b44fd8a8b152a42ac0f182b313c503767ee8203039a089491d812f03d609e416d80dd07b23fb41b19265093503768da893b01ba29e44fb8a770c1629f216dd1b50012352c1af886d149d09e68da8279068221b4139c009149d07ae338912922e6517c9a241cda36a080c57c89bd04f207347e8800913f62a2c4f188ab152907368da847b1276037453c89f713ba1ddc53b40ed817e0b9429d91a4817f0b4c16380bf01da52543bc40ed85a20b9405f86e5115208b411386e705a60b1c35c80ed039a132a076c22b05ca0ba41cb827321b213ea05fc6e50dce0cdc0dd88a905ca0b4c16882e9058e0adc05f80ed001227ec101861103d645043539173152a064c85589e30566078c54582db0e591846374861083d701dc527849d099629e48a08ea3152a19548cc8a3d233a2a0c999818580d6278a07ecdb904b6369a076c2e9059a0b4c37382e509760adc16888a9066e06eca3f800914da29e40769483152903b64fd912700ee08cc32a84911bca278c0c2812f0e3207ac54188c1151502fe37382e505a60ba4163880728fe118c07680bf01f9201e17482d115f21b9417291290dce0b4c004923b0d72201c23884fb00d6238a403ca9500ee1954527849d099629e47519199147a0de40e145af9a4a113c03b439788e211b485d41cd87e2092c2d792db04a201b41cb81cc8ef73c8c86e43c3856627420ddc2d303760b9416682e90012284c29d90788377) (ReplayFast.packedGroup 6 0x132c206804f009a014402986870d7e1c5c08f8cd70aae112c00489ad0b16454c32f8491066e26822abc04f009a014402986870d7e1c5c08f88af19ae37a42a688ac89c7013c34380530d7e1c5c260847b00d603e40268051023e335c05d8de909c6150c2a688ae8a871d3446d43af8516047413c87010a8614142be8701093a03cc07884c9075e155c1498ae28aaf195401c80171ae22f9c371855709221b22371c039006e00cc49b8905123a3fec4b082b91b6a3bbc1cf8ef0875f0ebc49446c9924a243c7ba88f48aaf3edc8ff8557124a0a34487457d806e00cca584557920a410c47a4543823a09e408487010a090a2e08e82790a860714145857d0d910a2e4cb8687009e013401b8033006a014402989c10e2e335c371811f136a155c2a68dcf1dfe39bc7a8825f03c20a2a364c9350e022734009922f12351a764c48925057a23d232dc039006a19246e34543838a271437e85428aaf0eec4af4543823a09e4a64850509df03cc26444c3898614121f5c4bd26e1047638a811d0ced0ece4a884b911390a8e25c88ac823b1c543898279023a00244b784bd115d047613c84ef081a1c0c00489c300ee40fc437871f0e1a270432a82a311be0064029806b20d6047420542a39f960acc960893101e21342145c91b29a2240a13cc2790e060a2c44e827905a650da145c27905160a8c1d983eb001210fe079898287d71c0413c43b399ae00e445288ad0e0a228c252832b1ec60ec494e889a854725ec07980ba851709e401c803505161284255843f12c90a2e13c81c5007200cc151828b1ba6002445f8039006a10fc4b7428b838a09e4151828b006600e401a844b0882155c4bb42a380120a2c66b803900660a8c24889b513820cac45f8f6309be374a151c03900660faa145ccd70072265c4c7880b12ca0cac1518f63127e453c1d9828b055510fe33d935c8547335c4c7837526621fc440c88590a8e0a8c8a9898a8547335c4c788590a1a45dc75b828b8df2264213cc1c50cb60a2c1ba843f054609e42558543006600e434e427985460714145843f0cb600e401982790d3b26642abc49107d509e60198039006a071432d828b095e09e49278d9e85470714145843f0cb61a7429984d3007200a4019803512f2220c257904d054609e475e84f51c7e233406a844b12ea195432e81df10e22034348868d0302151c8a989690aae4c3234ec1c50516196c1ba84ab0a861c5434cc009138510fe01c80350cb6273421f897726ba5324322c683138a246c0098611926a15f607888b6887f10fc4e64543a07e0fa61f387ec85170714145828f930e03cc45b428b85162e6c01c803508ba4d74a64869b0d0626144c4890f00262494078850485170714147828b0d3625ea145c1c50cb60a3c1f4898912c640fc33384b110e22034452803309ea3af4225846f01e223344c289250caa004c3488e3503020a2a1f4c0f9258200fc23780f3009e0134028805311624dc4009922f11250a3e32d803900660fac269865b006600e401a869b13120e144b18279207e199c439887110321f642be8033007200d413c8963009e00dc0298dd308f61a6434e86a10d0e150c30889810c8a17742108f2907d2096c147465b8cb6254c38a86768cb700e4440895f12c200a400a8017006a134c33b86050d36254424886c90946253ca648b8717364d744ae89590896196c32a9093235e21c481d87d317fd1b2624886f30e22257234dc0f30a0919de004895a8cdb2544079889c8c8b00dc01985271b6e0e7c77e4611807200cc7b78ddb073e3e02306c9890c1703cc9b8458b92de1c144c141c59f6a005c00c8053277a071496d926c8afb105c26f8f628a6711745cd450f807200dc2fc93fa88b752742fd8cd70066014410e82d122d9108e2f4845a8827128485a43eb9122348a1e0cc1915290ede8af86b306e60664a72412b8cf204aa096d1db02590e3e46886c886df0acc0924357a7b2194a19bc5c30a963f0218fc24d1de50bee2fd8f4085df172424a915705d321943e18cb8856b12441ba883b20ca1ffc3f7880d0fb212ac1f386550cc2113c7719029084613a4348808f076e0354a56428d846619a4704420da0f644e40d741f588e2102a0e2cfb1277a0c7a0b7ca0b002629ba0b5c77b086a4792092c58b0d8d02ee05d91410e1605ba05dc0bb02d605bc53f81251446229c9178a0d05c6004c1558711038a0a7c23984751c9905ae05d8a7f02de049451181f502d60aaa0fac21d086105ae009922f141902ee0b7949d14fa05bc50680bb14ea05ac453851d055619540928a230e32277411981f513ee0ae46f2834f071e466a0b5c8a70a3a1c641f892c123361c04a4c825c817705bc53e84fd0a1a170c10680bb07e2328c204831f003e28dc524837104ce04945118a0d046605ac2ea89dd24da0acc30686490bee42044fb416b8e0228342fd8b6d181227dc97c8547219a29da05dc20d146e29f432c85c3141a05bc2fd812514461ad44538a67069e0dcc14682b313ba1c042ea8227091a50c498491b9075a0dac05d854705a244944fb816b06160ad453b85f10a110ad633c91b509960dbc890428d94ce0494511945910ba3ef4146420d941a05bc35c8a7d024a083417482b514b219ec05542e9824a288c159806b13b90ad627e812514461ad433782330cb2299c1f38645213e)) (q (ReplayFast.packedGroup 6 0x2a615e8610801b047406b8033007600e4001828b03c202a42be800d120509e6019803b007200d413c40a9800604740544279925a39a2054c0d7006600ec01c828b03c221b424e80a90afa23cc44780f301e223d4a5988ed06ea0f9c45e84870fea1fcc84f886728c102a69e880d7006600ec01c828b03c221b42be80a904f203cc07894b30d3a23dc48288bd0b96438a145cf53073e3d2a13cd3d1007200cc43684c31d2502a62be93d1006600ec027804d006a014402980a919ca12d4a59937111622294447888d0cba0dd40f085cb1b223eba0e6c8ad039a138a0dec4bf09f1052625583e70841004601c8cb1136a13fc0f180a9129625dc1be88732025000e08e80030022127427c4011807200cc24e886d12a600444a792f512c21a6c25189508023127c3364003823a000c00881490bf606f44af85d1036906f608e80d7000600440a48cd7037a382c36889b5120622dc0a7947b123506f608e8003002205242fd81570ba606d605f862a82af01340364149823a4f0c4e640118006013c026805100a605249b881490022047415b815701ae00cc01d845b1152041c0ec888e82af04742fd88090ce225542e18659293a116c8e79431121623c449088c704660dba0a4c01108b200440018961059e047406b803919620b2c7fd40d7806600ec01c80371df20e7c780401180060474027804d007200cc028805300222584436810926e1004608e805100a6335c05f8e96800704749e18002801b04749e1400384f20474019803b056e00dc01a805100a60a2c831887310e221bc40c880d00060ecc0068011134e035c1cf8e711e02096c48d850f0b0611344da40d7807200dc01a87a50fae246c28789b48023197438f880f0be61ac408e803300760adc01c8037006a014402981490022151c2c18e350a1e17e47358157073e0d546c98ef90f4a05cc489887f0b86035a0abc039006e00d47b28e711e02105c64c40118e3e17cc3588033007600e401b8035060654240de899d09fa44542e1801101ae3d947388f010746096c7d5891503ba23f4a1782d50a85035e019803b007200dc014803501160e7c1cd8e691df21e947d580d703ba055a0a4c65510321ac408e8033007600e401b8029006a014402985250aa2458c2c18d5f01ae1134442841908a23d94045839b0e521d940da81491c4d06d608e8039006e3be43168017036204d492a87c0829300e401b801700a230b40a480fb28a206d43e04451873e149c78044198832496a226c54b0fae10661cf8f84801b047413c800307660adc8318873101e01344e289a3083226c400685d30baa01b220cc285007200dca8485f90a8a151c324905487670adc831886f0e3e21c44068873101e17cc019803b007200dc15a83b3138a268c88a8419136254242fc854728620b94a1588e1036e041a20cc05100a614942c19262876719741d98655089a37321d9c039006e269c6e5916f0a8e54244da4003856e418c439881904f20474019803b007200dc2e78003138a0ecc15a907b05ca463c481810704de399c6b543b3856e047497b89b50aa2173c1429163111600e408e8033007600a401a907b120601c48c78781210d000e08e92f704f2000c4d888ad01e20b2c05680131229000e2e782b720c621cc40c8279023a00cc01d80390006003415a907b120222c417282cb0c5a485c48c400d84f20474006907b1201003615b906310e620648b182851112199401c811d006600ec014803500e2463c3c0908708320c945dc4003856e418c4398819023a19542a8800d08a20ecc08e8033007601c48b182b7007200d400185470a2a496c84b839f1ce202f48c74003823a00cc01d8071050a17cc15b8039006e00a401a8d5f01ae463c843811310f221ec001895701e21b6c1c5890688a317cc019803b0072373415a844d8a8e498a1d9c2b70b9e17cc08e907b117a1b6c476838181e2223a006c2b720c621c4406811d001a151c99742b59e5e0e7c795400d823a19543328033007600dc01a868f24b60a141cf822700190a2e36b803300760adc4ae895f249221cc438880f1032203415a895525ee173c4ac828b0c6e0e044638e0b11e207641138106870317b415b86db124241ec16088f1212e242a145d2f712b2151c2d58039006e151c6ae895f0516086c49c903b07650ad632e8039006e0ad42a3854b2a12256215ac6550d1e1d84a154279856e047401c8037006632c415a886d1ee23c1c7c1827912b2149c439886f1aba203c38f856f12aa4f0c4af91bf0cb2170c288844d0702078c49c444d8dae254c6ca869b12a10ad608e874b05690ef601c91bf1eda25a4861899c856b1b5c145c1090a0909e6849906312b108f611e9118823f0cac33585ef06ea00a4248884922d2334c3f887f308a211343e7881910ce0e9c42c91bf07760ef40ba88870ac5047613c811d023e0a2c00482b489c7224c14c810e875f03c444e428b823e0a2c08e87010e22271c155895d075e1a6c4c243afa1c641342e58947066f01ac47042b580ee22bc37e94c909dd047e14586bf023a09e40148015002e006434383af0e2e047c26284c7001226444438be913060ad44b7411f809e013402880530d0e1afc38b811f19ae00e401b8015002e006419b84e3001226b45f48945076212547be8f610a4e3bea19bc33709c700244c8433789c6) (ReplayFast.packedGroup 6 0x20fc05d40d999ae035c4c78003075a0134029896507c2254c06c844b117e1f3408940d98072035c4b28cd7131e254c19580351cd20134001805307b619ac1d68f69082a3dc406c854713be0dd4089c97b098a02ea06cccd7131e06f466b91531d6e19c435240d799ae000c1d6804d007200dc01a805301ae1c1433d94c907de0f841ed935d22f620fc24e844b01b23c147b684e71006200440690470e3e46fc08981a112b2257429485271c69068620986350c7622b445885270d19044e027804d00a2014c4c0898512fa14a432a87f881b31afca6b40d781ae335c001804f00a625b4089847b023a253c06c84912582258a06cc37f006600ec01c8037005200d40288f051cee3db410f8f8906520c9419f94c501b2041c7ae808902e2419a08ecb950005044e001804d00a60f6c001804d00a60f8406b8003022612444b180f31145044e87889690b86335c4b6894f0bde13fc3578033007600e401b8f051eda087c08983a3067e2194416819703ba178447940d78006035c01a8e7700723db420e83ad082e139c400871f081a013c05e914519ae01340298eb907b6044e87883bc81af1034001804f009a014c06b914507c24444454843081af124466b80d72582043e4c0832b12a1035e01c80351ed2138488b40bd807200d46fb400d933200344c48015139a000c1d680d7021e25e41f7811320d202f2089c4a112c102f64bc94c9138e195424880bd0a8e00e42a084e7129a200c400831d101a411c3db868d0c76104a087c00d131200544e689990922103424f84c91f1d035e4cc849100723db401a8e77075a26a48df88670e42035ca648979093e393a06bc999009e014c4e380d712f211ec56440d780a2014c05e85870b06185473540bd807200dc9f7821f137101962b2950880c73ae400140158006013402986ce801b013c026805100a6182a001c00d000601944e18015002e00644578be90be6018a05bc201120501960d0811d006600ec01c85e901ae09e403180650516097c4498293021d01960278051009a014c00685e900c64dc408e827901ae08f424e80330076000c01c82b720c621cc4128065056a096c3608893020e14e4164822f00d6226a032c04f00a20134029800d0bd2018c9b8811d047a127415b906310e6209443c827901ae00cc01d803900520b948c7810704de03540b881d91086421c2e083b911920c0a031c11d04f2035c006823d093a00cc01d803901e2463c03280d502261d4c399874705060a2c16582cf016e096c15a82e5020e0764039890511da018c42540b781aa044c3a98747017a02dc48e890711d6199c0518e088507097c7cd936483430474006823d093a00cc01d803512c222742f380f112420a0c0d091a11215068615d884b1cc23acc0d080d51bcd0a0e078892105960b3c485828d11e108f601c803310da258444e80f1124250dc16582cf29d50036001800d0ced08064da814f1235003608e8003001a335c01c80330076035c14582d105a60b343c241bd807200dc01a8f731f1a105c6af411f801225ba045c039006a12ec3d7400d801a022c07888ae8117022c15b800d19ae00dc019805100a6047c2c280f1115a0e6c458411f856e19c411e80f119ae22b444e8893029e035a045c2b7001a0e0410087071e99003666b803900660144029800d01161a1c2c2811f11fe23f42a6803b1ee63e141cf88f0823f014466b805301161a1c2c28033023e0ebc01d81e101ad047e15b89310572245c1418f168117003466b803500a2022c03b893111fe0ae413f89168117022c00682b7037a223c480867111e2484c24e8cd711fa3f2437d93a911e623dc08f88f4837b022c1d982b7057206f427188b0837b003404583b3033a0ae42f585bd056e335c7e4837d1362257448c8975037a03cc42382ab130a127408f437d856e3f2466b803500a219c437d93a9078e113422884ff083209fc1be445199ae00d4028827f1229113666b803500a209fc48744198d5e335c01a80511c56124413f8910878f335c01a805104fe24321d9c2b719ae02b44999213093a248444c84bf098a3f244948925023e248a045c08b2906257a1d7ccd7075e15344ac43af856e00dc01993ac873715349d6408b99ae0144029839b126a24c4056808b1fa224ca1cdc00d19ae00d4028839b2906240c4e282b904fe246a1cdc39b075e3ed44e043af99ae0ebc028805301171a1c2c2808a875f3ed44da439b80a20034026822f04e9022e01c80330a9a1e8401d400d856e335c01c805100a61c1c097867b0ce216143be800d138226d44af897707362712006c05119ae014c15b812f0ce2161410086030d721c1c2db81a30cf600e4019803703ee080c006808b126202b449989230737153489f408b856e00cc01b81f70402180c35c87070b6e068c8ac849d025e19c433d820305ba335c04589b112ea22c407981bd130a047c155408b87360ebc2f7808a875f0acc00488de8737245406b825f04f1022e2b3891711be08cc4578469087d00364ad895912ba248446385e50566159a001c11d00060034045836f21fe19f41d7845b06fb242c47882b912410dbe4b082d50afa23c216ac2bd113a03c4490408b800604747128003023a3d4c01c8f4b069200cc01d808b006a398416a800d0c0a4e9c3a087d507920f1c24a8f5485ab003408e93c312bd))) (q (q (ReplayFast.packedGroup 6 0x4b3c73c8f711356035429e87588053022c01f84d3007200a401a911702264c341918e28822703540718e7481af00cc01d808b009e00fc0018039006e00d469081d91e0e3be427684171e0502f6001800d0b7a179c1d6804f0116199c83e8873104a184c05e8205007e1c4c19b800d0b7a179c00183ad009e022c333907d10e6209430785470aaa01ac72c40bd807e1c4c001800d0b7a179c1d6804f0116199c83e8873104a183c2a389010aaa454c47c408b802a022c45140b780d60f72045c015011623cc167857d023d022e00a80f11246003401f808b000613c4027828d23422432045c01501e2248c027800d286e0b2c167890d051a23ca027c015001a127402784ad114603c4a1b892305960b3c4868f7511e5013e24e800d009e2294078943705960b3c364404f802a087a01fc015001a044c05b81bd009e3f4406b80bd007e022c45b40bd822600244c1800d0226013c00181a1002a1b5c01c87110992043c7b8408b801a035c05b8113009e3f4400181a1002a1b5c01f89b50992257ca1b82b70bad00fe06b80b70922000c1d6800d07ce199c01f844b009e068405e8711100a022a06bc0b70226013c7e8800303420054006896d12ee258c8498491100902de05b892901e202ea05bc0b7122200544b2800d022625ec15d8233029902de027829915c60b2c05d408b894e1b5c4138fda809f005400686d7016e003400a804f12ea197404589770caa25944b184a300c712448ff404f801a018c089897b095a1b5c00a804f000645141d6804d00a60f844a984c906ea08f49748157131d018e08980630116271400684a70cce005402781dd130a4c7c32c89a3001201dc9658065128e26cc06b4113802a003436b80b680c7003400a86d7016e113c00684a70cce000c1d6806309ce080440087ff0b2617d42f390471f4620ec36e88f513060adc2be406380c6113c00684a7002a013c0019145009a014c1f08015001a1b5c001803909923e2c7b38157021d018e227800d094e00540278003228a1b5c1d68491091e044c031895f09921f347c581571369044e7d88478807f30c42734015a992044c01f808b007200d400a800d0c8a4d72089c03f007200d400a800d00661ebcaa388b701e2392c137403f802a14cc00a8113007200d400a8441001a00cc08e80bb01e2392ca1b803f12220b3c7ba88f6823b00540068033023a03c47259437056e0b3c36484a30922289a08ec003009a014c1f0800d023a058440087ff208e3e8c849825f0bf239aa12fc98112b2124442841618006003408e86bf007200d400a844108960eb4a6b84e6823b128c452408b80060134029825e802b000c02680532a620f84a988015023a127400686d702c20ad499484cd04fe0dbc078895312a2248413c849101150ad624e800d01f203cc44c82830f2e01ac4464283801a0adc15e857d111d09fe00685f32a62047400a8161093a1b5c99484cd0afa03c413f869d06ea0a0c15d82bd11d623dc5718299092225fc4804283806e00fc476865b057e111c483427f801a418c43790471f8609e44948c5b124909e62be800d006e1e5c13f8231046609e4223891084ff408403588bc84f300dc118863d088e47c43644161893a003445b899712be03cc08480f1130e15f449a8375120602a43cf8160823b54c408e426f923624d400989c4802b1c2c00a425f8da23ec41f1423d807200d47c58a931ee1087e00680f324d5080669786d8837b129c25189628343013401c8053034105460d182150bfa44d2089c003009a014c94e83da8117427c43b81510f390036006808b022606f4001400d8006013402983dd001a1c54089c00d02261c4403141a199620f82089c08b001a000c0268053022626e41f08157807200dc30e95088227022c4e38999001a000c026805302261c2c4e683db0006003430e808b22a626a40ab844b089e477c4bc41578a96170c32f8fc11c6a124442789890e3e03e488a8937056601ac474411381160034001804d00a60f8c7d8871681170034045870100c5022e381800d801a044c0ab8fe1006a335c028827f011653cc01c8037113a22b4449888f1146053c885415799ae013c026805100a606842fd8fa702ae089c98494030b064b4c640860682af068400183cf02ad068666b8003075a0134028805307ba068405f8d4500d608bc63d915b093a12dc44e88ad114a22c44578ed1114506860298003009a0f740d0929d009a0144907804f00a60bcc1698606834312dc25f81a083bb26141f389748343013c026805100a60bcc163860680cb00e401b80648227068400684d30006013c0268039006600d402880530076044c0ee84ed1f1239d47b48ecd01aa021c08a93710eaa12e425e87ad12c226244bc849306460c9c4a6830d07263d6a0eec00d0226000c027804d00a2014ca9284f712f211bc9b889c701e619544c483e7090a25340dec3cf0d31068600680030d320f3c4a681130896013c026805100a613dc0d08979017a124c30641a1809e0134028805307d5044e8a089cc816f000c02680531bc20f6a006c0b70019036605f93d081af26044a189b512da453c4d840b781ae000c026805307c203644af88b719ae26d401c8037006a51ec41f891b12ee0cac77c8e69016e097c1708f4a81b3000c026805307da0f6a06bc003009a014c06b80d907c2) (ReplayFast.packedGroup 6 0x1c54917954716820ca459983270b3e168c2d385d505024f7c27c849d0212453c17184b716690cfe25b92c108da072a194c33f16860ca4a418b40867f0ca45a086d116622cf4193833f166e4bfc439882509022ce419493bd16810cfe194954716810ca619f8b3706522cf42de83270caa0dbc59a84910d8a219442e88251f464c1c5a18b31092219547438e7f1ce6230a1b7c3ef067e2cdc1938329167a19541b78b2f253a528c24e8b4316621974a5e887310e2209440684810ff22ce21b7c33f166e0c9c1948b3d23d212541df885d0da63e8c0568b3125fe2d0c3d189ec867f27b419f80f316690cfe19f836f165e4134598436f88ba0cfc19489ed097a13d41d683270cba2cf42de906d16722cc42aa939b186d0cfe5a180dd88ba1c0c06e432986522cdc2c78b430e2a0cfc59a8b31209a11745708b2e86af1c54a92433f86522cdc38a84b52a490ca61948b3509220cfc6ca885d20ca2cc41ba84a109050ca6194949516850cfe59c833f06ae2cbc1b7844b0b9221943e1849107de2cc47d08aaa86df17645984357867e218c40683270caa0fbc66880ad0cbe1fe219fc491064e19548f49211165e01ac54f4329864e195432e833f166a128c98f83e506ae2ce41948871207620343fc8b2e86af0cfc59a85c321c62cc219fc3270d760ca4437871f23d22cbc94e92c1066f00ec2144329864e4bfc5984327864e0ca43888b3e8653002459e8b3f04ff0a7c17b8f9f0c9209fa193c00916790c366f882b486074c241b5943085c31a0c7bc42c189a63114685849f19d1097e380930883c30a5c2fc81e100ae097a14bc5f907aa4f8213dc70305ee02fc17841ad8d7a48e41608cbf052e06b4767827a83770a7c0dd42d5894e40a492b909284fb19f413e4015897619ec00a41598bf215b40ac91f6858715a4339932c856b17d491a42a7862a0082151c71515c10a8611982a68533124432a8ade851f13f42e1914a8507038c923400380060d5a076c00301d909fe0018c5e84f3000c1cb41bb800606ea120c003048109de001857884e3000c5bd426f8006119212fc0031fa908f60018e38845f000c752422380063ad210fc0031d3d08660018e7a842f000c2d842058006380a0fbc0031c5d07860018b5c83bb000c2ba41cd800615c209ec0030279071600183d2837b000c10c41af8006088a0d0c00315990586001883882af000c13841518006216a09dc0032181047e00193fc823b000c3a741138006468a087c0030c5d035e001851c817b000c62840b780061c62054c00316cd028e0018ab68117000ca4b4065800650a2030c0032849014e00190d880a3000c9ec404f800609da026c0031f9d00fe001908a8077000c09d40398006085a01bc003215500d600183768067000c82d402180060082014c00300c100660018fd2802f12447424015858e20a2008c5fb0b6d00362a390cc8007003401f81c5002a005c0018019005227044c389350afa0544079828312be0b24473826f0336004200cc003002a00cc00c4029802a022c00680350afa0adc16780290b42227201ac003002e10fc45740298006005400682cf059222bc44c889302a200ea001c015001a022c333804f00060eb401b80330bce1b644378fc3006a16f4014820303ee0b3c16182c900722264449803b8c72223201cc0030c0a013402980b6806b071400b828e8053179c4654017801200540198017003303c40d788ae802f022c1f38015038a013c01f800d006e00cc00b82cf0afa07dc4e089310426256c46f85f306ea172c159819b2762328403b82bb0542245a00bc08b07ce003433381c5007e000c45b88af11320f3c141889d1136124ca444015838a005448181c50116257c00680a9202621bc82388b7038a257c045804f01e6261c1ba9330802b00d401f800300520f3c006808b0cce013c00a88f1113a24e42fa82d509721b848bc8950802b00d401f800300520f3c006808b0cce013c00a889b11de03c425c891f127a1f741ba83e8802b00fc001803509da00a41e7808b001a00e400b8019002a404c01d850f00ca463493b8df2802b00d40148015001a1b5c02884d1050603e444c4051807e003436b80f10972413434e403b86e200342f9808b009e00fc00183ad10e621bc3e79047074e43e419582a3021d00d601f800300520f3c045804f001a0eb401c8035196200ec15b805111e223bc47e85f320260dc419592e680a300e4658803f00060f3c006808b0cce013c2fa86e110e621bc3e7904700a2028c44d894319760e2c48440a38116013c00183ad06e243e41d3832b021e03cc45640518116013c44e893901e643e44a8403b807232c4a1b808b001a073444e4035807e00a438a804f006e00cc01a82b7286e00ec78381e1111d00d601f800300520f3c38a800d0116013c01a895d128e404c437904721f222c40798984806b00340458667009e1ac401c8037006600d432a9249007608f476a8e791e0e3dc46cc8871010e26ac225841b101a1d4c34890d50e8e096c05194ca805300fc001804d00a60f74014805109e21c4c03b88af001a013401a80f1290e24c41658013122d01460298003009a0f7401488ff009a014406b810700d608ba014c00d0116199c027803f00060eb401c8033006a179c2de907d10e62094309860f02fe02f401d808901ae23c443e802909da)) (q (ReplayFast.packedGroup 6 0x4e9c6ad4001804600040818d888003000400384d31ade02c46a984dd09b6360c6c28d8d06d203a483f8f390195000600380231ade00046bf80b10a0213fc27e840d018600946c484db1b0a00f46c0834703e500960818022800f008c07f8d55000235fc0038d8506a235bc1ee83e90f5a1d54589400781d202c40128d5b0196027c0008d7f000e0f7427e80ae804b10342198d81000235fc1a384ff0d9a1ea40118d6f07ba03fc9e28d54804735bc058802326ae3612011c023016200046bf83dd06a20fa43d687e108ae103482e40238162356c0008d7f09fe008c6c2835109b60fa46c487ab0f4e1ed43a2940d013e417421c840d0d9a3602011c0b11ab600046bf83dd09fa43748f28433013e02bc6c04001816200c46ad8023004a35e40008d8301220f74891935720ba35bc6bd8d85081a13940be835501ca1f9c3f287650ffa3cb4842813707d636040178d751b1635dc091938c806300946bc80011b0602441ee803101fe04040818d6f1aaa35f46c484d903b6434c4a040318002360c0128d79016214049b580a50b2a1a5c07f8d89007a35f42068d551b02076c9c287392859001e63c8d80800335bc0008d850162354c0b580011b0a03a41b180b11aa6001c26980310196027483f4031800236142178d8909ae361a003cd5b000e36040128d79011a00046c283dd022a1d4c3da80e90162140427f9337013e032c9b580ff081a36246aa83a50669001e0008d850866516a000c0251af202c41ee8d6f011a046c0008d5b02aa039c6bd817d072600c46c082ff24f2362426d8135000e35d41ac8aa31b1500c60be808d00620d2c0249085081a1d04067809f2819012628084ff06962c52015c09b005100060008d8b06b200946bc817f021a35bc04683630216360417f92791b124e2c0608029012e35540158442800335bc0128d790162354c02480011aee01cc6c0811b021605f40bb8d7b1aea039c29a8b031eed046e0118d5a821700c404683dd210a1d646a08d5a80e70bfc2988391023500060b88000809300946bc8d6f011a02c41ee8d5300920d2c6c082ff24f214c41c88d8909b6046c6bb80730215046e9c68537025244dc2db410b8a0613fc085410d804a35e46b7808d07ba140c27f805700b605b40ba810d1b16126c6bb80010696360417f92791b12136c08d87530ece042e0a981d703b235f40858d54821b05b404683dd06b200046bb81871af60fac3dc9362800302341ee850309fe00046aa810d021636246be84db03ae054c039c76d02350006017850309fe07640a987670ed61c7439a800100e505d602d81558162426204ecf391b1900960128393004a02746c686230ee504d60bc813724ea504a072c3dd08ad009601280e5081a35bc6c18d8509ca0d540478d851ade0f7486840e5814a04d46aa802b1ab6008c6b78d83004a36142728355011e0f7c6bd83dd21be0f746a980e50e56362c0bc81731aea07246bb41358162356c6b78d83004a36141aa808f07be35ec0aa80cf026a02620aac0230162006c7df8d77005e05cc2834099a33e3602012cd6f07be35ec6c180e906ca00946c5819302a90096074808f004a35d40c58099005100960c080b1004a0cc434b41359b0a360c272808f021a0c3c6c440b184da35dc91680e7016235fc09a816d02ea05c46c58d7902ab026401f41359ab6008c0588d7f245a09b46bb802f04d2361412983dd0a0613fc0aa876f026a06341058d7907c2360c1aa8729011e35ba1f0c363013a43aa105d22d026a0634129850309fe09b46bb81550ece356c01180b11afe00bc1348d8507ba4fc46c18363013643aa09ac2530a0613fc1368d7702aa1da43af80b11afe09a46c284fd1aea04d40d8820b06aa4a2c6c1420b84a6140c27f826d1aee05543b4875f09fa35d409a922d0ee2208c3b78d5b004602c46bf80e7005e0f7439480850276362c2af820b07c104de28184fd026d09b6136922c87d713fc27e868b03020d642b043e98a0213f418843e3811e2d7a198c4331b0200c41ee8331069a4e5a134cd5307c61004134922c87c702c46bf43e19af20f7e1758d8c8163356c12983dd0a06140427f84fd245a09b46bb80b10e761d043b387b102aa012418843318a0213fc20684331b020d3419843dd9ade036c6ad43d3858e07da0d6d1ed03590f1e388856918810efe33987110ad21a9a15ac2b50f3e0f7a100c4a9092a08043189198877b219453d43b9811e0e7400243b58baa11c423684f3035e18a20f1c3cf03c63a5458c43b3879e47021d7cb4523ca4a6a1d1c4a301750e6e2b78ec6872f0fdc00143278caa113c19343818caa24ea1bec48f1dc50dbe40b857e864f12948cc4281864e0ca45998281166e113c1b7837d168219541c08b2f23322cc21c0c37700122cf438085fb064e0df45a0865505022cdc1948b3300d62a7c2e5812d166a4c74598412d87e23d0465180a302590df6a41837796860c9c1948b330cc20dbc8418009167a0c9c3688b410caa0a0459b83291666113c330887110de203438f869123d20a1408f8b2e86df0a0459b832916661294598428180122cf438a828100d200ec08f8ae108760a7423680288503002459e871509a60ca45998b2f05020dbc2fc85fb166250240568e471686215c19583b51c621e44760436f8e2a02f4a1d8dbb0c550a065978009167a) (q (ReplayFast.packedGroup 6 0xa0a090c3ef1ed5046e348926923d5043643188712359042e38780190d59040ea9e81e28203203c8c140ff8e2613da07ec17d02e63b92073c5d306ca0db470940e59fbe3dec7e68c9680231ae400840df817e2bd206dc0db194e127c64e40db894a128466640d381a611bc00cc70f09f60f5c1ea801881a711bc387929b172103461458dc2819f454c10d836b2541032e79d81ad0d09030e2a488d48183171c6d540b98caa0a6498e854722a630b2058c2bb046619a415640af8cce0f9c8d5885d0d9616242c6918681570cac91893aa814f0de40ee847522c1029637f8b1881434294a27409f8a8a4e2429f409d965a35ca04cc6b51c1d024635d8396811f17fc09540878cae347a042c71503c101e6231950280eb17ec12f4073859a09f2032c39b1d5d01362558cc480931acc71540478e2209fa022c5d30731010e5c682b3156900f650b83c3140500c618d81cd295500be1668f94804f124473f400f98861c5a005c45f0809001e230920a800b001472f8e1f0142034c756800726f9001609e8ead000e024402681151c3e1d4c3998091000a010c7569337001601d49ba8dc0800b003c205803d1e8e3ab40078f4309b61034021800506fe009c1c98f3c804f038c04783c4800b3ab40078f4301c600f47a384db081a001479e835508ae1f8c3ab8ead01c600f41f18f46800b001479a8ead001e3d0c071803d1e8e136c042896b1b82009c3a98b12804f00f40428f471d5a003c7a184db017603146e08087000a3cd421e840d00861ccc3fd80790966074436b8101042e185a002cead001e3d0c071803d1e8e136c042840d00860c841a584570fbe1ed49008f33004e3cf41c9800521de0aaa002c0271e7a10340078f430696010c75680e3007a3d1c26d84570fbe1ed419682f924023ccc19987e5005e001404680871e1e00c46e0402f82da154c01783e11e92041c9b481771db9009e2068043001e3d0c1a58ead01c600f47a384db08ae1f7c3da83330a4a480479987e50faa0c848028d8f011e0ee41e4816d0a9e18147a486751f71003e75680491d5a00f47a380271e7a1374047804508663cd4042840d001e03fc05d400f80863ab46e0800f0eb22c4a013cead009a009c023404d80923ab2023cead007a3d1c03984331e6a021420680bb01d20132022c4331e6a10d4074840d1d5a00f47a38d8f008a011c1a483471e7a3ccc77b8f45014e135c02690dd048a08fc03280aa810b00f4a92404d80863ab408a87530eb21ccc08080ff1e6237040078079069a076c7a4804d1e1d010e01e8f47013a010c21980991e6a0e940424043808600f427b409981320276021803d09ee4d7c02184d31d5a387c06d803d1e8e040407f8f311b82021c1d083a51e7a3cd41ae834116261d4c39984f70d2e4cdc005936501363bb40ad8ffc8087010c04e803d1e8e040405280ff01e6370470283a105be418479e805501950276756803d1e8e01cc05d40439d5a00f47a38043013a3d0c26d80ba813b010c04cc03d1e8e10cc79a839d074a3cf489c8dc08087010c048cead007a3d1c039c4d71e89010e060840d1d5a010c7a1809100e63cf2048cead004e2c3c1ac8f49009a0d82021c0c50086021607f8dc0804f363c04680871e1e37040139409071a0e540f44073811e038c1aa90d0808700f47a383a518f23cd201ecead007a4dac0218f428093036c70f403d9d5a00f40248e1e805f3c940bc802e80931e44756402f805e3b72021c4e11e8900f604393991b81009e0498081007a4a042ea90071e6a00c40838ff51dba05dc049877306b60f640138f32807b4a040d181d10062041c0498d8f039e00f479980431e9204e40bf900706b60f6479a80279e86134c756808d01c6009a021c031020e4a040d8809306d6063ca67819f09a63ab4068808d1d7e0454792875501ce1cf470f82db1cbd00f61b1877302723cfc28d8cf080634a040d88093208a3b74a0481ef03a208540f68f490ee6401c7768f331e6a04849f5875d0a31001e04680871e1e370487280871b820234787808f1e7a02146c7838d072a001a017cf251b1e05cc0be81811dda3c3c7a48577039100b614d8aeb04910096075801908f5008e00f80de800f07a404040018002358c6ad80a1000e361401880b90e9200046b1835f1ab5001e0038d7f00462c4401280071afe008c04d83930002358c2768d89083a49fc6c04025807a356a011c11b1b0635bc0038d7f004a361c6ad80011ac602841ee892b0ea61d1c9a18023269900966ad8d870002358c0508d6f1aaa360c0038d7f07ba24ac3a987b50e8e4d0c206809906920092011c40d0132360c6b783dd04a6023c0038d7f005e36141b280011ac600b407e816d0046067c6bc940901d607c40f68520807b00049278d62805f360c6ad80071afe00046b1802f0002358c1aa88450ea21fa407284df1b0d00c60038d7f0002358c017c40d082e0262003c02f1b0a13f42808007136d00be6b780011ac6356c05080070a0213f401784d3266e0114188402f9ab600bc6c183690002358c0188d7b01d642543508d8c8063356c00380011ac6140427e831129764d2c92783531b02094c12d840d1b1640046bb402f800e140427e8042804b140427f839f065d008e6a9817d02e205fc0bb8d7b1aee362c6ba81230a6a091c0198652800f1e9c3a280011ac6) (ReplayFast.packedGroup 6 0x33ba197c04118990cb60208d4886230104673430f80822faa183c04119810bfe0208b8285f7010466442f98082325a16fc0411a9d0b6e0208b20858b010462342b5808232aa158c0411a210ab60208d08852b01046a1428d8082323a141c041148109fe0208c7084fb0104602426d8082279a135c041150d09a635d8f7f1e7e01b212fc30707fe008212dc227017a17f490c42498cfa34ea122cc8105f5045e1f385f7095601243198641022d090616382f2846b01047544151808250fa05cd14909f5021605c8ab5010a1c5411a4085810a0544560423f95c209e458c4085810a090455940a7a582112c13c883c810b01040048abb04122ac405380b9156a2afc2498aad15c2174c557844b08e217cc3ca808506562ae2104c0b92a622ad2053c041157e05445608209157616f405c8ab5014e2ac40e08ab320962aba053c041157e05445608209157602e455a8aaf1a5240fc559887310de1f0c38f94e7237e195407d8abd014e11bc1f88aad1c46100a104caaf01722ad41208ab30e2a08240208151158202e455a8abf0de641345588aad08ba2b820a8c0b9156a002455d85fb1f4e274205cc235047e02e40a889d0847f274411f80f3156508fe0208ac109462afc248823f15620fbc1228abd0caa1974086880d155e438c8268c2d0ff22ab2122c24515762b045578041157e438c8268c2d21e22ab2122c04115822afc2488d29155d08fe0208ac1157e08fc120c0f313a108fe5598daf155d02e605c823580122aea05cc0b9156608d410440b980822ac455f849f047e2ab455780b9041108fe0208abf229e453455e865901ae03ea11ac04115622afc11a8aad064e2aba11acaaf046a0fc401d8fe8846b01045588abf04120c9c556844f157245fc8ce80fa845f00cc20442178e0613ea088c041153903a60748110842b13f4729420f81d23dda0b5caa501e6083c10b816b042908061d885f30401085e3c191de842b2a940798091153505ae52883b10be605aa107c0f3154a3a2c107831d147d02462608090841f03cc35d8aa507de3a2c65192d503964ed424e820f01f208547af800900762e9c761807718060a343cb8d371e7e2d3a10ac03b1929083e21492c0841717ec1818f9300ce056a0b2c165282108260238abc8187199406141fd8576501c7e2882a83e70f9c33084ff10625242020d5470081042e2b7846f021507c6699807516fa0904670415daa1e53bc0ae943883df4a7c1a083d50c5907b63358ae483d3065476c8d68819f0de48d480ce83c728fc8268a5082ef05dc54c41e1906642c499841dd82b606820edc293046a1a04164944a838f071c1e540a9806602a20ebd2af1a9d070625a80f303ae06b438a81c083af12d4a9441c1896a4c049ab8609213106b69ab84f68113022410740918cf60ff4048419393c602dc541409381260a4c7f340938ad6056a02bc0eb0d460822020d22f070e1b440c986d702ee1adc7da8fb103261b440bb81ad0382004c0048a1322821b549de943b01e601b45e380570126128c247872d056a0b9c0208b28838300240e086d1170107060d68fb51f62064c36886d702ee19740048acb187e1734251837322821b549de81c10b3e169c61c82e705d613f40368e5b012607f41bb41ad9f621b440d681c9801230020d6cfb103261b440bb801300122e920c9c19306fe3ed49de81c100121b44a418177070e064c9de8d39245e2fb436a85a70b3e450432b8fb518920dfc0d6806d089601646ff41c18e5a015c03641ad8cc60a1417382eb0d22213c9408fc303fa25220c9cfb1290600243688c908303129c5304179a2be127c3f541779fa228ca0b9c173161505d668d8c6e82e70aac55a8013158905b62d485b282270a045df8b7880eb01d40b68bde80eb01d45de800917b6283c0b98be102262f3c25e835682e7283c03a8bbd00122f6c0a8c4c7081d01d60b68bdf02a201d40898be080eb05b45ef815100122f6c0238bdd0cc2113c0b980750a8e38d4427871f23d201ac5d0417380122f6c380816d17be05cc5c780fb056600120b9c00917b605c6380802282db00243688bda82a300245ed8bcf0e122f3c507816d09722f141f384bf17c2199c0048bdb176212745ef871502e22e8424991c329122f7415b81510e9505c65e7800917b61c54507816d097e2f845d885f309722f141e785d315c2039c2258795065609e45ec901903c505b6507816d01e62f120b6cbcf00122f6c38a84f702da11bc5ee416d979e283c0048bdb081e2f84256871502da2f7c8a794fd174105b6004870917b5051613d827109f103fe23380fe822705145d0849502262ec482485f307622f140b5c9bf040105165d88a0f01e62f14248904b00d630b2089c2ef1761032e0a280310051008e09e816b1a2e011c11b81531d22403431686bd0496093c5c980eb04d600a401181ff08520a549ae9327271e4b0a011c15302d63a4480682c50562117411b862d049603ac02384f900460fc42684023846e2e4c12780cb081202140898023250505ae11b824b049e3e1c14e822f038105560aa802082b70a7414d802882a7054c09e415580464fb20a9c369046e092c075824f031a00aa09bc4d509f202ea09ac31d23363bac019412ba58a460a00cc0190d5104a62de83750bd2128446183bb084645a41d483a709ce13ac0bf8089069a))))) (q (q (q (ReplayFast.packedGroup 6 0x409419a8a4f145229b454589e300ff08cc159846880bf1c0c0268c7b2272085a02cc703009a31ec02c805f00fe1572046c04d0c06508438190af0c563a5c316818903f101363818d45009a12fc61084f709f24f740748b70809b01349dc80210e06418425b85fb28fa42bc6a284d30d7207b41d78e4701723d2c7aa8eb31cc203540468fdd1fc63bd40a8819109260f3c7a980d10eb5023638180b91d6601349dc86b920c235142fd947d075e398406a8f55215e391c7a584b7004207b42698107014a023408a875903223bd447d94c31dbe05ec7ac419182a2124c50289ef029e28ea05cc04d27721c0c6a290af1c8e1ae42fd947d075e444412f810705ea478c05c8bf103223b047348dd71df1097e13c929a83db288452b8a6b13ea291c5058e4706560ae47a5404d801201340f68a6c809b00540048703215e351435c833513f62a2c5278a5f145217dc27f837509560cac0ce825f0f9620541d583a7009a4eac1d6828b14263fe433e8f7884bf0dd42fb86b3191a3eac120c5c3032507a65368493147902e638180b9229207a431641ed8e0612dc37686ef0c8e2d2a0c8c9f313f20cac4f8401583763154004801504be06ec381905101e203e452f89fb151629b452781ed089609f41638241042e0bc430d819084fb06ec38180f1149e03e4536801514be12ac82889fb04be01ac51e82d721f2190c50941ed86ea0cac33584ff07ce12ac0f6842109261f6c51e8c4f0309097e078820380120cd20ddc2c70043192416c86490376008438182f105e605c442f41c9892a12445ce4021a3b6192416386470cf619c40dd82431f7616d407a80210392101c18a926c839307fc8738024838317341db41bb858e47220d0c36f0bb9042e1ba837104fe0be45a882828187030c9178b8a8187103c6038bf502162fec254825f015a09f48498871101a030c5fe8669001202dc6008ac30b96438c5fc8ac70342300ca198141009d0686960844b0caa1a4414281a0821706ec0858c0301862ff41298bf50382097c056840f180e424c43988192a3e0e2c28a8c0106ee151c2e7871521e9042e0618bfd021607220e0c40f180e12bc25881c117f1030e13e85c30a1a097c0568bf5081e301c182840f180e2fd4161825f015a030c601854b0a2a06eea988476818709f42e1840f180e06ec3898d35037e300415b820301850b0e13e85c30a1a097c0568bf5081e301c161830597f612a4871909317f221c440692c107e2328c0e5844b010e05ac41b42c3881e301c5fa825f015a0024600827d2a6211dc81f838b0a2a21cc1bb854b101e50bc3878c028383070423b425f8586103c6038669001230042078c0717ea17cc13e821d04be0c142e78bfd0cb2108c5fd81bb0e2a300c214c2f705e60a1413882b709f6112c72e442384fa0c142d28bf504be2b0c2e5840f180e17cc26984a921c61b645fc8871101a4b04853844b01e6133c07b842302b90c1613e8bf504be2b0c2e5821d0c02103c6038305180610a45fd92ff21c621c45fc880d2582112c6a38423202218a2214c21d0e2a38dc134c27105ed097e10e86010baa53648dc8cf7060a2ff40988c0304be02f45fd425f881e301c13e85c30cb2019c0d192ff21c621cc5fc880f04d2145c12f841f86161022182c71122090b0e0e4840f180e0a0415f866917ea17cc13e82c317f640dc437871f10e22034129841f0896108c2098bfd0cb236545fc83f1060a300c3488285049610243248267275d0c16658846108e60c12211c27d0a8e15a471a8c02883f103c6038281057e19a45fa85f304fa0b0c5fd903710de1c7c2118565083d108e2078c0705020afc3348bf50be609f41618bfb206e21bc38f82530826107e5fe8d9525822fe2209c5f90b9e52ac28f92b721f6541a161c4130586300a209c715081e301c14082bf17ea094c5b088730826107c5fc81c108ee12c47ab84b91435107e38a840f180e0afc6c88bf504fa38f462794b31585104e2078c070e2a0a0415f866904a60b8c2098cff08ed104e20980f317f1104e5fa840f180e12c41f38da8881f286c2098bf9098a103a209c27d083e11dc1f38bf5081e12fc5fd849108261fcc43384231806002460080d7237e2ff2211c49107ce104c3f787d90532499ca488e72883f131c207c40f03910daea7e908d15c1036e06d8cf31c0e3352015d3e7236e165ca5c836b0055107638a84fa86730ce47cc41b58bf606d2075c36d01d600a220dc2c504660c3a20cd1bf29ce33720ebc361055a0a341888307228e0a5200dc01b1c31010602081d6882f0104899400f8082003a01ec04100790f0602083c0882b01042d7440380823052200c041255d0ffe0208ba887db010468c415f8082057a1f5c041083d0276020809c87d3010436143e38082366a1f0c0410e35039602080e4869f01041a740cd808203321efc04118190f76020935887b3010491e43c980824fda1e2c041225d0f0e02088b48773010445943a580821c5a1d0c04113950e760208d3e873701044e4439980822f2a1cbc04114c50e560208a52872701044ff43918082285a1c6c04119250e1e0208cea86c30104692435f808234321adc04114e10d660208c2686af01045ea4355808234b21a9c04117e50d460208a2c86970104547434980822fba1a3c0411aa10cd60208a94866701045c443318082) (ReplayFast.packedGroup 6 0xe4411982d1011a0e4c0ce80ab0bee164413584fd0b8a195c97940ab8b1e0e5c05a835b00e612ac1b986b30e060d2c27f85ef065604747b693ab015620541c18faa823b1c0c2c7808d03dd02d62c783970e06134c23e82491a7612dc1fe83910cf206b41a1834b00e613e419591391cd237247b680b509321fdc3aa8b131d81043e01087030ba60f3c0da41018bf651fc960833f04b9035e96b8a6880e7002408780d7149e01cc0808cbf02e20f1c38883fb01f2133206bc395020202ec08e8a470922294452780d700e605c452a852b0cba47fa08ec0f900e5043e5278a4501ae01cc08080bb072a05c452a9023021d035e03986bd072a196432a8a4b14a208dc33a8a450012293c06b90f10ade52ac52a8a31233e32c452685ed261e043e07c8a4680e748bc039817314a901ce0bd89f1140e0e54039810f0cb219545258a5101ae09ca087ca1d0466040405d8395071e0ae42488495024a291c51885c307e2466c5254073943a0e5415989d70012293c380820a805f0b3435c829300e610dc017410184e60404518818908ba2914238871504f2060408784ed07ae429ca88811d05ed043e0c4845d148a04045188715030209e40698a510cc211b4238844b072a043c6ce8547214e38d424e84b7109a29547d182750db904060698a5103121174522866108da11c42258395079e1c5413c810f163236742a3943d043638d41858a4b10aa170c0804189831228c41e785d303221c0c0edc1b5004106460b38a55031228c41ca8a1d032227c45ba806b13ad06460c48b57146106260c495311489062638a92c1030310341ca80d314a21954523914d093a15ec83c90610bf619f46358a45056e281c1ca86af02f602fc163804713e2029450e8a51146208cc0ce86550b9206048da8a4d0be2062452390a7001a54420c4c3e706e61cba0c0c395008e294432a84b7148e124c6f280bd13ad05ee1688603004d05ce0048a4f0dae05cc15280471d4d05ce0048a4f140e0e5450e9241008e4164528886f0caa1c7c0b980f9148e12440b380ba82e70e5490891bf13ae237452540f5846e46f4121822f01ea0a9c93641678e2a008a0b2c31d03ea01a410c401988de00620a3c47102521012076c5d5016e06bc8dc806b0252087c033831901da050ca29412f8e3e3652094c3f307ea386401940d98996036426641138556044c1f48173171a2dd45eb40e985923eca068c31502c1033e32b854b05a901be88a9171010d017e06286831c9601bc22440598c7e18ec7d6402f82ca00ba015c387019e307405c8ced00562dd45b2805f00ee179c65b8bc101a221940ed805881a3017c03b80e901a20e1a02ccce309fe033c60e802b017233b402f80770bce29848e58c9f06ea016202fc387005602e467680cf183a2dd45b285cb01d204a402f8cdf0cb244c45e087150556076c671866525de327a02fc129005602e467680e9019e307438a82ab025e2f040fe8ccb0302217402f412f82521c541558387005602e467680cf183a2dd45b280e928da338c2f6866510c20164530412981d2001208ac5d5044e068c2fe8139282e33dc0f58093293503a60678c1d070e0acc01540d585a20082068c381290102e605c8ccf01a20354380807700560e1c24880cf183a25cc4b882b324a6219442e88670f9e209483287210252327a06ac387199e12440678c1d14c20b4c64f90af06ea338c01585cb05663a0442e925281a30aac01082d314c1033e0788a60802b05c400a408d817e0082015c93b15e6089c068808d005609a4155402b81a22bcc9178bc1019e02340358477070e00ac66f865922ae2194407942f16ca234c1058cec811b0e1c57980d10056337c32c87150e020aac06791bf011a0352068caf3070e034438a82ab016e337c32c806b01ab11dc1778c9e81a32bcc11385d5236e18ac3168143028e17e46b2938f081500ae11391fd028e18746f1829d0055033e1c3849500d611da046c08d017303cc530408d870e023466f85c319da333c8718c9e811b21747d1906519da0e1c8ce8ccf0922214464f405f870e017c66f80b715e60acc929849100b1017e1c38d9500b303cc667404d892227d201cc5650825009e01c87012632009c3c3849d0cf224ec01080bb0d72002419a8a4f0caa013498983f11d46466451e803b0ca5013649d8335149e1e1c01080bb099629b4248804d147a47a42e482e8809b0fbc8cd83ef0cf201ac81a840504a24a342ad4027804e19ec98981f70cf624ec01080bb0d7200247938a13066a293c5368a8b145208c411c86550922013415989e3032612344608167213a27ea026ca8b066a284c1c7846913f6278c24681672139009e01080bb004e06ec37880f90995009e49d80590caa1abc37b804d004e284c5278a6d1516297c514823303e5009e02f8a5d14ae009c522405f80be281c5268a470922095202fc44f0b7a195498e918114d5016649d833507c20e5c1a583950776259c37a844f04d60a0c3e6919d06b50136026800914bd0136139844f0caa0c9c0268a8b147626940678a80809b46048bf8a3d019e2a0a01cc6eb0c8e19ec3388039004207fc1788ca3004900e694d86ea80430084381804d18f60b74857821d00b23ac489c808c80431c0c026802108da11c401c82f28043017c381804d05ba31ec0048a13025e00848ac84b7215e)) (q (ReplayFast.packedGroup 6 0x32619a807d01921bf40798311082a0a541838361094a0362064c295066a0c1c188807d06c2129416982c5000e105406482ff2532131406cc2ad03ae0f9c1f58eba819317bc33793ab029e2074391878f04c101468f692c108de3e7c02884cf0d3d00de33d86f10b5a167c3c38e83006e118c22f82ed039e06340338028806f118c22f8036811f023c0bb40c78e024f4205fc227045602fc17586190c3e15dc1258251024e055205fc22d01520bc40ad80bf047a0d8c20540bf845a02a4178815b044e02fc07393de817f02a4113822d05e2056c49793de817b48b48ed82e2817327a46f5806481534f34172811f2089015e0c581c6800f001c01092050152015c17840a98ce2431a053c2ab014b125c1af848f071902267858e111caa3b9407e8d4c80fb0b4c010406580ca044200cc02100e600642dc81b480b7034c0478655001a124c8aa886510ba1f0c7d1807301123d3c532845d09f60eb440d4011802201f4521865500e617cc214401180b601cc00c85b90b9617242e1862b0c4e00444ea8a3907ae06942b980a880fb034c0478a3f0b920064039405b81a6003403983750bf6023c32a85f90bfa178c08380b900fa0294053805d00b6290c4f78a3b011212bc43987cf103207d423884fb075a18541d4813f03b202a4a538a38817317ec069800d08fa0f5c2dd908d09f1029632a80730bf217f42fd810700fa0294053c4930b9241348aa8dd91522280443281d511b1029603983750bf217f42fd8a4313de28ec04484ff10e6313c4ea93e729660bdc15b8285031a496401480311471023e38a8a9b2a620034047847d09a204da047c3cf03c5022625781de803317ec04680a5293a008416880890caa00640b88703001a163c0478a1f141227cc23b909b056602f44ec408f86ea12ac7a780c3140a07844f74089803205c4381800d0042163c2fd80b914560b4411f89fd147e17dc0ce84931b2e0122006c0732a62003404480df011e008c51080a714e6004c9178a0a814f28842e485fb00420b444fa808d293a09ec05e80c704e23912047c08f01f2197432a80bf207e21c440680a6817f48bc222408f81f20dc42e4865501b2023c96082792431023e10e85fd145e023c50c8233012a26ec2ea943103d6068c09c848b227207ec24d847109ed02561598d30811f1abc07482c913d2066c15987250d8e08c443280c91d91022600680df06b654c41cb8065022201cc2f9903f10e602242ea85cf04da09ac27e94c701f20d42044c08f0bf20e5c032811100e640fc438880d10e61f3c43785f306e2105c35d865d0d620dfc14b80bf04d613f42e286571f56065c2db837b19e20cec04486250c56151c04a868d10da112c24484048113019408885f30d6213f481f886f06e217147d58871101a21cc3e7880f07720f0c1d683d7074e0ea419181010cae197430285470c423734346953b020e05f422981b303aa0222080d511275e54246f98471040d02fe03281110be64bdc2c88565075a0e9c19093af2a121a049d1821d256d023e1cb8065022201cc81f887310321f3c43785f306e2105c35d86b1069613fc28a88570656152c2ee8547075a0eac1358ed70b56173c2db8e470bfa3db41c983831a0d003606f800d05060d6c2e983cf06f24c0498586bb072e0c2c039808f00ca044481f88731032203c32b9355069617e480d8b190386151ca2a826c801b037c0068a35017e040406f8a730cba0f3c32a807329fa13ec24e844b04de0ecc70b81de82030f3c26884f8817f28d41e785d303b5003632a80bf001a174c1e7807326024c2c1228a6506f20c2c1e7821b1512170c08082790545040658c83b30bf2151c54893510a21003605f8a430bf6008469d8249037619e450280c31476321404682d10c4e00344f740bf8dae02fc002810113aa03e412d4101856603e406140bf8ba60f3c985831715c209e405f82f681bf29bc06c800501be03e451540df82ee0a94159825b13c9036625b8144818f036476580c681b313f431980fb14b629a4159912a818f17dc1b886af26461cc442e87f301b2124c8b480c70cb2296a06cc9db14160acc39b40c7892645a428589d8817f367410d8102805b00b403280ab004608d2016c065015608d41e08107046e00b41e540b581f20d6a055c0470405027e337882e811f467413540658406023c03280ab0996027a047c0ab00ca0d6c0b88351013e01cca4e83910cf64e9415b9081072606742fb804707de05dc331870101b20dd435985fb041609b405a879b0b3602fc13584fd0b8e3eac40a941f0696023c2158404817f06742e785910c4e0d2c2a385090372031a05ac3930bee2064939826b0b9e1644313834b02a252d204fc0ab01764f3c0bb80b5089e027a05ad3cf02ee05c41a8806506b602ac05d85fb016a0e4411980bf04d62b6c1cb821505061c048d280df1542028c29d40bf95b60e5c2e7806506b602ac05d85fb081a127c38091a501be3e2c313864900ae092a05ac60507b9027e56d839680cb05c4032929d09820e5c03985fb1e820d44a4e870102f60e440f38027072620cc372879b10324eac1a5809f003e0c4c1174065a58202ac2fd9495293a011c38080270d2a07fc05f8b491a2e019457b810081570064055817106a102aea4e810f050601cc05a835b06e6163c1cb81770cc20f9c35987030042) (q (ReplayFast.packedGroup 6 0x2ed4608911d16b5005e01980770caa51cc00e801715522ca45bf807f0501005e021801d0066005c04886c710ca21747de859b185e1ef45654091898e19ec35c80331e4e3b4c01d844b01222c141598c2e812300740198491094217645a38ad6802f00740198bd1002e082201bc03500de00dc003406f80de0e9403b800707de00d4206801d006603c40548491012235b2054c007006a01bc05780f1089600cc03b8655074a02a46b680c501b61a4414280d881b700cc32a801d109e203438f8d9523d2017c251810c818b01dc32e920917d902a61f780a8815f477c00340a9881a024606286df05c101be5528006806b02ec00e847d1a2600d202bcc4b00e500d6019801d0176124401a805710ba419400e807306ea120a02bc01d006636548ab8110806b001c00e80330caa196403b8a8308c20a7c01a93451c3628f454b8c53162d001e00e8033000e297c05d849f0922015c514806f152e408c05786590566064a037c00714be02ec02b8a2900660074248849f07ce02a403b8661229e28f401a922f150638745094057800e02ec52f8033003a037c54b902324360e0202ac0330b960902021c03301d230b2003c01d08fa015c06d8043000e01dc019801d092201540198655003a12443f787f320ca1f6440688670ffe365490887b300de2bc405b841880df195424883e70cc20a64227926725ca109427484e7069a0384a57405f992200d469c40578086007423e82c10066124402b8ce900be324401a8d391b2a2174832933e80bf0074019914d0e7e196469c80f1016e37ba02bc043003a00cc24880572362017c8268c9c80bf007401980430922015c8d8847d058211dc01a841910ba41948214057808600cc318865500ee0a7c00e803304a2014402b82ed056e47c2028c29f049619241288e6d246e0814a0786ab0815010e00e803319aa040c1f3805118ee124c02f8d27095a199c8e190db00ee1fcc4338875261e1b2c8df86dd212617d468a8d1d16e6176c9df80f100860aec0788c2e80bf00cc00e805118ee124c66a83e708fa036c86d87f310ce00cc00e849322aa001c1c04051803a335423e8033006a345427e865901b632bc1ba80f1185e01449178bd080a300741f380990fde121a00ec05f01f2007458d805e803b0144019805f003a01dc32a8101046602540798184803b01bc00e80bb00de014403b809101ce28f2037c0f300bf29b4080805f00a2094c0788ee880bf0244666805100ee0074679844f00660404129805f024a21747de80df197a0b4408e87871a0601bc67d803518da0c9c653411d803a33cc0488ccd00a201dc08080330caa017c0928863101a037c61190290a8e4b9442e8fbd0fb2219440c844f0cc6127408e8afb03360a8412c8257194e109c2ee8321163a340a08ec05100ee00cc00e8cf30caa0244666810100be0494431880d04a621747de80df197a0b44972828504260bb202fc05f1846037e0dd83d280bf00cc00e8cf301223334028807705662bec653832700d631b200ec0510202094c019805f01be308c774802105a604741598afb00d602dc00e411d80be0404129805101be3ba403b8033184600841688b69033a0adc32a82a1213e21a408e40df80be03c4536405f81f203cc028810104a6368438194df096e0fc427c8ca30ee9014602880f900bd014602880a981be02a437e81be80a3017c46b8051024e28a2028c127152e049c05d81010466094c0938ded00be02442c090ad10de3f0c157813f00a238ea09fc101024e02442c090ad10de1c7c05b84cf00be00cc093929d147a4dcc541412781e6017e0488101006629b402f80071a1603c4611823305662bec14f8e6d04962da43248ee1188a0c3202fc05f2436308a02fc05f027e342c09380c919e504fe0038a6c80bf0a940808253181e0ae402f4127820208cc0488ccd0cde52a40924091812229b407880910066308c093813f05662bec536803785a600da09fc091024e0374679810104a6049442e8fbd0fa232f2093c0910202094c5528ee8812303cc07c810107ee22ec0488126826f0fdc35d83370809049e1298da0820304049178bc6823b00cc88a86c719f6172408e4125806644547eb8cfb023b00d46364111947a043e01a8a82820700cc2e1846b006a3452080c0f3245e284a07ec06b147903a601a91fa81cf00cc52f832700e5036617b80a905e1001e37e82d3000d017e5b48fe11a150156241933d06ea3272020ce49286a330a01acfc70282454c0c7831d2336102c1fa836d006a086c04d802908e20152019c33501b200cc16982cb0082039c03b403381fa017c17f833501ce01dc06c80e900660c3c02083c90f46131c14a814f063d03f619a8c3d006500de263803680bf0cd4073807701b2017c019947300820e948d040e7954a00ca02fc30701fa1c0c16f871300ee0364200865d01d2039c15680330be60dd461b887310de1f3c8238335097a017c1f2848681fb00cc67f833481d3039c15680e906c2128418340e9866a039c156807d05be12bc18340e781e60cd206fc6fd000d00ce019922f061d00ce01980d981e20cd2064c713037e02a469a403380660b7c1888335058a0aec129841b01e605341564033866a0c4435c830705a601f41b080c90bfe19e43c39319098a01dc15680d90076194c1278b0700650366146815f06f9) (ReplayFast.packedGroup 6 0xfc49608063016e05ac8cd825c815700b401a801300aa1b5c02bc3f102d6328c26781ca806b015407c80630176015402b802d258200d422580c3040201ca02bc0550dae015c95480cc80af28ac05d8a1f089e129c0168655245e280c3348895112e04348d784e7101a13a408d8e3480ab015491780571416004c0318a6e80af015c02a922f00c605bc01686d7054a0acc03189bb016e3a6405d8491074602ac5868a14815700b400990ad150a04bc437405580aa018e004804680ab48bc05d80631442282c0048a6f23da054c4fa805514ae02aca508a6a815700b48f689f520b221bc38f91e9146a08dc55380d719110156016905910de1c7c8f48a3500fe21c44068655017e40a42a38055012201cc1c58a6a80c702ec1d1802d09221b5c74c8063209201ca031c0630059022e2e5806480af00b402b80ba80cb4bbc03940598be601ca016d22f005900be04580ea805b00b4055802e805b002405f802d05060a941c8806507b2054c02c826b021e454c710834a80b300240a982a507b20e440168283016a21c44068873103202ac0bb807f017e195ca0f834b0122528402c8055072e01bc2a39029017502d6032866920b20e4c0d5818900e630dc1ad402d801201941c891ed07260afc334948d10de411c016806f00e6019405d84a92a9e02d2016c02d06e602d2016c1eb04d6171401685a7034e0adc80641a7805a023c13681eb04d613f41528065072219a47d783d8805b07ac13584fd017e041c03283910cd21ac40e283930bea0afc016948d034e21cc04192b7105a07540e98db883d701f40e288dd005907a62e49448800f54ac003400d801a001a008c011000d079e134800682cf059c003416582ca001a00cc019000d016e02d800681a7034c00340238046001a063c0c7000d02fe05f8006807300e40034115822a001a0f1ce01000d078620e8006808b0114003410b8216001a0eec36b000d00c6018800681db03b400341db8416001a049c093000d04d609a80068197032c00341d984ee001a0ebc3bf000d007600e8006839b0c0c00341c7876a001a0acc159000d04b60968006838b083400341c39f26001a0dfd077000d06f61388006837752ac00341b99c16001a0dac223000d06ce10c8006835f310c00341ad99a2001a0c9d383000d011e023800683230734003418fa612001a0c6cdfb000d062e619800683133dfc00341858a46001a0c0c1c5000d05f6a5c800682e706f4003417198ea001a0afcd47000d05560d7800682a335c4003414d9a2e001a0a2d41b000d04fe4d78006827354440034137aa02001a093ccd9000d049609c8006823b420400341179542001a088d509000d043e2ac8006820743ec0034101a0f6001a07fd533000d028e051800681fb164400340eb9e7e001a029c053000d03a689d800681cf4bd400340e1a1ea001a06ec565000d036e2b6800681ab15ac00340c98e22001a062c61d000d02be30a8006815317f4003409f8bf6001a048c5f9000d023e2ea800680ff174c003407d8b9e001a03bc701000d01be38a800680bf0f34003405d87aa001a02cc62b000d0156314800680a3189c003404d8c5a001a024c49108fd010e5cf8bc309260d5a020c0bb009a019201bc01f03b900d609b929c8067023c49d40318e0206d2017c3e300c900861fc8338803b01740184015832a03aa003c00701e20072003c015182200bc03b8007002a330c009922f1769001e00e807d000d007600a8072802f08cc04f4015806a005c003801501e233fc010801d006600dc565806b209a030a01bc021003a00cc01b804100d6505c8268b4c8083032491780770026021201bc01d095e0af4020803715e1010600e803300d6413415e801d095e11dc01bc3e70cce36a2010c07d163e01f400e803301e201ac6248c91282e17242498b850bee0674010804919fe33a2010c4fd016e34e200ac01d06ea001c00a8a29006e010c54b80dd0042297c16684ab03c2284a01bc01713c6007401b8032802b005c4f18007003a11f40198015152e01ac02a81e9209500d600b8007003a00cc381803501e2010201ac007002e00d2020ca9713c600de82680fc806b00740198035209a12bc1ba871300ee077c43790472a6200dc035922f1d8900de00e933115e100d63818b1f2a621c4c03b8703003a11f40198ce90082453c0358c90802f00d4003803700a2005c52f405180b201445b184bd0f9203fc5948077002603c419440518be6007425780330b9654c40788c1b05664ec4028807680b301f40198ce9097a1f2407f8bed00ee195402c80f1189101660198233012900de01a8007006e010c03e8b8501e2312402880330566007425583e706ea01dc1c08661245e2fb411985988087001c4fd80d5152d00de003801d09560f9c1ba80c900ee1fb40ef4035802e00cc2e5801d06ea001c23e802f00ee00d452f84ab0cc2010c54b86f3006e396a021c02f00ee005c003803514be19840cc85f70066172c00e837508fa008400a82cd1452284c1598737022e00de27e810f03d100d601980770caa007423e807d008200d467483e7006e453402f4037803a0dd401986af24e61fc4243403580ee06642fb80330b9600741ba86af03be01643f6402f8192001a00bd531000f001c01a806f006e03c4019822900ee195416987a3008651cc017801715ce)))) (q (q (ReplayFast.packedGroup 6 0x441f4806580c60aaa030c495091e0d6202dcb090e590166357828e80af467405b80b480a30144006405580120322028c00505f60ec41988055089603cc028405586620154227834705f6001400480f30562451c19680c90325015600282fb07620cc4960805189a6001415880e502f1013e1b8837305690016027800500560be2027c04f0057003400482d30055013e004800d009e03c4061404f800a02fc006804f046653b45d5404fa45e00140068047192a195401b80bf175603cc072804f016e025456e404f800a03cc63986630caa321c40991bf07ce218c23b880d009e2d4c91b828522de1a3c3488c8b0a8e112ca7782670815013e8df88650b8613f400291e718b100f605f82cf02e2068c0da81be806f0034004806f017e0bdc17981bd021213e2002c00d01e248bc031803d006e00145cf80c3174e197432a804f1f4a0acc2e592ef1731013e0048037174e00145cf804f109a3e8c02a404f807a00dc5d386550cba00145cf804f0a8e1a3422580b708164b0403a830b03921152027c0bf011e46e401b8ba7007a00145cf91fd00ea013c67b813100a2015697f8b9880a321cc40787c7061608ba027c03d006e47f403a85c3017e023c8dc8ba70caa19740028b9f01862c8c15e82a902ea4b04117848d0896099c0b1808702222e8a002c037018600f400480bf00de0bdc00281bd05660784026808500ce005201bc009006e02fc03782f705e606f427c8109001900de0618013057619a401e86d700c60aac01b80b105662b6405b8c830cb2170c028921c806f018c15580a525820fc4079816b03fe10246518057062a00dc02740518952315a01ed22f007901060768129194500f636b806300220ffa00fc3ed20be128417d401b803e006a01acdf919f100ce15b80f4806301ec0b6402f81e60032016c0db01aa00a2015c0bf00ee0bca013c30924ed006632e8663172d0046078800d8012009c0068703011a00b40f38018801b0034004802a801b00345218009004e00b4037805a801b00240158027005a034c037800d006619740398c3710e22034826847d017e0044a98813909a2151c62e84f68057009c069806f001a11f40ee4027a45e00d4013802b145e03e401a8027001200ac51780471d3229cc05d802d092200d4011802d008e2a6c32a8153046e02fc8ed899f050a51940c589e90a8e34ac908402b806a009c50c80090056032454d802f140200b432a8233006a02ec4198095213e27a4434806b23d2290a017c02d006a009c004802b01922a6c32a8a19046602fc01886bb007a03dc04a89e9237200ba01ec03d005900c60138035001200ac064802d1536195450c8233006200f6047809513d100c605d802d006a009c5398491054a002401580c9017e00c405c80b7034601ac0e78a89148604c42e1937306e6459443285470f860e240074031817600b401a802714e61244004802b01922a6c925885d143208cc7de90650a5647ba015c2a5004e002401a80bb005a001405c808f00d6290c24a802b29b2049467b8a890a8e4d1a015c0bf05c60bca013c009005a01dc0138679023a00c401581db000a0acc4e740318176037c00480270cf2047403b80bf01fa027c0168a2503b6274c0188491019a04b45104031800a041c0db809f22ca151c58e8127009a0d74808402b833a0024013867900ee02fc07e91b5013e00b40ed8005185a0acc07d84fd005651fc018807313b63a3c8df402b823a027c03b84cb025a02d2013c009013e011c03b802d004e039c8a8947f00e61274018802b13fa29bc5a381db13c900ae00480270062031c15b8077007a037c0168655005602b41198de503b62782018c09f00ee51fc1a7803b024100ae004803d00ee009c8a8809f28fe01cc06382b7005a195405d802b0062053c03b824d1e0900c606f8035005a0a044f780410466379403589ce8057172424a82e923d1009e01e8009013e037c05d802d0d5e01cc0bd8027056e00ac01885c923d20dc41938865143e29742df89f2806301cc0bd809f004e0adc0158663017e01dc08380df005a00c450f889f1142297423b89f3046617bc093814f0106151c94f94c30a5a36e48fa8ef9102a01c41438289064a177c8484031805a195404f8077017e113c0188a3b13de45fc9d58a39103201f442a8e6300a100c60168655056e027c03b80df017e01fc09380310a8e017c81480a310aa213c40c8859015a177c0e189e08057011c06f802d145600ac54689fd2756089440a81a10bbe28fc03589e4807b002405d8a1100aa282401e807280ab002405d809f00ee00b4073915128fe01cc24e89eb141612445a381db010900f60168047142a195404f8077017e0c9c5028e7d024d00d600480ab006a015436b80bb005a01647af80611d3228540328655016e0a94016803d01160212032cf5f00c21b5c74c82a5005a01d42e18659018200f403240c1805a3d7c03a865900d62814177807280c30a7c064912680b302ac05f805500b248bc04780b7237201d4960806100c602ac9178a09011e02fc02a86bb017628540678a11012207fc0af80250c9d016691780bb006a0a9405580d7021a3a840168a09007a021403a84a700b20302086c02d03b20a7c504803d010a01d40eb8667094e03042f68a1081af01548ce80b5a582018c12e40ab806a015401680130156) (ReplayFast.packedGroup 6 0x5c3448f968057002400380bf003203f40378001035a00aa003c0090032001c567846300d206ca003c063012248bc051802300e6006400285cd00c2001c04c805d0072021427f85f10b3a0044043909f2aa500e60048038800f002405f809f003201441858007010a03f4087806f16210146004922f0032008c0c2813f017e102c23180fb001a01ec9f44007801214940028061004601cc2e68063012248bc0518663003201f400385471f3a147c070805100fe01bc2da944d0f7e025a003c00500c2008c03985cd00c6024403f944d0f7e001c2da81a9012e117410f4097804601cc00285cd00022aac07290530019024601180730332066c04c91ed010d001e004800500c2008c03985cd09fe018c05f922f014601fc2f78fab102a14b484b814b01324a04003406186e201fa028c009004601cc00c831d000a173418d830b010a13fc031922f0146198c03e81831fce01fc2f7837100a2026402e8199029e16747d58723102a0794297839f2a620182031c6b5015a035a030c5ef000a13fc568800d01e60392028c009017e06bc00380e1012e01bc1ed4023816e0066004922f01460344011808f017e014400c80c9013e195c04880050b8a46e424680630b5a068c03082fd01320a142bb8251132a04c4042854b26a6507a031c009017e008c047801301a2024400285c50032032404f865700c6000402881cf02620274042854b0a2620443e28cb900fd02760048067091a02fc09b815b00520bb41258e8908c602f432592bd25820c04075406180120244002922f0146008c00c80c90022021c11986b5013e018c000805101a2065c0d181a5013201743c6808502a201fc19085f707620dc403080a1074d024603580228033018c011806b0031018ea9880508033002400c80990002001401180bf011e06c491780a301a6033c03f83b100c616b4048816900ce0214a04814f013a01348088b49068a0d740838f8d1e120a44746817f01c6424204ec009015e3c02031c009004602fc0e69011028900660048019004501460048023011e0144054806b00c604040e68d05022a4042031c00900c6008a028c00900460144031c06f000201ac0154051804601ac0048023013248bc008809d01a2023403f8063013e028c043823301b20a143c680850122063c2a386570bee067435a866f09fa001408585c50b3a3eac979878f109e10441314023801201cc03180d1013e195c011922f0146198c2e38051049604f402d872d04a24b6c225869502623ffc18581030a2e0214407854b28ed014604f86570046002414d829d245e028c0088087027a01441b481812021014600484fd0cc6195c14286b5046603a43cc85c70896554c15b805d0d222154427880f10820f942048ca30616067c8c1854700a103a640690d507ca433a011c009017e48bc051809f0cc601bc17b802305e60a140de8087056e0784026844b0a8e1a4c8e69552815b03e404340a7865651443ed814880c31284017807080bb00cc04e4053976602b2020cafd209a2ba2009c0130012051c0298040802700bc0008063002201ac00280e5014e123c24a8061245e004c1cc4053828e002402e805302aa050c21d93e704a241ac0748195038d03ee0c881ba80a305cc0f1402b8056014200fc02b003d02f601580bc81ef00ac0f8400f8056003a07ac02b175903be01583ec81db00ac592409d80560272073c02b124d039601580e481bf00ac1c240db80564ca206bc02b078903560158c9a81a700ac1d040d180560e72067c02b073503360158bba818f00ac60b40c3805634f2060c02b198d02ee0158d0e817300ac26440b5805630a2058c02b16dd02ae0158bcc814b00ac65640a380560d4a04fc02b068d02660158332811b00ac198408780560cba042c02b065901fe01582fa80e700ac16d407180560ac2032c02b15d9010e0158b00806b00ac680401b95fa177c6124019815202fc035817d0372019ca67400180c600ac006800100e2196400480bf006a006c15580f1245e30d400c8b8d00860a04054923700ca21747d1807280cb02fc53d8005022e022a021c0f10cb202fc82c887310de206438f941f14f602b40028091011900d6017801b0022307a00dc02f0086094c152801b006a019200dc08700d60014006802b010e123400d8009010a026466d800106aa1964021825300f200f45bc819d077a00ac00083550b8613f403f40998056021c000808506aa19640218233005e0f1427e866f07ce4354431806b14f60012043c02b010a010c58583550566066c00085c30cb208cc39240858086004c0324043808648bc1ab4043810e010c00480bf01520214002808d822e047c045c06902b50216017922f010a2f0a043c02b245e2f5a021c087245e0014017800117862c9c02183730bea067402c408780560a94031922f00d6044a042d04d175d0006917802b00c60aac00080111855000603880630556002400880010cba195409a8005010a05040ab80ef01ee00d41d1849323fd00d60158035183d021600480d10309007600e80288107002405f82ec800300ac05b8b0b17ae0aac32a8c350566000400680f3006a020c66d83e7013204ca041c02b055630d400680f3006a02dc58582b317ae195403c92cb000a07a442e8fbd104101fea338cb480ef00ac2774073986e302a038d22f0056)) (q (ReplayFast.packedGroup 5 0x6e00480bf251d00660048023001600140078033056e02fc00d807d0a3e06ec185922f00f2020c0658247003200e401893268033002400080470192417c2e4849517c6007c3dd801911ca2aaa00fc009008e032481d904d2126014a00dc0090002002c00284950036003c0198047019230f482f801f0caa19743bf80f51f6e553a00fc0090066011c06480410cb200ac826801e8047002400580050036003c01982b707de011c06480bf0a8e00ec024867f005a30f4176828500462cac03d816d1bfa005c020c075057630ea011c0010efe008c02083de805b002403c802c8093002401d80470192160c9a08367081500ee004804701ba03245638e8b271e058200dc009001e0adc05f82ed050a023c01980470192000403c8c3d00164a3c8dc803d000a058c07386550cba47a4431885d101a3e8c74e85470206417c5ac400f8012011c06480bf00760b3c91b801b011e01ac07f817119ee024c0078be52021006e004803b23da011c0648001009230f400587bb000a55243bf801b10dd012602480008077000401d804995fe013a01dc04910de1c7c078803b009f0014005c3ef023e002c045403b8012011c064800123d24dcc01d80b719f9012600080490012011c06480012a9232a45b08b54809b03cc02180950169011e00480bf005e0bcc06c829d00a2102c027804702760d8c0264051801202fc179802f029a011c027c0010136036c26a404782b6036201dcc2515fa2dd45b540238caa2f4c7d440178a1a01542a3801700465044008803b016a02ec02180ab0566016c3319115050a3aaa01dc00900de00046ca8863101a151c248845506161434205824f00b6112c01d8285000a19342ec80c08047504400b865900aa151c1278651046e00ec002802300564434020c65d0cb2170c20f812a8057309457e886b1791008e2a38493083e115200fc041182621ac5db40198be617b465240178a8e004c22a830b00ce094400a840a800f0024023800900560214003808d013e006400b80f900e20f9c00f800502ca454c00080d500fe151c2278eba803f00248f68099004601cc0e081670001005e0158007245e028c04f8663002e007c0028009004601cc2e68063010a02340488051005e0784038807f009e112c0534051811a00640008051010a451c03f401f801200ac0428007011a027c00c922f02ca46748a9800100fe007c0388547089e0882028c05700e1005e006800900c600ac0428007011a024404f8019245e005c0b2919d22a601dc02f800100fe0d0400f80c520e5005e1d6808709fe023491780a30cc6008c03980050b9a00bc038804f00fe0f9c2558aef014e) (q (ReplayFast.packedGroup 4 0x548a2836519460634094804500d90006017800d0006003c91780090002001c2518047019203c400580050026004420140138002001c25195508023002400385f3008e03240ef86d90cd20d22007c0090006011c064922f01e203ba001c00f000602940048003245e003c02380c9017e004c047801100f202dc8dc800b091a001401e801710ba3ef406680c7106603b200bc009008e03240008d9523d2030a009c009000648bc0078047019203c406680c100ca031c11986550129000e00180010942124400580050bb20ec4225840b06164f4c3df87c320ca21941e890b48007000c00780b10bee005c0218011002602d40ce80b7001600d4002837100b1005e00780b10012011c064800f0176195491780ab01e2002c05a80e505660e3a001c009245e003c02380c923da005c00180b5017602ac11986550099005e00482cf017e023c176806b01fe05c467b8187024606d40498ad3035d000e004800109420b3c05f81d1001e0fbc20680470032149409b867f02b201e4176800b00520a14002807b0bb210b459d93e902da112c3c4814b264e000c79b840b046208ec18a802102ba02cc00b826501ed0066000922f001600142ec844b001202a416780bf02320fbc03c840b00360bb4082803f060200740fc8027035d003e00782b70032) (ReplayFast.packedGroup 2 0x6e48bc006813d0012011c00182e704a20b3c95b824b0c92192c000811f019207fc1078b490012011c17380c9000207fc1678005023e00bc05f80df0112233c0368009009602fc0d880811b5a399c19e8210800b000401780b88007002405f82ed00120a740008047019202fc09e81ff004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32990 : (runProg 6 (evenMask 217) (s32990,get4 s32990 0) p32990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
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
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h78 h80 h90 h96 h103 h106 h110
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u74 := (R u106 (R u90 (R u78 Z485 78) 90) 106)
  have u14 := (R u78 Z652 78)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u96 (R u90 (R u78 Z1538 78) 90) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u77 := (R (R (R (R u78 (R Z701 u74 74) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z704 u74 74) 78) u80 80) u94 94) u110 110)
  have u66 := (R u70 (R u68 (R u65 Z62 65) 68) 70)
  have u69 := (R u77 (R u70 (R u65 Z206 65) 70) 77)
  have u6 := (R u70 Z228 70)
  have u13 := (R u77 Z599 77)
  have good : Claims4 f s32990 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1181,(R Z4936 u15 15),Z1181,Z1181⟩,⟨(R u106 Z2164 106),Z5528,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u117 Z2845 117),(R Z7105 u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z330 u69 69) u103 103),(R Z3930 u103 103),(R (R Z330 u69 69) u103 103),(R (R Z330 u69 69) u103 103)⟩,⟨Z1392,(R Z5042 u15 15),Z1392,Z1392⟩,⟨(R Z2318 u13 13),Z5694,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u121 Z3040 121),(R Z7409 u80 80),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u77 Z743 77),Z4244,(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R u65 Z1692 65),Z5171,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5827,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R u96 Z3299 96),(R Z7622 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R u4 Z990 4),Z4632,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1935,Z5307,Z1935,Z1935⟩,⟨Z2715,(R Z6541 u94 94),Z2715,Z2715⟩,⟨Z3545,Z7840,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3795,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u96 Z1219 96),(R Z4971 u15 15),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2210,Z5561,Z2210,Z2210⟩,⟨Z2904,(R Z7139 u74 74),Z2904,Z2904⟩⟩,⟨⟨(R u1 Z389 1),(R Z4087 u15 15),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1438 96),Z5064,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2403,(R Z5724 u103 103),Z2403,Z2403⟩,⟨Z3097,(R Z7442 u80 80),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z814 1),(R Z4380 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z5192,Z1765,Z1765⟩,⟨(R Z2610 u122 122),Z5845,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3337,(R Z7687 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u53 Z1043 53),Z4680,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1986,Z5448,Z1986,Z1986⟩,⟨(R u117 Z2738 117),(R Z6899 u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3599⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3835,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u121 Z1277 121),(R Z5000 u15 15),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2237,Z5579,Z2237,Z2237⟩,⟨(R u57 Z2927 57),(R (R Z7171 u64 64) u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z526,Z4141,Z526,Z526⟩,⟨(R u96 Z1580 96),Z5101,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2439,(R Z5748 u103 103),Z2439,Z2439⟩,⟨Z3177,(R (R Z7473 u64 64) u80 80),Z3177,Z3177⟩⟩,⟨⟨(R u90 Z899 90),Z4493,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1816 u103 103),Z5233,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2662,Z5863,Z2662,Z2662⟩,⟨Z3417,(R Z7760 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z1103,Z4716,Z1103,Z1103⟩,⟨Z2047,Z5478,Z2047,Z2047⟩,⟨(R u53 Z2757 53),(R (R Z7000 u64 64) u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z3875,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1363,(R Z5026 u15 15),Z1363,Z1363⟩,⟨(R u106 Z2271 106),Z5675,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u57 Z3002 57),(R Z7264 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4180,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1599,(R Z5140 u103 103),Z1599,Z1599⟩,⟨Z2467,Z5806,Z2467,Z2467⟩,⟨Z3237,(R Z7551 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z961,(R Z4552 u103 103),Z961,Z961⟩,⟨(R u68 Z1854 68),(R Z5267 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2690,(R (R Z6168 u64 64) u74 74),Z2690,Z2690⟩,⟨Z3491,(R Z7819 u110 110),Z3491,Z3491⟩⟩,⟨⟨Z1146,(R Z4916 u15 15),Z1146,Z1146⟩,⟨(R Z2081 u103 103),Z5498,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2789 117),(R (R Z7038 u74 74) u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3775,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1192,(R Z4957 u15 15),Z1192,Z1192⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R Z5534 u103 103),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨Z2866,(R Z7110 u74 74),Z2866,Z2866⟩⟩,⟨⟨(R u4 Z340 4),Z3962,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1404,(R Z5046 u15 15),Z1404,Z1404⟩,⟨Z2332,Z5698,Z2332,Z2332⟩,⟨Z3066,(R Z7420 u80 80),Z3066,Z3066⟩⟩,⟨⟨(R u77 Z747 77),Z4324,(R u77 Z747 77),(R u77 Z747 77)⟩,⟨Z1706,Z5176,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5833,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3304,(R Z7632 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R u68 Z1006 68),Z4648,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1948 u6 6),Z5312,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u53 Z2721 53),(R Z6557 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3574,(R (R Z7845 u64 64) u110 110),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3803,Z88,Z88⟩,⟨Z1224,(R Z4975 u15 15),Z1224,Z1224⟩,⟨Z2216,Z5565,Z2216,Z2216⟩,⟨Z2908,(R (R Z7151 u64 64) u74 74),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),(R Z4100 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u13 13),Z5069,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2409,(R Z5729 u103 103),Z2409,Z2409⟩,⟨(R Z3101 u122 122),(R (R Z7450 u80 80) u94 94),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u65 Z849 65),Z4396,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1777,Z5218,Z1777,Z1777⟩,⟨Z2633,Z5850,Z2633,Z2633⟩,⟨Z3352,Z7715,Z3352,Z3352⟩⟩,⟨⟨(R u117 Z1062 117),Z4692,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2001,Z5452,Z2001,Z2001⟩,⟨(R u117 Z2743 117),(R Z6934 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3841,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5005 u15 15) u103 103),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2241,Z5583,Z2241,Z2241⟩,⟨(R u121 Z2938 121),(R Z7196 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z541,Z4153,Z541,Z541⟩,⟨(R u96 Z1584 96),Z5110,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2448 u103 103),(R Z5752 u103 103),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R Z3181 u64 64),(R (R Z7478 u64 64) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z913 u66 66),Z4505,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u4 Z1825 4),Z5251,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2667,Z5868,Z2667,Z2667⟩,⟨Z3424,(R (R Z7768 u64 64) u94 94),Z3424,Z3424⟩⟩,⟨⟨Z1115,Z4729,Z1115,Z1115⟩,⟨Z2055,Z5485,Z2055,Z2055⟩,⟨(R u53 Z2761 53),(R Z7021 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3680⟩⟩,⟨⟨⟨(R u78 (R u70 Z269 70) 78),Z3879,(R u78 (R u70 Z269 70) 78),(R u78 (R u70 Z269 70) 78)⟩,⟨Z1370,(R Z5030 u15 15),Z1370,Z1370⟩,⟨Z2275,Z5679,Z2275,Z2275⟩,⟨(R u57 Z3012 57),(R Z7277 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4188,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1641 96),(R Z5145 u103 103),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R Z2477 u64 64),Z5813,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3258,(R Z7578 u94 94),Z3258,Z3258⟩⟩,⟨⟨Z968,Z4600,Z968,Z968⟩,⟨(R u68 Z1862 68),Z5288,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2697,(R Z6293 u80 80),Z2697,Z2697⟩,⟨Z3500,(R Z7826 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z1158,(R Z4920 u15 15),Z1158,Z1158⟩,⟨(R u57 Z2099 57),Z5503,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2809 53),(R Z7048 u74 74),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1208 u32 32),(R Z4961 u15 15),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2193,(R Z5538 u103 103),Z2193,Z2193⟩,⟨(R Z2881 u64 64),(R Z7115 u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4061 u15 15),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5050 u15 15),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2351,Z5704,Z2351,Z2351⟩,⟨(R Z3075 u64 64),(R Z7425 u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z756 u80 80),Z4344,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R Z1736 u42 42),Z5180,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2581,Z5837,Z2581,Z2581⟩,⟨(R u96 Z3308 96),(R Z7659 u64 64),(R u96 Z3308 96),(R u96 Z3308 96)⟩⟩,⟨⟨(R u68 Z1013 68),Z4660,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1962,Z5426,Z1962,Z1962⟩,⟨(R u53 Z2726 53),(R Z6597 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3583,(R (R Z7851 u64 64) u110 110),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3809,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1235,(R (R Z4991 u15 15) u103 103),Z1235,Z1235⟩,⟨Z2223,Z5569,Z2223,Z2223⟩,⟨(R u57 Z2914 57),(R (R Z7157 u64 64) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z4112 u15 15),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R Z1495 u94 94),Z5093,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2418,(R Z5735 u103 103),Z2418,Z2418⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7459 u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z864,Z4408,Z864,Z864⟩,⟨Z1789,(R Z5224 u103 103),Z1789,Z1789⟩,⟨Z2645,Z5855,Z2645,Z2645⟩,⟨Z3359,(R (R Z7740 u64 64) u94 94),Z3359,Z3359⟩⟩,⟨⟨Z1076,Z4700,Z1076,Z1076⟩,⟨Z2032,(R Z5458 u103 103),Z2032,Z2032⟩,⟨(R u117 Z2748 117),(R (R Z6945 u64 64) u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3860,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z5009 u15 15) u103 103),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2249,(R Z5656 u103 103),Z2249,Z2249⟩,⟨(R u121 Z2944 121),(R Z7217 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z546,Z4164,Z546,Z546⟩,⟨(R u96 Z1588 96),Z5130,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2453 u103 103),Z5794,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨(R (R Z3206 u94 94) u122 122),(R (R (R Z7485 u64 64) u80 80) u110 110),(R (R Z3206 u94 94) u122 122),(R (R Z3206 u94 94) u122 122)⟩⟩,⟨⟨Z938,(R Z4524 u103 103),Z938,Z938⟩,⟨(R u4 Z1833 4),Z5256,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2674,Z5872,Z2674,Z2674⟩,⟨Z3430,Z7785,Z3430,Z3430⟩⟩,⟨⟨Z1129,(R Z4906 u15 15),Z1129,Z1129⟩,⟨Z2071,Z5490,Z2071,Z2071⟩,⟨(R u117 Z2781 117),(R Z7026 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3686⟩⟩,⟨⟨⟨Z291,Z3883,Z291,Z291⟩,⟨Z1377,(R Z5034 u15 15),Z1377,Z1377⟩,⟨(R u106 Z2281 106),Z5685,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z3026 121),(R Z7282 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 (R u77 Z628 77) 78),(R Z4212 u103 103),(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),Z5161,(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨Z2488,Z5817,Z2488,Z2488⟩,⟨Z3263,Z7599,Z3263,Z3263⟩⟩,⟨⟨(R u4 Z976 4),Z4609,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z5292,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2704,(R Z6328 u80 80),Z2704,Z2704⟩,⟨Z3506,(R Z7831 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z1163,(R (R Z4926 u15 15) u103 103),Z1163,Z1163⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5507,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2819 53),(R (R Z7071 u74 74) u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1215,(R Z4965 u15 15),Z1215,Z1215⟩,⟨Z2202,Z5554,Z2202,Z2202⟩,⟨Z2900,(R Z7126 u74 74),Z2900,Z2900⟩⟩,⟨⟨(R u70 (R u68 Z372 68) 70),(R Z4068 u15 15),(R u70 (R u68 Z372 68) 70),(R u70 (R u68 Z372 68) 70)⟩,⟨(R u96 Z1427 96),(R Z5054 u15 15),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2371 u14 14) u42 42),(R Z5717 u103 103),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨Z3084,(R Z7432 u80 80),Z3084,Z3084⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4360,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1750,Z5185,Z1750,Z1750⟩,⟨Z2598,Z5841,Z2598,Z2598⟩,⟨Z3319,(R Z7677 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u53 Z1027 53),Z4672,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1971 u110 110),(R Z5443 u103 103),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2732 53),(R Z6705 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3828,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4996 u15 15),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2233,Z5573,Z2233,Z2233⟩,⟨(R u57 Z2920 57),(R (R Z7162 u64 64) u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4117 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1564,Z5097,Z1564,Z1564⟩,⟨Z2431,(R Z5743 u103 103),Z2431,Z2431⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7468 u80 80),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z889 u26 26),(R Z4472 u103 103),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1805,Z5229,Z1805,Z1805⟩,⟨Z2658,Z5859,Z2658,Z2658⟩,⟨Z3390,(R (R Z7755 u94 94) u110 110),Z3390,Z3390⟩⟩,⟨⟨Z1091,Z4708,Z1091,Z1091⟩,⟨Z2036,(R Z5462 u103 103),Z2036,Z2036⟩,⟨Z2753,(R Z6970 u64 64),Z2753,Z2753⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3866,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1347,(R Z5022 u15 15),Z1347,Z1347⟩,⟨(R Z2266 u42 42),(R Z5662 u103 103),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2951 57),(R Z7238 u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4169,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1594,Z5135,Z1594,Z1594⟩,⟨Z2459,Z5800,Z2459,Z2459⟩,⟨(R Z3232 u64 64),(R Z7500 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z950,(R Z4536 u103 103),Z950,Z950⟩,⟨(R u4 Z1838 4),(R Z5263 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2681,(R Z6100 u64 64),Z2681,Z2681⟩,⟨Z3472,(R Z7796 u64 64),Z3472,Z3472⟩⟩,⟨⟨Z1135,(R Z4912 u15 15),Z1135,Z1135⟩,⟨(R Z2077 u103 103),Z5494,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u117 Z2785 117),(R (R Z7033 u64 64) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3719⟩⟩,⟨⟨⟨(R Z306 u15 15),(R Z3898 u15 15),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1387,(R Z5038 u15 15),Z1387,Z1387⟩,⟨Z2287,Z5690,Z2287,Z2287⟩,⟨(R u121 Z3036 121),(R Z7291 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),Z4232,(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨Z1659,Z5166,Z1659,Z1659⟩,⟨(R (R Z2504 u80 80) u110 110),Z5822,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3295,(R Z7617 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R u4 Z984 4),Z4620,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1905 117),Z5297,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2709,(R Z6453 u94 94),Z2709,Z2709⟩,⟨Z3538,(R Z7836 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z1177,(R Z4932 u15 15),Z1177,Z1177⟩,⟨(R u121 Z2123 121),Z5524,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2833 117),(R Z7089 u74 74),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1182,(R Z4952 u15 15),Z1182,Z1182⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z5529,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u117 Z2847 117),(R (R Z7106 u64 64) u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z333 u69 69) u103 103),Z3938,(R (R Z333 u69 69) u103 103),(R (R Z333 u69 69) u103 103)⟩,⟨Z1393,(R Z5043 u15 15),Z1393,Z1393⟩,⟨(R Z2319 u13 13),Z5695,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨(R u121 Z3041 121),(R (R Z7410 u64 64) u80 80),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u77 Z744 77),Z4248,(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R u65 Z1698 65),Z5172,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5828,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R u96 Z3300 96),(R Z7626 u64 64),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u68 Z999 68),Z4636,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1938,Z5308,Z1938,Z1938⟩,⟨Z2716,(R Z6545 u94 94),Z2716,Z2716⟩,⟨Z3546,(R Z7841 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3799,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1221,(R Z4972 u15 15),Z1221,Z1221⟩,⟨Z2212,Z5562,Z2212,Z2212⟩,⟨Z2905,(R Z7143 u74 74),Z2905,Z2905⟩⟩,⟨⟨(R u1 Z401 1),(R Z4088 u15 15),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 Z1439 96),Z5065,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2404,(R Z5725 u103 103),Z2404,Z2404⟩,⟨Z3098,(R (R Z7447 u80 80) u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z840 65),Z4388,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,Z5210,Z1770,Z1770⟩,⟨(R Z2611 u122 122),Z5847,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3339,(R Z7688 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u117 Z1053 117),Z4684,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1990,Z5449,Z1990,Z1990⟩,⟨(R u117 Z2739 117),(R (R Z6900 u64 64) u74 74),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3601⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3837,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1279 121),(R Z5001 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2238,Z5580,Z2238,Z2238⟩,⟨(R u57 Z2928 57),(R (R Z7172 u64 64) u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z532,Z4143,Z532,Z532⟩,⟨(R u96 Z1581 96),Z5103,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2440,(R Z5749 u103 103),Z2440,Z2440⟩,⟨Z3178,(R Z7474 u80 80),Z3178,Z3178⟩⟩,⟨⟨(R u90 Z901 90),Z4496,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R Z1817 u103 103),Z5234,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2663,Z5864,Z2663,Z2663⟩,⟨Z3418,(R (R Z7762 u64 64) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u70 Z1105 70),Z4720,(R u70 Z1105 70),(R u70 Z1105 70)⟩,⟨Z2050,Z5481,Z2050,Z2050⟩,⟨(R u53 Z2758 53),(R Z7008 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3876,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1364,(R Z5027 u15 15),Z1364,Z1364⟩,⟨(R u106 Z2272 106),Z5676,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3003 57),Z7272,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4181,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1605,(R Z5142 u103 103),Z1605,Z1605⟩,⟨Z2469,Z5808,Z2469,Z2469⟩,⟨Z3247,(R Z7566 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z964,Z4592,Z964,Z964⟩,⟨(R u68 Z1857 68),Z5281,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2692,(R Z6193 u94 94),Z2692,Z2692⟩,⟨Z3493,Z7820,Z3493,Z3493⟩⟩,⟨⟨Z1151,(R Z4917 u15 15),Z1151,Z1151⟩,⟨Z2082,Z5500,Z2082,Z2082⟩,⟨Z2806,(R Z7041 u74 74),Z2806,Z2806⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1198,(R Z4958 u15 15),Z1198,Z1198⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R Z5535 u103 103),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122)⟩,⟨Z2871,(R Z7111 u74 74),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z341 4),Z3966,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5047 u15 15),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u77 Z2336 77),Z5701,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3072,(R Z7421 u80 80),Z3072,Z3072⟩⟩,⟨⟨Z748,(R Z4328 u103 103),Z748,Z748⟩,⟨Z1712,Z5177,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5834,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u96 Z3305 96),Z7640,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R u68 Z1008 68),Z4652,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1949 u6 6),Z5419,(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨(R u53 Z2722 53),(R Z6561 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3575,(R Z7847 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3805,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z1226 96),(R Z4976 u15 15),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2220,Z5566,Z2220,Z2220⟩,⟨Z2909,(R Z7152 u74 74),Z2909,Z2909⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4101 u15 15),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R Z1471 u13 13),Z5071,(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨Z2412,(R Z5730 u103 103),Z2412,Z2412⟩,⟨(R Z3102 u122 122),(R (R Z7451 u80 80) u94 94),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u65 Z851 65),Z4400,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z5219,Z1782,Z1782⟩,⟨Z2634,Z5851,Z2634,Z2634⟩,⟨Z3353,(R Z7717 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u117 Z1064 117),Z4693,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2003,Z5453,Z2003,Z2003⟩,⟨(R u117 Z2744 117),(R Z6940 u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3854,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z5006 u15 15) u103 103),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2242,Z5585,Z2242,Z2242⟩,⟨(R u121 Z2941 121),(R Z7199 u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z543,Z4156,Z543,Z543⟩,⟨(R u96 Z1585 96),Z5111,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2449 u103 103),Z5789,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨(R Z3182 u64 64),(R Z7481 u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z917,Z4508,Z917,Z917⟩,⟨(R u4 Z1827 4),Z5252,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2668,Z5869,Z2668,Z2668⟩,⟨Z3425,(R Z7781 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u70 Z1118 70),Z4731,(R u70 Z1118 70),(R u70 Z1118 70)⟩,⟨Z2067,Z5486,Z2067,Z2067⟩,⟨(R u53 Z2762 53),(R Z7023 u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3682⟩⟩,⟨⟨⟨(R u78 (R u70 Z274 70) 78),Z3880,(R u78 (R u70 Z274 70) 78),(R u78 (R u70 Z274 70) 78)⟩,⟨Z1373,(R Z5031 u15 15),Z1373,Z1373⟩,⟨Z2276,Z5681,Z2276,Z2276⟩,⟨(R u57 Z3013 57),(R Z7279 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4196,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1650 96),(R Z5146 u103 103),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2478 u64 64),Z5814,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3259,(R Z7588 u94 94),Z3259,Z3259⟩⟩,⟨⟨Z969,Z4601,Z969,Z969⟩,⟨(R u68 Z1863 68),Z5289,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2698,(R Z6301 u80 80),Z2698,Z2698⟩,⟨Z3501,(R Z7827 u110 110),Z3501,Z3501⟩⟩,⟨⟨Z1160,(R Z4922 u15 15),Z1160,Z1160⟩,⟨(R u57 Z2100 57),Z5504,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2810 53),(R Z7051 u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z1210 96),(R Z4962 u15 15),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2194,(R Z5539 u103 103),Z2194,Z2194⟩,⟨(R Z2883 u64 64),(R Z7116 u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u70 (R u68 Z361 68) 70),(R Z4064 u15 15),(R u70 (R u68 Z361 68) 70),(R u70 (R u68 Z361 68) 70)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5051 u15 15),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2356,Z5705,Z2356,Z2356⟩,⟨Z3076,(R Z7428 u80 80),Z3076,Z3076⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4348,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u106 Z1743 106),Z5181,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2582,Z5838,Z2582,Z2582⟩,⟨(R u96 Z3309 96),(R Z7666 u64 64),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩,⟨⟨(R u68 Z1015 68),Z4664,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u70 Z1963 70),Z5428,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨(R u53 Z2728 53),(R Z6649 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3586,(R Z7852 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3823,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1248 57),(R Z4993 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2224,Z5570,Z2224,Z2224⟩,⟨(R u57 Z2916 57),(R (R Z7159 u74 74) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z493,(R Z4113 u15 15),Z493,Z493⟩,⟨Z1509,Z5094,Z1509,Z1509⟩,⟨(R Z2426 u15 15),(R Z5736 u103 103),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7460 u64 64) u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z885 u26 26),Z4412,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1790,Z5226,Z1790,Z1790⟩,⟨Z2646,Z5856,Z2646,Z2646⟩,⟨Z3382,(R (R Z7747 u64 64) u94 94),Z3382,Z3382⟩⟩,⟨⟨Z1077,Z4701,Z1077,Z1077⟩,⟨Z2033,(R Z5459 u103 103),Z2033,Z2033⟩,⟨(R u117 Z2750 117),(R Z6958 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3861,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1341,(R (R Z5010 u15 15) u103 103),Z1341,Z1341⟩,⟨Z2252,(R Z5657 u103 103),Z2252,Z2252⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7226 u64 64),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u4 Z548 4),Z4165,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1589 96),Z5131,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2454,Z5795,Z2454,Z2454⟩,⟨(R (R (R Z3207 u94 94) u110 110) u122 122),(R Z7486 u80 80),(R (R (R Z3207 u94 94) u110 110) u122 122),(R (R (R Z3207 u94 94) u110 110) u122 122)⟩⟩,⟨⟨Z940,(R Z4528 u103 103),Z940,Z940⟩,⟨(R u4 Z1834 4),Z5257,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2675,(R Z5914 u94 94),Z2675,Z2675⟩,⟨Z3469,(R Z7786 u64 64),Z3469,Z3469⟩⟩,⟨⟨Z1130,(R Z4907 u15 15),Z1130,Z1130⟩,⟨Z2072,Z5491,Z2072,Z2072⟩,⟨(R u117 Z2782 117),Z7028,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3691⟩⟩,⟨⟨⟨(R Z302 u15 15),Z3884,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1379,(R Z5035 u15 15),Z1379,Z1379⟩,⟨(R u106 Z2282 106),Z5686,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z3027 121),Z7285,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 (R u77 Z629 77) 78),Z4220,(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨(R u96 (R (R Z1656 u80 80) u94 94) 96),Z5162,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u96 (R (R Z1656 u80 80) u94 94) 96)⟩,⟨Z2497,Z5819,Z2497,Z2497⟩,⟨Z3291,Z7602,Z3291,Z3291⟩⟩,⟨⟨(R u4 Z978 4),Z4611,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z5294,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2705,(R Z6344 u80 80),Z2705,Z2705⟩,⟨Z3531,(R Z7832 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z1165,(R Z4928 u15 15),Z1165,Z1165⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5508,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2820 53),(R (R Z7076 u74 74) u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3791,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1216 96),(R Z4967 u15 15),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2204,Z5555,Z2204,Z2204⟩,⟨Z2901,(R (R Z7131 u74 74) u94 94),Z2901,Z2901⟩⟩,⟨⟨(R u70 (R u68 Z373 68) 70),(R Z4076 u15 15),(R u70 (R u68 Z373 68) 70),(R u70 (R u68 Z373 68) 70)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z5055 u15 15),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z5718 u103 103),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3086,(R (R Z7433 u64 64) u80 80),Z3086,Z3086⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4364,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u106 Z1752 106),Z5187,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2602,Z5842,Z2602,Z2602⟩,⟨Z3321,(R Z7681 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u53 Z1032 53),Z4673,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1981,Z5445,Z1981,Z1981⟩,⟨(R u53 Z2735 53),(R Z6889 u74 74),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3829,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4997 u15 15),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2234,Z5574,Z2234,Z2234⟩,⟨(R u57 Z2921 57),(R (R Z7168 u74 74) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z517,(R Z4120 u15 15),Z517,Z517⟩,⟨Z1566,Z5098,Z1566,Z1566⟩,⟨Z2433,(R Z5744 u103 103),Z2433,Z2433⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7470 u80 80) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z890 u26 26),Z4480,(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R Z1813 u103 103),Z5230,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2659,Z5860,Z2659,Z2659⟩,⟨Z3412,(R Z7756 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z1098,Z4712,Z1098,Z1098⟩,⟨Z2038,(R Z5463 u103 103),Z2038,Z2038⟩,⟨(R u53 Z2754 53),Z6976,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3868,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1349,(R Z5023 u15 15),Z1349,Z1349⟩,⟨(R Z2268 u42 42),Z5672,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z2999,(R Z7247 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z557 4),Z4172,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1596,Z5136,Z1596,Z1596⟩,⟨Z2461,Z5801,Z2461,Z2461⟩,⟨(R Z3233 u64 64),(R Z7511 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z952,(R Z4540 u103 103),Z952,Z952⟩,⟨(R u68 Z1848 68),(R Z5264 u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2683,(R (R Z6129 u74 74) u94 94),Z2683,Z2683⟩,⟨Z3475,(R Z7811 u64 64),Z3475,Z3475⟩⟩,⟨⟨Z1137,(R Z4913 u15 15),Z1137,Z1137⟩,⟨(R Z2078 u103 103),Z5495,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u117 Z2786 117),Z7034,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3721⟩⟩,⟨⟨⟨Z315,Z3902,Z315,Z315⟩,⟨Z1388,(R Z5039 u15 15),Z1388,Z1388⟩,⟨Z2293,Z5691,Z2293,Z2293⟩,⟨(R u121 Z3037 121),(R Z7292 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u77 Z641 77),Z4233,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u1 Z1663 1),Z5168,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u80 80) u110 110),Z5824,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3296,(R Z7619 u110 110),Z3296,Z3296⟩⟩,⟨⟨(R u4 Z986 4),Z4624,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),Z5301,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2710,(R Z6493 u94 94),Z2710,Z2710⟩,⟨Z3539,(R Z7837 u110 110),Z3539,Z3539⟩⟩,⟨⟨Z1178,(R Z4933 u15 15),Z1178,Z1178⟩,⟨(R u121 Z2125 121),Z5525,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2834 117),(R Z7093 u74 74),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1186,(R Z4954 u15 15),Z1186,Z1186⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),Z5530,(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122)⟩,⟨Z2859,(R (R Z7108 u74 74) u94 94),Z2859,Z2859⟩⟩,⟨⟨Z334,Z3950,Z334,Z334⟩,⟨Z1394,(R Z5044 u15 15),Z1394,Z1394⟩,⟨(R Z2320 u13 13),Z5696,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3050,(R Z7411 u80 80),Z3050,Z3050⟩⟩,⟨⟨(R u77 Z745 77),Z4252,(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R u65 Z1700 65),Z5174,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5830,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3301,(R (R Z7629 u64 64) u110 110),Z3301,Z3301⟩⟩,⟨⟨(R u68 Z1002 68),Z4640,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1945,Z5309,Z1945,Z1945⟩,⟨Z2717,(R Z6549 u94 94),Z2717,Z2717⟩,⟨Z3548,(R Z7842 u64 64),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3800,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u96 Z1222 96),(R Z4973 u15 15),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2213,Z5563,Z2213,Z2213⟩,⟨Z2906,(R (R Z7144 u64 64) u74 74),Z2906,Z2906⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4092 u15 15),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1447,Z5066,Z1447,Z1447⟩,⟨Z2406,(R Z5727 u103 103),Z2406,Z2406⟩,⟨(R Z3099 u122 122),(R (R Z7448 u80 80) u94 94),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u65 Z843 65),Z4392,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,(R Z5211 u103 103),Z1771,Z1771⟩,⟨Z2613,Z5848,Z2613,Z2613⟩,⟨Z3341,(R (R Z7696 u64 64) u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u117 Z1056 117),Z4685,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1995,Z5450,Z1995,Z1995⟩,⟨(R u117 Z2740 117),Z6914,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3603⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3839,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1280 121),(R (R Z5003 u15 15) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2239,Z5581,Z2239,Z2239⟩,⟨(R u57 Z2929 57),(R Z7190 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z538,Z4144,Z538,Z538⟩,⟨(R u96 Z1582 96),Z5108,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2443,(R Z5750 u103 103),Z2443,Z2443⟩,⟨(R Z3179 u64 64),(R Z7476 u80 80),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u90 Z905 90),Z4500,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1818,Z5249,Z1818,Z1818⟩,⟨Z2665,Z5865,Z2665,Z2665⟩,⟨Z3420,(R (R (R Z7765 u64 64) u94 94) u110 110),Z3420,Z3420⟩⟩,⟨⟨(R u70 Z1108 70),Z4724,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2052,Z5482,Z2052,Z2052⟩,⟨(R u53 Z2759 53),(R Z7015 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z188 1),Z3877,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1365,(R Z5028 u15 15),Z1365,Z1365⟩,⟨Z2273,Z5677,Z2273,Z2273⟩,⟨(R u57 Z3010 57),Z7275,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4183,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1637 96),(R Z5143 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2472,Z5811,Z2472,Z2472⟩,⟨Z3256,Z7575,Z3256,Z3256⟩⟩,⟨⟨Z966,Z4596,Z966,Z966⟩,⟨(R u68 Z1859 68),Z5282,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2693,Z6212,Z2693,Z2693⟩,⟨Z3495,(R Z7822 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z1155,(R Z4918 u15 15),Z1155,Z1155⟩,⟨Z2083,Z5501,Z2083,Z2083⟩,⟨(R u53 Z2807 53),(R Z7042 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1203 u32 32),(R Z4959 u15 15),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2189,(R Z5536 u103 103),Z2189,Z2189⟩,⟨Z2878,(R Z7112 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z351 4),(R Z4052 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1418 u26 26),(R Z5048 u15 15),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2342 u110 110),Z5702,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3073 u64 64),(R (R Z7422 u64 64) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z749,Z4336,Z749,Z749⟩,⟨(R Z1734 u42 42),Z5178,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2560,Z5835,Z2560,Z2560⟩,⟨(R u96 Z3306 96),(R Z7642 u64 64),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨(R u68 Z1010 68),Z4653,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u70 Z1954 70),Z5424,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u53 Z2724 53),(R (R Z6565 u64 64) u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3577,(R Z7848 u64 64),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3806,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z1228 96),(R Z4977 u15 15),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2221,Z5567,Z2221,Z2221⟩,⟨Z2910,(R Z7155 u74 74),Z2910,Z2910⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z4104 u15 15),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R Z1472 u13 13),Z5090,(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨Z2413,(R Z5731 u103 103),Z2413,Z2413⟩,⟨(R Z3104 u122 122),(R (R (R Z7452 u64 64) u80 80) u94 94),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u65 Z854 65),Z4401,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,Z5220,Z1787,Z1787⟩,⟨Z2635,Z5852,Z2635,Z2635⟩,⟨Z3355,(R Z7719 u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u117 Z1067 117),Z4696,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,(R Z5456 u103 103),Z2030,Z2030⟩,⟨(R u117 Z2745 117),(R Z6943 u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3858,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R Z5007 u15 15) u103 103),(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨Z2247,Z5586,Z2247,Z2247⟩,⟨(R u121 Z2942 121),(R Z7200 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z544,Z4160,Z544,Z544⟩,⟨(R u96 Z1586 96),(R Z5127 u103 103),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2451 u103 103),Z5792,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3183,(R (R Z7482 u64 64) u80 80),Z3183,Z3183⟩⟩,⟨⟨Z926,Z4512,Z926,Z926⟩,⟨(R u4 Z1828 4),Z5254,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2671,Z5870,Z2671,Z2671⟩,⟨Z3427,(R Z7783 u110 110),Z3427,Z3427⟩⟩,⟨⟨(R u70 Z1121 70),Z4732,(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨Z2068,Z5487,Z2068,Z2068⟩,⟨(R u53 Z2763 53),Z7024,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u70 (R (R Z277 u66 66) u69 69) 70),Z3881,(R u70 (R (R Z277 u66 66) u69 69) 70),(R u70 (R (R Z277 u66 66) u69 69) 70)⟩,⟨Z1375,(R Z5032 u15 15),Z1375,Z1375⟩,⟨(R u106 Z2279 106),Z5683,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z3014 57),Z7280,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),Z4200,(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5147 u103 103),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2485,Z5815,Z2485,Z2485⟩,⟨Z3260,(R (R Z7596 u64 64) u94 94),Z3260,Z3260⟩⟩,⟨⟨Z970,Z4604,Z970,Z970⟩,⟨(R u68 Z1864 68),Z5290,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2699,(R Z6303 u80 80),Z2699,Z2699⟩,⟨Z3503,(R (R Z7829 u64 64) u110 110),Z3503,Z3503⟩⟩,⟨⟨Z1161,(R Z4923 u15 15),Z1161,Z1161⟩,⟨(R u57 Z2102 57),Z5505,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2817 53),(R (R Z7052 u64 64) u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1212,(R Z4963 u15 15),Z1212,Z1212⟩,⟨Z2196,(R Z5540 u103 103),Z2196,Z2196⟩,⟨Z2891,(R (R Z7117 u64 64) u74 74),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z366 68),(R Z4065 u15 15),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u90 Z1422 90),(R Z5052 u15 15),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2362,Z5706,Z2362,Z2362⟩,⟨(R Z3077 u64 64),(R (R Z7430 u80 80) u110 110),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4352,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u106 Z1746 106),Z5182,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2583,Z5839,Z2583,Z2583⟩,⟨(R u96 Z3310 96),(R Z7672 u64 64),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨(R u68 Z1016 68),Z4665,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u70 Z1966 70),Z5429,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u53 Z2729 53),Z6661,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3826,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z4994 u15 15),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2225,Z5571,Z2225,Z2225⟩,⟨(R u57 Z2917 57),(R Z7160 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z503,(R Z4115 u15 15),Z503,Z503⟩,⟨(R (R (R Z1526 u14 14) u26 26) u32 32),Z5095,(R (R (R Z1526 u14 14) u26 26) u32 32),(R (R (R Z1526 u14 14) u26 26) u32 32)⟩,⟨Z2428,(R Z5737 u103 103),Z2428,Z2428⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7462 u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z887,Z4416,Z887,Z887⟩,⟨Z1791,Z5227,Z1791,Z1791⟩,⟨Z2648,Z5857,Z2648,Z2648⟩,⟨Z3385,(R (R Z7753 u64 64) u94 94),Z3385,Z3385⟩⟩,⟨⟨Z1081,Z4704,Z1081,Z1081⟩,⟨Z2034,(R Z5460 u103 103),Z2034,Z2034⟩,⟨(R u117 Z2751 117),Z6962,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3862,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1343,(R (R Z5011 u15 15) u103 103),Z1343,Z1343⟩,⟨Z2261,(R Z5659 u103 103),Z2261,Z2261⟩,⟨(R u57 Z2947 57),Z7235,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4167,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1590,Z5132,Z1590,Z1590⟩,⟨Z2456,Z5798,Z2456,Z2456⟩,⟨(R (R (R Z3209 u94 94) u110 110) u122 122),(R (R Z7487 u64 64) u80 80),(R (R (R Z3209 u94 94) u110 110) u122 122),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩⟩,⟨⟨Z941,(R Z4532 u103 103),Z941,Z941⟩,⟨(R u4 Z1836 4),(R Z5260 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2677,(R Z6061 u94 94),Z2677,Z2677⟩,⟨Z3470,(R (R Z7793 u64 64) u110 110),Z3470,Z3470⟩⟩,⟨⟨Z1132,(R Z4909 u15 15),Z1132,Z1132⟩,⟨Z2073,Z5492,Z2073,Z2073⟩,⟨(R u117 Z2783 117),(R Z7030 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3692⟩⟩,⟨⟨⟨(R Z303 u15 15),Z3885,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1381,(R Z5036 u15 15),Z1381,Z1381⟩,⟨(R u106 Z2284 106),Z5687,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3028 121),(R Z7286 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),Z4224,(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R u96 (R Z1657 u80 80) 96),Z5163,(R u96 (R Z1657 u80 80) 96),(R u96 (R Z1657 u80 80) 96)⟩,⟨(R (R Z2502 u80 80) u110 110),Z5820,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3292,(R Z7604 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u4 Z980 4),Z4612,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z5295,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2706,(R Z6361 u94 94),Z2706,Z2706⟩,⟨Z3534,Z7834,Z3534,Z3534⟩⟩,⟨⟨Z1172,(R Z4929 u15 15),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5521 u103 103),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2821 53),(R (R Z7080 u74 74) u80 80),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3792,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1217 96),(R (R Z4968 u15 15) u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2207,Z5556,Z2207,Z2207⟩,⟨Z2902,(R (R Z7135 u74 74) u94 94),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4080 u15 15) u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R Z5056 u15 15),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨Z2401,(R Z5721 u103 103),Z2401,Z2401⟩,⟨Z3095,(R Z7438 u80 80),Z3095,Z3095⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4368,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u106 Z1755 106),Z5188,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2607 u122 122),Z5843,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3325,(R (R Z7684 u64 64) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u53 Z1038 53),Z4676,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1982,Z5446,Z1982,Z1982⟩,⟨(R u53 Z2736 53),(R Z6895 u74 74),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3830,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u121 Z1274 121),(R Z4998 u15 15),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2235,Z5577,Z2235,Z2235⟩,⟨(R u57 Z2922 57),(R (R (R Z7169 u64 64) u74 74) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4124,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1568,Z5099,Z1568,Z1568⟩,⟨Z2434,(R Z5745 u103 103),Z2434,Z2434⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7471 u80 80),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u90 Z895 90),Z4484,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1814 u103 103),Z5231,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2660,Z5861,Z2660,Z2660⟩,⟨Z3413,(R (R Z7758 u64 64) u94 94),Z3413,Z3413⟩⟩,⟨⟨(R Z1099 u6 6),Z4713,(R Z1099 u6 6),(R Z1099 u6 6)⟩,⟨Z2039,Z5475,Z2039,Z2039⟩,⟨(R u53 Z2755 53),(R Z6981 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3873,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1353,(R Z5024 u15 15),Z1353,Z1353⟩,⟨(R u106 Z2269 106),Z5673,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z3000 57),(R Z7248 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4173,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1597,Z5137,Z1597,Z1597⟩,⟨Z2463,Z5803,Z2463,Z2463⟩,⟨(R Z3234 u64 64),(R (R Z7530 u64 64) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z956,(R Z4544 u103 103),Z956,Z956⟩,⟨(R u68 Z1851 68),(R Z5265 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2684,(R Z6148 u74 74),Z2684,Z2684⟩,⟨Z3488,(R (R Z7814 u64 64) u110 110),Z3488,Z3488⟩⟩,⟨⟨Z1141,(R Z4914 u15 15),Z1141,Z1141⟩,⟨(R Z2079 u103 103),Z5496,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u117 Z2787 117),(R Z7035 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3722⟩⟩,⟨⟨⟨(R Z328 u69 69),Z3906,(R Z328 u69 69),(R Z328 u69 69)⟩,⟨Z1389,(R Z5040 u15 15),Z1389,Z1389⟩,⟨Z2295,Z5692,Z2295,Z2295⟩,⟨(R u121 Z3038 121),(R Z7399 u80 80),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z4236,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R u1 Z1668 1),Z5169,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5825,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u96 Z3297 96),Z7620,(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u4 Z987 4),Z4628,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5302,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨Z2713,(R Z6533 u94 94),Z2713,Z2713⟩,⟨Z3540,(R Z7838 u110 110),Z3540,Z3540⟩⟩,⟨⟨Z1179,(R Z4934 u15 15),Z1179,Z1179⟩,⟨(R u121 Z2126 121),Z5526,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2836 117),(R Z7096 u74 74),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1189,(R (R Z4955 u15 15) u103 103),Z1189,Z1189⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z5531,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨Z2865,(R Z7109 u74 74),Z2865,Z2865⟩⟩,⟨⟨(R u4 Z339 4),Z3958,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1403,(R Z5045 u15 15),Z1403,Z1403⟩,⟨(R Z2321 u13 13),Z5697,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3052,(R Z7417 u80 80),Z3052,Z3052⟩⟩,⟨⟨(R u77 Z746 77),Z4316,(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u65 Z1703 65),Z5175,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5832,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R u96 Z3303 96),(R Z7631 u64 64),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R u68 Z1004 68),Z4644,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1947 u6 6),Z5311,(R Z1947 u6 6),(R Z1947 u6 6)⟩,⟨Z2718,(R (R Z6553 u94 94) u110 110),Z2718,Z2718⟩,⟨Z3550,(R Z7844 u110 110),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3801,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u96 Z1223 96),(R Z4974 u15 15),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2214,Z5564,Z2214,Z2214⟩,⟨Z2907,(R Z7150 u74 74),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z427 65),(R Z4096 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1469,Z5067,Z1469,Z1469⟩,⟨Z2407,(R Z5728 u103 103),Z2407,Z2407⟩,⟨(R Z3100 u122 122),(R (R (R Z7449 u80 80) u94 94) u110 110),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u65 Z845 65),Z4393,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1776,Z5215,Z1776,Z1776⟩,⟨Z2623,Z5849,Z2623,Z2623⟩,⟨Z3351,Z7712,Z3351,Z3351⟩⟩,⟨⟨(R u117 Z1058 117),Z4688,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1998,Z5451,Z1998,Z1998⟩,⟨(R u117 Z2741 117),(R Z6916 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3840,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u90 Z1316 90),(R (R Z5004 u15 15) u103 103),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2240,Z5582,Z2240,Z2240⟩,⟨(R u121 Z2937 121),(R Z7191 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z540,(R Z4148 u103 103),Z540,Z540⟩,⟨(R u96 Z1583 96),Z5109,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2446,(R Z5751 u103 103),Z2446,Z2446⟩,⟨(R Z3180 u64 64),(R Z7477 u80 80),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u90 Z908 90),Z4504,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u4 Z1822 4),Z5250,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,Z5866,Z2666,Z2666⟩,⟨Z3422,(R (R Z7767 u64 64) u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u70 Z1114 70),Z4728,(R u70 Z1114 70),(R u70 Z1114 70)⟩,⟨Z2053,Z5484,Z2053,Z2053⟩,⟨(R u53 Z2760 53),(R Z7018 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3679⟩⟩,⟨⟨⟨(R u78 (R u70 Z268 70) 78),Z3878,(R u78 (R u70 Z268 70) 78),(R u78 (R u70 Z268 70) 78)⟩,⟨Z1367,(R Z5029 u15 15),Z1367,Z1367⟩,⟨Z2274,Z5678,Z2274,Z2274⟩,⟨(R u57 Z3011 57),Z7276,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4184,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1639 96),(R Z5144 u103 103),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2475 u64 64),Z5812,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3257,(R Z7577 u64 64),Z3257,Z3257⟩⟩,⟨⟨Z967,Z4597,Z967,Z967⟩,⟨(R u68 Z1860 68),Z5285,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2694,(R Z6232 u64 64),Z2694,Z2694⟩,⟨Z3498,Z7824,Z3498,Z3498⟩⟩,⟨⟨Z1156,(R Z4919 u15 15),Z1156,Z1156⟩,⟨(R u57 Z2095 57),Z5502,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2808 53),(R Z7047 u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1205,(R Z4960 u15 15),Z1205,Z1205⟩,⟨Z2191,(R Z5537 u103 103),Z2191,Z2191⟩,⟨(R Z2880 u64 64),(R (R Z7114 u74 74) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4056 u15 15),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1419 u32 32),(R Z5049 u15 15),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2350,Z5703,Z2350,Z2350⟩,⟨(R Z3074 u64 64),(R (R Z7424 u80 80) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z751,Z4340,Z751,Z751⟩,⟨Z1735,Z5179,Z1735,Z1735⟩,⟨Z2576,Z5836,Z2576,Z2576⟩,⟨Z3307,(R (R Z7651 u64 64) u94 94),Z3307,Z3307⟩⟩,⟨⟨(R u68 Z1012 68),Z4656,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u70 Z1957 70),Z5425,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u53 Z2725 53),(R (R Z6568 u64 64) u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3579,(R (R Z7850 u64 64) u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3808,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1231,(R Z4978 u15 15),Z1231,Z1231⟩,⟨Z2222,Z5568,Z2222,Z2222⟩,⟨Z2911,(R Z7156 u74 74),Z2911,Z2911⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4108 u15 15),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1473 u13 13),(R Z5091 u103 103),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2415,(R Z5734 u103 103),Z2415,Z2415⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7455 u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z859,Z4403,Z859,Z859⟩,⟨Z1788,Z5223,Z1788,Z1788⟩,⟨Z2639,Z5853,Z2639,Z2639⟩,⟨Z3357,(R Z7722 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z1070 u69 69),Z4697,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2031,(R Z5457 u103 103),Z2031,Z2031⟩,⟨(R u117 Z2747 117),(R Z6944 u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3859,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5008 u15 15) u103 103),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2248,(R Z5654 u103 103),Z2248,Z2248⟩,⟨(R u121 Z2943 121),(R (R Z7201 u64 64) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z545,Z4161,Z545,Z545⟩,⟨(R u96 Z1587 96),Z5129,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R Z2452 u103 103),Z5793,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨(R (R Z3205 u110 110) u122 122),(R (R Z7484 u80 80) u110 110),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨Z935,(R Z4520 u103 103),Z935,Z935⟩,⟨(R u4 Z1831 4),Z5255,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2673,Z5871,Z2673,Z2673⟩,⟨Z3428,Z7784,Z3428,Z3428⟩⟩,⟨⟨(R Z1124 u94 94),(R Z4904 u15 15),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2070,Z5488,Z2070,Z2070⟩,⟨(R u117 Z2780 117),Z7025,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3684⟩⟩,⟨⟨⟨Z281,Z3882,Z281,Z281⟩,⟨Z1376,(R Z5033 u15 15),Z1376,Z1376⟩,⟨(R u106 Z2280 106),Z5684,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3015 57),Z7281,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 (R u77 Z626 77) 78),Z4208,(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5159,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2486,Z5816,Z2486,Z2486⟩,⟨Z3261,Z7598,Z3261,Z3261⟩⟩,⟨⟨(R u4 Z973 4),Z4608,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z5291,Z1871,Z1871⟩,⟨Z2703,(R (R Z6309 u80 80) u94 94),Z2703,Z2703⟩,⟨Z3505,Z7830,Z3505,Z3505⟩⟩,⟨⟨Z1162,(R Z4925 u15 15),Z1162,Z1162⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5506,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2818 53),(R (R Z7070 u74 74) u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z1213 96),(R Z4964 u15 15),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2198,(R Z5541 u103 103),Z2198,Z2198⟩,⟨Z2895,(R Z7122 u74 74),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z367 68),(R Z4067 u15 15),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u90 Z1423 90),(R Z5053 u15 15),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2370 u14 14) u42 42),Z5707,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R Z3078 u64 64),(R Z7431 u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4356,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u106 Z1749 106),Z5183,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2585,Z5840,Z2585,Z2585⟩,⟨Z3311,Z7675,Z3311,Z3311⟩⟩,⟨⟨Z1023,Z4668,Z1023,Z1023⟩,⟨(R u70 Z1969 70),Z5430,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u53 Z2731 53),(R (R Z6697 u64 64) u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3827,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4995 u15 15),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2228,Z5572,Z2228,Z2228⟩,⟨(R u57 Z2918 57),(R Z7161 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4116 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1553,Z5096,Z1553,Z1553⟩,⟨Z2430,(R Z5741 u103 103),Z2430,Z2430⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7466 u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z888 u26 26),Z4420,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1799,Z5228,Z1799,Z1799⟩,⟨Z2649,Z5858,Z2649,Z2649⟩,⟨Z3386,(R Z7754 u94 94),Z3386,Z3386⟩⟩,⟨⟨Z1087,Z4705,Z1087,Z1087⟩,⟨Z2035,(R Z5461 u103 103),Z2035,Z2035⟩,⟨(R u117 Z2752 117),Z6968,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3863,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1346,(R Z5021 u15 15),Z1346,Z1346⟩,⟨(R Z2264 u42 42),(R Z5660 u103 103),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2948 57),(R Z7237 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4168,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1592,Z5134,Z1592,Z1592⟩,⟨Z2458,Z5799,Z2458,Z2458⟩,⟨Z3211,(R (R Z7488 u64 64) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z942,(R Z4533 u103 103),Z942,Z942⟩,⟨(R u4 Z1837 4),(R Z5261 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2680,(R Z6098 u64 64),Z2680,Z2680⟩,⟨Z3471,(R Z7795 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z1134,(R (R Z4910 u15 15) u103 103),Z1134,Z1134⟩,⟨Z2076,Z5493,Z2076,Z2076⟩,⟨(R u117 Z2784 117),(R Z7031 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3696⟩⟩,⟨⟨⟨Z304,Z3886,Z304,Z304⟩,⟨Z1384,(R Z5037 u15 15),Z1384,Z1384⟩,⟨Z2285,Z5689,Z2285,Z2285⟩,⟨(R u121 Z3029 121),(R (R Z7289 u64 64) u110 110),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),Z4228,(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨(R u96 (R (R Z1658 u80 80) u94 94) 96),Z5165,(R u96 (R (R Z1658 u80 80) u94 94) 96),(R u96 (R (R Z1658 u80 80) u94 94) 96)⟩,⟨(R (R Z2503 u80 80) u110 110),Z5821,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨(R u96 Z3294 96),Z7616,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u4 Z982 4),Z4616,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1903 117),Z5296,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2707,(R Z6409 u94 94),Z2707,Z2707⟩,⟨Z3536,Z7835,Z3536,Z3536⟩⟩,⟨⟨Z1176,(R Z4930 u15 15),Z1176,Z1176⟩,⟨(R u121 Z2121 121),Z5523,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2822 53),(R (R (R Z7081 u64 64) u74 74) u80 80),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3794,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1218,(R Z4970 u15 15),Z1218,Z1218⟩,⟨Z2208,Z5559,Z2208,Z2208⟩,⟨Z2903,(R (R (R Z7136 u64 64) u74 74) u94 94),Z2903,Z2903⟩⟩,⟨⟨Z387,(R Z4085 u15 15),Z387,Z387⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5059,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2402,(R Z5722 u103 103),Z2402,Z2402⟩,⟨Z3096,(R Z7441 u80 80),Z3096,Z3096⟩⟩,⟨⟨Z811,Z4376,Z811,Z811⟩,⟨(R Z1761 u66 66),Z5189,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2608 u122 122),Z5844,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3331,(R Z7686 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u53 Z1041 53),Z4677,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1984,Z5447,Z1984,Z1984⟩,⟨(R u117 Z2737 117),(R Z6898 u74 74),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3833,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u121 Z1276 121),(R Z4999 u15 15),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2236,Z5578,Z2236,Z2236⟩,⟨(R u57 Z2926 57),(R Z7170 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z523,Z4136,Z523,Z523⟩,⟨Z1571,Z5100,Z1571,Z1571⟩,⟨Z2437,(R Z5747 u103 103),Z2437,Z2437⟩,⟨Z3158,(R Z7472 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z897,Z4488,Z897,Z897⟩,⟨Z1815,Z5232,Z1815,Z1815⟩,⟨Z2661,Z5862,Z2661,Z2661⟩,⟨Z3415,(R (R Z7759 u94 94) u110 110),Z3415,Z3415⟩⟩,⟨⟨(R Z1101 u6 6),Z4715,(R Z1101 u6 6),(R Z1101 u6 6)⟩,⟨Z2044,Z5476,Z2044,Z2044⟩,⟨(R u53 Z2756 53),(R Z6991 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3874,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1358,(R Z5025 u15 15),Z1358,Z1358⟩,⟨(R u106 Z2270 106),Z5674,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z3001 57),(R (R Z7256 u64 64) u94 94),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4176,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1598,(R Z5139 u103 103),Z1598,Z1598⟩,⟨Z2465,Z5804,Z2465,Z2465⟩,⟨(R Z3235 u64 64),(R Z7538 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z958,(R Z4548 u103 103),Z958,Z958⟩,⟨(R u68 Z1853 68),(R Z5266 u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2689,(R Z6164 u74 74),Z2689,Z2689⟩,⟨Z3489,Z7818,Z3489,Z3489⟩⟩,⟨⟨Z1143,(R Z4915 u15 15),Z1143,Z1143⟩,⟨(R Z2080 u103 103),Z5497,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u117 Z2788 117),(R Z7036 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z329 u69 69) u103 103),Z3914,(R (R Z329 u69 69) u103 103),(R (R Z329 u69 69) u103 103)⟩,⟨Z1390,(R Z5041 u15 15),Z1390,Z1390⟩,⟨Z2316,Z5693,Z2316,Z2316⟩,⟨(R u121 Z3039 121),(R Z7405 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u77 Z742 77),Z4240,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R u65 Z1689 65),Z5170,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5826,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3298,Z7621,Z3298,Z3298⟩⟩,⟨⟨(R u4 Z989 4),Z4629,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,Z5303,Z1924,Z1924⟩,⟨Z2714,(R Z6537 u94 94),Z2714,Z2714⟩,⟨Z3543,(R (R Z7839 u64 64) u110 110),Z3543,Z3543⟩⟩,⟨⟨Z1180,(R Z4935 u15 15),Z1180,Z1180⟩,⟨(R u121 Z2128 121),Z5527,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2843 117),(R Z7101 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32990 ok32990)
