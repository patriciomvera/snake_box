import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s35683 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17249050873) (lf 90117) (lf 90117)) (node (lf 33538124898341) (lf 1135007170716205110) (lf 33538124898341) (lf 33538124898341)) (node (lf 5973286981) (lf 1144046255204073524) (lf 5973286981) (lf 5973286981)) (node (lf 123709890896033) (lf 8117360113933724549152) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10403045515) (lf 3178801) (lf 10403045515) (lf 10403045515)) (node (lf 11215841098488869093392) (lf 123156980039726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 13624729743) (lf 846761398985261082) (lf 13624729743) (lf 13624729743)) (node (lf 909411) (lf 1153049059096592422) (lf 909411) (lf 909411))) (node (node (lf 5972959257) (lf 3277149) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 138553901154406) (lf 1515577) (lf 1515577)) (node (lf 52232641372183) (lf 7010609501709550452748) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507191877809) (lf 1153035866970128452) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 94569275629730) (lf 12482723847) (lf 94569275629730) (lf 94569275629730)) (node (lf 105015911309487) (lf 8043600166933097791534) (lf 105015911309487) (lf 105015911309487)) (node (lf 9224371956933029675210) (lf 1153011674626949142) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 13872496542763149099064))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 1135019264605519879) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 9150566945342316298294) (lf 1663051) (lf 1663051)) (node (lf 15637979301) (lf 1153029267484344352) (lf 15637979301) (lf 15637979301))) (node (node (lf 918828891648401546) (lf 3326265) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8855234388183685070992) (lf 17046683700) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12396644407632368042000) (lf 140748629237798) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056363) (lf 8191345257408394657840) (lf 2056363) (lf 2056363))) (node (node (lf 12684894363) (lf 3391851) (lf 12684894363) (lf 12684894363)) (node (lf 1531963) (lf 819749693805723692) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 6493929531958414721038) (lf 118211661586583) (lf 118211661586583)) (node (lf 974965) (lf 8191345279398627213400) (lf 974965) (lf 974965))) (node (node (lf 127005875298467) (lf 15436144742) (lf 127005875298467) (lf 127005875298467)) (node (lf 17248526521) (lf 8486466139891008454702) (lf 17248526521) (lf 17248526521)) (node (lf 14832853197) (lf 8191183113528157863958) (lf 14832853197) (lf 14832853197)) (lf 1007707))) (node (node (node (lf 335879) (lf 3260687) (lf 335879) (lf 335879)) (node (lf 26941189349391) (lf 1135026961925505114) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 8855446063959214129210) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365787996326) (lf 8117396144929766834212) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 5435957261) (lf 3227973) (lf 5435957261) (lf 5435957261)) (node (lf 11363716797751741530148) (lf 131953878499386) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 132506252353737) (lf 140750105632828) (lf 132506252353737) (lf 132506252353737)) (node (lf 1941677) (lf 1153042463234687032) (lf 1941677) (lf 1941677))) (node (node (lf 990895282853200012) (lf 3408249) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 9224227824150620029082) (lf 8855274919476792344620) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12691792317210438467608) (lf 1153012773601722382) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 137455463973042)) (node (node (lf 7046832169) (lf 963864887317676076) (lf 7046832169) (lf 7046832169)) (node (lf 13356277955) (lf 9372062977818008420398) (lf 13356277955) (lf 13356277955)) (node (lf 17114603743) (lf 8191291199919214952470) (lf 17114603743) (lf 17114603743)) (lf 1153060609606910172))) (node (node (node (lf 1384593) (lf 3277089) (lf 1384593) (lf 1384593)) (node (lf 131403519221903) (lf 102266124582956) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132676) (lf 9372081016405773746266) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789404873) (lf 7674674288259443916838) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5570224147) (lf 3424599) (lf 5570224147) (lf 5570224147)) (node (lf 135802505339063) (lf 136353804124246) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810643) (lf 1153003977374351372) (lf 1810643) (lf 1810643)) (node (lf 1958119) (lf 1153043563014766652) (lf 1958119) (lf 1958119))) (node (node (lf 11476967587) (lf 3441023) (lf 11476967587) (lf 11476967587)) (node (lf 1548461) (lf 8855446056262632734764) (lf 1548461) (lf 1548461)) (node (lf 52233044189211) (lf 1153040261392826382) (lf 52233044189211) (lf 52233044189211)) (lf 16712130791)) (node (node (lf 3154468899) (lf 1080959575597105159) (lf 3154468899) (lf 3154468899)) (node (lf 12027736542807803314182) (lf 1080976068271767604) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 53332287299617) (lf 1153024869035114522) (lf 53332287299617) (lf 53332287299617)) (lf 141304358756543)))) (node (node (node (node (lf 286727) (lf 17249018097) (lf 286727) (lf 286727)) (node (lf 33538393350157) (lf 1008908580172857402) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047159881) (lf 7896044233139708969014) (lf 7047159881) (lf 7047159881)) (node (lf 141302345375905) (lf 1153022670414479392) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13624369291) (lf 3309873) (lf 13624369291) (lf 13624369291)) (node (lf 97318524526737) (lf 138550143057966) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040845455) (lf 828750299010629664) (lf 16040845455) (lf 16040845455)) (node (lf 811051) (lf 8560118009296671146032) (lf 811051) (lf 811051))) (node (node (lf 50031738707979) (lf 3408225) (lf 50031738707979) (lf 50031738707979)) (node (lf 66524279136281) (lf 139654083887216) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038939215151126) (lf 8191237151226128269324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419347153) (lf 1153049061109858372) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 56628003266595) (lf 13691314252) (lf 56628003266595) (lf 56628003266595)) (node (lf 1144019321196298414) (lf 9371765740242601426990) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9224371956382669815962) (lf 8117315072439892623382) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 136905775325369))) (node (node (node (lf 565253) (lf 3260681) (lf 565253) (lf 565253)) (node (lf 103915460010125) (lf 1008923973335646294) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679563) (lf 9298239977124063477814) (lf 1679563) (lf 1679563)) (node (lf 15570862244) (lf 8191291205416773091360) (lf 15570862244) (lf 15570862244))) (node (node (lf 1215997189231337478) (lf 3473723) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 3557187619) (lf 119858981978166) (lf 3557187619) (lf 3557187619)) (node (lf 14027432137) (lf 846777891659677752) (lf 14027432137) (lf 14027432137)) (node (lf 8389533805) (lf 8191201146618365050936) (lf 8389533805) (lf 8389533805))) (node (node (lf 1810587) (lf 3408241) (lf 1810587) (lf 1810587)) (node (lf 34638576050203) (lf 981879282806980652) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798002144061571270) (lf 8559964868217642598414) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974947) (lf 8560289170271767347292) (lf 974947) (lf 974947))) (node (node (lf 8486322021408760414342) (lf 16644104312) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12416589985) (lf 8486484154289517969454) (lf 12416589985) (lf 12416589985)) (node (lf 1810637) (lf 8191201127926667378710) (lf 1810637) (lf 1810637)) (lf 2056411))) (node (node (node (lf 335877) (lf 3211543) (lf 335877) (lf 335877)) (node (lf 34637770711055) (lf 1135030260460388448) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947140) (lf 9298276008120105762874) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 1153029267752779812) (lf 1908841) (lf 1908841))) (node (node (lf 9731956877) (lf 3162439) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796951) (lf 117661435084876) (lf 31339772796951) (lf 31339772796951)) (node (lf 6107619411) (lf 140754334449752) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 8560145037491505184828) (lf 1957999) (lf 1957999))) (node (node (lf 158336117121048) (lf 3187075) (lf 158336117121048) (lf 158336117121048)) (node (lf 1548349) (lf 8855355984270085161004) (lf 1548349) (lf 1548349)) (node (lf 15101272279) (lf 1153022669206519822) (lf 15101272279) (lf 15101272279)) (lf 2023543)) (node (node (lf 12416524455) (lf 1035922479140667399) (lf 12416524455) (lf 12416524455)) (node (lf 11953832472922519257092) (lf 1008906378532012084) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 17114587351) (lf 8191345243114743496726) (lf 17114587351) (lf 17114587351)) (lf 1139548160517701820))) (node (node (node (lf 1138699) (lf 3227941) (lf 1138699) (lf 1138699)) (node (lf 105015105872015) (lf 123156845821996) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854107422429315212) (lf 138001326563388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175145161) (lf 1153024869840420902) (lf 16175145161) (lf 16175145161))) (node (node (lf 47832447000599) (lf 3211609) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642841255) (lf 126458467762266) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777861) (lf 8117288045344570212364) (lf 1777861) (lf 1777861)) (node (lf 1958063) (lf 7969930293024530235454) (lf 1958063) (lf 1958063))) (node (node (lf 12013887651) (lf 9060122629) (lf 12013887651) (lf 12013887651)) (node (lf 1564735) (lf 9298276000423524368428) (lf 1564735) (lf 1564735)) (node (lf 52232909905995) (lf 1153049057485979662) (lf 52232909905995) (lf 52232909905995)) (lf 17114783959)) (node (node (lf 3959775243) (lf 112155286732805) (lf 3959775243) (lf 3959775243)) (node (lf 127008023060679) (lf 1008923970718318644) (lf 127008023060679) (lf 127008023060679)) (node (lf 12986944728738332016672) (lf 1153040262198132762) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 9445881521099734106302)))) (node (node (node (node (lf 548875) (lf 3162371) (lf 548875) (lf 548875)) (node (lf 90673421184014633310388236) (lf 981896878013235276) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638012103) (lf 9297996782744185028662) (lf 15638012103) (lf 15638012103)) (node (lf 9445746397716005126304) (lf 8117414157129253093408) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9887797105876965343236) (lf 3408183) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174686383) (lf 13690830900) (lf 16174686383) (lf 16174686383)) (node (lf 1071978771065159822) (lf 990879885596262432) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1958125) (lf 1153024870511509552) (lf 1958125) (lf 1958125))) (node (node (lf 1270064576834265098) (lf 3514795) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 94300641405253634983526424) (lf 783720896652492844) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610110882003) (lf 1153035863212032012) (lf 122610110882003) (lf 122610110882003)) (node (lf 132506789224625) (lf 1153042464174211142) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 88859811120682653817520134) (lf 14630469637) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819308721) (lf 9150422825756193669166) (lf 12819308721) (lf 12819308721)) (node (lf 68725718605901) (lf 6936768487716607623190) (lf 68725718605901) (lf 68725718605901)) (lf 136904835801273))) (node (node (node (lf 319495) (lf 3195149) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 1117010364392734806) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663171) (lf 8043744288718243676218) (lf 1663171) (lf 1663171)) (node (lf 108203214782563847118798918) (lf 1153040262600785952) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 783705509597364358) (lf 3244349) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550824099) (lf 136351656640566) (lf 12550824099) (lf 12550824099)) (node (lf 15101206729) (lf 882808887701962812) (lf 15101206729) (lf 15101206729)) (node (lf 8389500973) (lf 8191210153817619808312) (lf 8389500973) (lf 8389500973))) (node (node (lf 1548449) (lf 3539313) (lf 1548449) (lf 1548449)) (node (lf 94905178124558541550600218) (lf 1116987273641361452) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002144061472918) (lf 6789122473134578204686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 811059)) (node (node (lf 2751782949) (lf 17046683653) (lf 2751782949) (lf 2751782949)) (node (lf 855787295642878112) (lf 9298167915131978907694) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 53332690034775) (lf 8191210135125922136086) (lf 53332690034775) (lf 53332690034775)) (lf 68727329366077))) (node (node (node (lf 598033) (lf 3326231) (lf 598033) (lf 598033)) (node (lf 91277957943849737030778894) (lf 1144046255204073479) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939107644646129676) (lf 8855473100950141190230) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642313) (lf 8191345250811324891172) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10805715085) (lf 3342663) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 131955086458956) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761491) (lf 140754334580840) (lf 1761491) (lf 1761491)) (node (lf 8523735143) (lf 7969930291925018607676) (lf 8523735143) (lf 8523735143))) (node (node (lf 1319057) (lf 3416479) (lf 1319057) (lf 1319057)) (node (lf 68723570810925) (lf 8486466138791496826924) (lf 68723570810925) (lf 68723570810925)) (node (lf 136903762043081) (lf 1153024868229808142) (lf 136903762043081) (lf 136903762043081)) (lf 8121147447)) (node (node (lf 15637749925) (lf 1135001672419213317) (lf 15637749925) (lf 15637749925)) (node (lf 13758931139) (lf 1008908577555300404) (lf 13758931139) (lf 13758931139)) (node (lf 53332690051153) (lf 1153049058022850582) (lf 53332690051153) (lf 53332690051153)) (lf 14093884496544902529086))) (node (node (node (lf 5033271307) (lf 3227943) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959783715651726) (lf 138550008840236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027415695) (lf 140754333827084) (lf 14027415695) (lf 14027415695)) (node (lf 136905372803273) (lf 1153025969352065062) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10256777044238889312262) (lf 3359067) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135802505322647) (lf 139652607492186) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106587207) (lf 7305649320498383061004) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577312605488510992464) (lf 8191327250706466537534) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88253503491431971867082756) (lf 11678048302) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216672815) (lf 918829986595897390) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825608357357961242) (lf 6789122477532624715798) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16577650871)) (node (node (lf 11611234443) (lf 123151745187845) (lf 11611234443) (lf 11611234443)) (node (lf 15503909063) (lf 1008926169741606964) (lf 15503909063) (lf 15503909063)) (node (lf 141302345490653) (lf 1153049058291286042) (lf 141302345490653) (lf 141302345490653)) (lf 17249067261)))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 1080976068271767559) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564335817) (lf 8265105215404137693238) (lf 14564335817) (lf 14564335817)) (node (lf 811075) (lf 7969849211738563002400) (lf 811075) (lf 811075))) (node (node (lf 13758472331) (lf 3211577) (lf 13758472331) (lf 13758472331)) (node (lf 11879686289) (lf 15435874356) (lf 11879686289) (lf 11879686289)) (node (lf 62127843418185) (lf 140754333990944) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056431) (lf 1153030368069730352) (lf 2056431) (lf 2056431))) (node (node (lf 120409073868939) (lf 3457383) (lf 120409073868939) (lf 120409073868939)) (node (lf 16711622839) (lf 8043564137036567134252) (lf 16711622839) (lf 16711622839)) (node (lf 122610110881943) (lf 8191345237617185357836) (lf 122610110881943) (lf 122610110881943)) (node (lf 8892402629997261095088) (lf 1153040265822011472) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 100617059377319) (lf 15033171975) (lf 100617059377319) (lf 100617059377319)) (node (lf 17248542897) (lf 9150503890549486485550) (lf 17248542897) (lf 17248542897)) (node (lf 15101305051) (lf 1153018271696814102) (lf 15101305051) (lf 15101305051)) (lf 1121531562716496056))) (node (node (node (lf 1368199) (lf 3326221) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 1008926172358901850) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698504331) (lf 9298122885732774887482) (lf 14698504331) (lf 14698504331)) (node (lf 128108608413863) (lf 1153049058693939232) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473615) (lf 3350935) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286629) (lf 117660227125306) (lf 33538930286629) (lf 33538930286629)) (node (lf 16174948497) (lf 990895278759051324) (lf 16174948497) (lf 16174948497)) (node (lf 16175177933) (lf 8117540271112959230008) (lf 16175177933) (lf 16175177933))) (node (node (lf 1548429) (lf 3473779) (lf 1548429) (lf 1548429)) (node (lf 105015911276715) (lf 9371765739143089799212) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426882121) (lf 8560009904213916385294) (lf 66526426882121) (lf 66526426882121)) (lf 2023635)) (node (node (lf 3288670245) (lf 94567060111404) (lf 3288670245) (lf 3288670245)) (node (lf 1153025970560958624) (lf 9298194936729743179822) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 123710025195735) (lf 1153029266813255702) (lf 123710025195735) (lf 123710025195735)) (lf 14020088513050675347516))) (node (node (node (lf 79791760605869320014184452) (lf 3277083) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155303) (lf 1144052852877934716) (lf 105015240155303) (lf 105015240155303)) (node (lf 121510062301381) (lf 9298276023513268551766) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712016103) (lf 6789194543922755797030) (lf 16712016103) (lf 16712016103))) (node (node (lf 14027071633) (lf 3211601) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091763) (lf 119861129461846) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134467) (lf 6051207673089068548108) (lf 14430134467) (lf 14430134467)) (node (lf 17114734831) (lf 8191327249606954909756) (lf 17114734831) (lf 17114734831))) (node (node (lf 1335331) (lf 3539325) (lf 1335331) (lf 1335331)) (node (lf 1548475) (lf 8265123224305089069100) (lf 1548475) (lf 1548475)) (node (lf 136904298930377) (lf 1153030365788028942) (lf 136904298930377) (lf 136904298930377)) (lf 7986798679)) (node (node (lf 8560118009301034123428) (lf 963865986829303854) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646789) (lf 963882476215304244) (lf 1646789) (lf 1646789)) (node (lf 53332689952801) (lf 8117360110635189665818) (lf 53332689952801) (lf 53332689952801)) (lf 141304358953183))) (node (node (node (lf 9597722763) (lf 3457325) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688749) (lf 102266258800686) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040845521) (lf 140754333843470) (lf 16040845521) (lf 16040845521)) (node (lf 893027) (lf 1153040263003439142) (lf 893027) (lf 893027))) (node (node (lf 2214797335) (lf 3490139) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925142) (lf 138553498501216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 7674638245168773726220) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312604388730732592) (lf 1153043563148984382) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10773132750418941878276) (lf 12214255621) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 17114325179) (lf 1135002771930906670) (lf 17114325179) (lf 17114325179)) (node (lf 122610379350227) (lf 8191075027137100775446) (lf 122610379350227) (lf 122610379350227)) (lf 13872496543863466164312)) (node (node (lf 12550758563) (lf 138547525812276) (lf 12550758563) (lf 12550758563)) (node (lf 5436416071) (lf 1080987063388209204) (lf 5436416071) (lf 5436416071)) (node (lf 123710025179297) (lf 8117315077937450762272) (lf 123710025179297) (lf 123710025179297)) (lf 141304358904033))))) (node (node (node (node (node (lf 155653) (lf 17249050865) (lf 155653) (lf 155653)) (node (lf 33538124898317) (lf 918836587625283642) (lf 33538124898317) (lf 33538124898317)) (node (lf 7047028805) (lf 1135043453861691444) (lf 7047028805) (lf 7047028805)) (node (lf 141302345441489) (lf 1153018272367902752) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11476787339) (lf 3211569) (lf 11476787339) (lf 11476787339)) (node (lf 91882494582086001678942224) (lf 126455514972206) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14966939791) (lf 140754333941786) (lf 14966939791) (lf 14966939791)) (node (lf 909387) (lf 6936804530807277813808) (lf 909387) (lf 909387))) (node (node (lf 5973155865) (lf 3342685) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813353) (lf 139653412798566) (lf 31339772813353) (lf 31339772813353)) (node (lf 65427317907479) (lf 8191201122429109239820) (lf 65427317907479) (lf 65427317907479)) (node (lf 141303419347177) (lf 8191345268403510935620) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1368103) (lf 12483354682) (lf 1368103) (lf 1368103)) (node (lf 140200551866551) (lf 8264961095818015064110) (lf 140200551866551) (lf 140200551866551)) (node (lf 9224371956933029675162) (lf 6789149499130388987926) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141303956300009))) (node (node (node (lf 106663500660870) (lf 3178761) (lf 106663500660870) (lf 106663500660870)) (node (lf 130304007577765) (lf 1135019265344110668) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107537483) (lf 9371954895824997842998) (lf 6107537483) (lf 6107537483)) (node (lf 15906414757) (lf 1153030366995988512) (lf 15906414757) (lf 15906414757))) (node (node (lf 1171471) (lf 3359035) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 102266795671606) (lf 1466419) (lf 1466419)) (node (lf 12396716465226405969936) (lf 140754334040102) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1663147) (lf 1153042462697816112) (lf 1663147) (lf 1663147))) (node (node (lf 14832378011) (lf 3457387) (lf 14832378011) (lf 14832378011)) (node (lf 34638710399003) (lf 837764092583641132) (lf 34638710399003) (lf 34638710399003)) (node (lf 122609976533143) (lf 7305586271203111387150) (lf 122609976533143) (lf 122609976533143)) (node (lf 958563) (lf 1153042465382170712) (lf 958563) (lf 958563))) (node (node (lf 127005875364007) (lf 16107044869) (lf 127005875364007) (lf 127005875364007)) (node (lf 12685025441) (lf 9298122879135705120814) (lf 12685025441) (lf 12685025441)) (node (lf 16980353243) (lf 8560117995003019984918) (lf 16980353243) (lf 16980353243)) (lf 1007675))) (node (node (node (lf 598023) (lf 3293455) (lf 598023) (lf 598023)) (node (lf 34637904994343) (lf 1144034161180262490) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132727140365) (lf 9298167921729048674362) (lf 51132727140365) (lf 51132727140365)) (node (lf 1071984270166769830) (lf 1153022670682914852) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 3288604689) (lf 3260741) (lf 3288604689) (lf 3288604689)) (node (lf 11363716799950764785700) (lf 136351925076026) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 132506252353681) (lf 140754334220348) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980484301) (lf 1153043562746331192) (lf 16980484301) (lf 16980484301))) (node (node (lf 1318945) (lf 3424633) (lf 1318945) (lf 1318945)) (node (lf 9224227824150619963546) (lf 9150422824656682041388) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12691900407449987498008) (lf 8117360104038119899150) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 8389599349)) (node (node (lf 7046897705) (lf 981879285827190828) (lf 7046897705) (lf 7046897705)) (node (lf 14161600707) (lf 9372080992216517935150) (lf 14161600707) (lf 14161600707)) (node (lf 14967070935) (lf 1153035863883120662) (lf 14967070935) (lf 14967070935)) (lf 1153060609606910140))) (node (node (node (lf 1646737) (lf 3326241) (lf 1646737) (lf 1646737)) (node (lf 105015105904807) (lf 112161729380396) (lf 105015105904807) (lf 105015105904807)) (node (lf 8117504253868195217548) (lf 9372081019704308629600) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835915977) (lf 8117396146029278461990) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3422773267) (lf 3473751) (lf 3422773267) (lf 3422773267)) (node (lf 101717107859607) (lf 138552827412566) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728709) (lf 1153006176397639692) (lf 1728709) (lf 1728709)) (node (lf 16040911023) (lf 1153049060572987452) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013838499) (lf 3473791) (lf 12013838499) (lf 12013838499)) (node (lf 16980091053) (lf 9298167914032467279916) (lf 16980091053) (lf 16980091053)) (node (lf 51133398278219) (lf 8191345238716696985614) (lf 51133398278219) (lf 51133398278219)) (lf 16712130775)) (node (node (lf 3959808043) (lf 1116988374160179246) (lf 3959808043) (lf 3959808043)) (node (lf 98531217821732469624815622) (lf 1135019264605519924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738600517712) (lf 1153025968546758682) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204310257855)))) (node (node (node (node (lf 548871) (lf 17249018081) (lf 548871) (lf 548871)) (node (lf 33538124849165) (lf 1080966172666970119) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 8264979114614571089974) (lf 13490512069) (lf 13490512069)) (node (lf 9445746397716005191888) (lf 7010609512704666730528) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7453250302387237781643) (lf 3391797) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030849709) (lf 139649654702126) (lf 132503030849709) (lf 132503030849709)) (node (lf 1071978771065159878) (lf 846764697520144416) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1007659) (lf 1153022671488221232) (lf 1007659) (lf 1007659))) (node (node (lf 1270046982567772170) (lf 3440993) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 66524279119913) (lf 138555109113976) (lf 66524279119913) (lf 66524279119913)) (node (lf 103367511405016791359471638) (lf 1153029266142167052) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 141303419347121) (lf 1153035867104346182) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 56628540203047) (lf 14362001413) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819341497) (lf 7896044228741662457902) (lf 12819341497) (lf 12819341497)) (node (lf 1810525) (lf 8191102048734865047574) (lf 1810525) (lf 1810525)) (lf 141303956185305))) (node (node (node (lf 1105927) (lf 3293449) (lf 1105927) (lf 1105927)) (node (lf 130304812884133) (lf 1035945571099918422) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980291) (lf 9298276005921082507318) (lf 13758980291) (lf 13758980291)) (node (lf 15839297700) (lf 1153035864554209312) (lf 15839297700) (lf 15839297700))) (node (node (lf 9731956875) (lf 3506491) (lf 9731956875) (lf 9731956875)) (node (lf 3959873587) (lf 123157516910646) (lf 3959873587) (lf 3959873587)) (node (lf 15101206733) (lf 999900278990553144) (lf 15101206733) (lf 15101206733)) (node (lf 7584194637) (lf 1153024871048380472) (lf 7584194637) (lf 7584194637))) (node (node (lf 14832328845) (lf 3441009) (lf 14832328845) (lf 14832328845)) (node (lf 32439015923739) (lf 1008900880973856812) (lf 32439015923739) (lf 32439015923739)) (node (lf 8191327264458147414166) (lf 1153003977508569102) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 974931) (lf 1153043565162250332) (lf 974931) (lf 974931))) (node (node (lf 8486322024707362447494) (lf 16912449541) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 17248493745) (lf 9150566940944269787182) (lf 17248493745) (lf 17248493745)) (node (lf 2072797) (lf 1153024868766679062) (lf 2072797) (lf 2072797)) (lf 2056379))) (node (node (node (lf 598021) (lf 3227927) (lf 598021) (lf 598021)) (node (lf 91277957943850287122169894) (lf 1117019160485757030) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344237589254090412032012) (lf 9372080998813587701818) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642343) (lf 1153030367264423972) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805715087) (lf 3211591) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930791) (lf 119860458373196) (lf 34638441930791) (lf 34638441930791)) (node (lf 5839151171) (lf 140754334482524) (lf 5839151171) (lf 5839151171)) (node (lf 7584211047) (lf 8191237177614407335996) (lf 7584211047) (lf 7584211047))) (node (node (lf 158336117121040) (lf 3219847) (lf 158336117121040) (lf 158336117121040)) (node (lf 33539064504365) (lf 9298077842039919706156) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564384969) (lf 7010609502809062080526) (lf 14564384969) (lf 14564384969)) (lf 8523817079)) (node (node (lf 15637749927) (lf 1080958476085460999) (lf 15637749927) (lf 15637749927)) (node (lf 1459205866317692932) (lf 1144014369366392884) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1144037465621479638) (lf 1153042460952985622) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 2089087))) (node (node (node (lf 1006739467) (lf 3309861) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 126455380754476) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898083468) (lf 138004279394403) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175145129) (lf 7674701309857208188966) (lf 16175145129) (lf 16175145129))) (node (node (lf 10256632912558071889926) (lf 3227993) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642841239) (lf 131956025983066) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810629) (lf 8191075021639542636556) (lf 1810629) (lf 1810629)) (node (lf 1974385) (lf 8117504245614475083838) (lf 1974385) (lf 1974385))) (node (node (lf 801734203301724323) (lf 117656804573189) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 34638576148527) (lf 9372080991117006307372) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909905947) (lf 8191048005539336503318) (lf 52232909905947) (lf 52232909905947)) (lf 17114783927)) (node (node (lf 11745468587) (lf 112159246352436) (lf 11745468587) (lf 11745468587)) (node (lf 14430036163) (lf 1080981565829988404) (lf 14430036163) (lf 14430036163)) (node (lf 12986944727638820388896) (lf 8191345245313766752282) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 9445881521099733975230)))) (node (node (node (node (lf 286739) (lf 3195139) (lf 286739) (lf 286739)) (node (lf 90673421238059478307651596) (lf 1008918473160097797) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399365) (lf 9150503894947532996662) (lf 14027399365) (lf 14027399365)) (node (lf 9445746397715736690848) (lf 8191201133424225517600) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 9887797121270128132100) (lf 3424567) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 132503030849681) (lf 14362001460) (lf 132503030849681) (lf 132503030849681)) (node (lf 1071978771065127054) (lf 1130525562998865952) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2056429) (lf 8117423173124600873008) (lf 2056429) (lf 2056429))) (node (node (lf 12550627467) (lf 3359079) (lf 12550627467) (lf 12550627467)) (node (lf 11511308765289750265880) (lf 6715398563727063498796) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311441748119) (lf 8117540246923703418892) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419117745) (lf 1153043563685855302) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 88859811120685952352403462) (lf 14630469639) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819308705) (lf 9297996778346138517550) (lf 12819308705) (lf 12819308705)) (node (lf 68725987057741) (lf 7231916392896497319958) (lf 68725987057741) (lf 68725987057741)) (lf 1153058410315186392))) (node (node (node (lf 581639) (lf 3244301) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 1135024762902249558) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1794251) (lf 8265105217603160948794) (lf 1794251) (lf 1794251)) (node (lf 108203214782563847118798886) (lf 8191345248612301635616) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187857) (lf 3277117) (lf 1187857) (lf 1187857)) (node (lf 102266796662946) (lf 138550679928886) (lf 102266796662946) (lf 102266796662946)) (node (lf 16174948553) (lf 891816086956720188) (lf 16174948553) (lf 16174948553)) (node (lf 7315497005) (lf 1153025970560024632) (lf 7315497005) (lf 7315497005))) (node (node (lf 1810593) (lf 3359091) (lf 1810593) (lf 1810593)) (node (lf 94905178115550791936065562) (lf 1135001672419278892) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798001593970114710) (lf 7674566188674247294990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 679987)) (node (node (lf 3288670247) (lf 17046683655) (lf 3288670247) (lf 3288670247)) (node (lf 1153025970829459632) (lf 9371954891426951331886) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 69825498701915) (lf 1153025968278323222) (lf 69825498701915) (lf 69825498701915)) (lf 68727329235005))) (node (node (node (lf 335897) (lf 3162395) (lf 335897) (lf 335897)) (node (lf 97318524510375) (lf 1144046255808168048) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 9298194958719975735382) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642281) (lf 8560280132286187012132) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456909) (lf 3375437) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855654) (lf 136353133035596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794259) (lf 5903597691702104670220) (lf 1794259) (lf 1794259)) (node (lf 7449927727) (lf 8117504244514963456060) (lf 7449927727) (lf 7449927727))) (node (node (lf 15100813457) (lf 3441021) (lf 15100813457) (lf 15100813457)) (node (lf 1423171021246464044) (lf 8855401020266358947884) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 15101272265) (lf 8117423154432903200782) (lf 15101272265) (lf 15101272265)) (lf 8523800679)) (node (node (lf 12416589993) (lf 1135001672419213319) (lf 12416589993) (lf 12416589993)) (node (lf 1614019) (lf 1080966172666970164) (lf 1614019) (lf 1614019)) (node (lf 53332690051105) (lf 1153009475872096282) (lf 53332690051105) (lf 53332690051105)) (lf 14093884496544902398014))) (node (node (node (lf 1812062219) (lf 3260711) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715618958) (lf 139649520484396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966988999) (lf 846754801915494414) (lf 14966988999) (lf 14966988999)) (node (lf 136905372803241) (lf 1153029267886997542) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12215050374) (lf 3391835) (lf 12215050374) (lf 12215050374)) (node (lf 135801968320663) (lf 126458870415456) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587159) (lf 7969732107153134878732) (lf 48934106587159) (lf 48934106587159)) (node (lf 13577312605488510992432) (lf 1153040264614051902) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10773096719422698307588) (lf 425989) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1432213954964668462) (lf 981880382318608430) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 104576584825608357357895706) (lf 7010483406417541988374) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9372063017957162926262)) (node (node (lf 11745452195) (lf 123154362794036) (lf 11745452195) (lf 11745452195)) (node (lf 8486466154191170060422) (lf 1080983764853276724) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025212065) (lf 1153011675298037792) (lf 123710025212065) (lf 123710025212065)) (lf 141304358969585)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 103915460059301) (lf 1080976069815566412) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638077641) (lf 8486466144289054965814) (lf 15638077641) (lf 15638077641)) (node (lf 811043) (lf 8117423164328507850784) (lf 811043) (lf 811043))) (node (node (lf 11611021453) (lf 3227961) (lf 11611021453) (lf 11611021453)) (node (lf 16174686381) (lf 16107044916) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192781) (lf 846766896543399972) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958091) (lf 1153035865627951152) (lf 1958091) (lf 1958091))) (node (node (lf 119859250946186) (lf 3260777) (lf 119859250946186) (lf 119859250946186)) (node (lf 136901614297257) (lf 9150368781461153497132) (lf 136901614297257) (lf 136901614297257)) (node (lf 119311441649815) (lf 1153042460281896972) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445818464107209818288) (lf 8191345275000580702288) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 127005875314855) (lf 15033491552) (lf 127005875314855) (lf 127005875314855)) (node (lf 17248542881) (lf 9298077843139431333934) (lf 17248542881) (lf 17248542881)) (node (lf 15101305051) (lf 7674674279463350894614) (lf 15101305051) (lf 15101305051)) (lf 1153058409375531192))) (node (node (node (lf 1630343) (lf 3162383) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488437388) (lf 1035947770123173978) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 8265123232001670463546) (lf 1679437) (lf 1679437)) (node (lf 131407143297191) (lf 8560036937906308562980) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957263) (lf 3547567) (lf 5435957263) (lf 5435957263)) (node (lf 64325255864357) (lf 119859250413626) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 999902478013808700) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175177901) (lf 1153040264211398712) (lf 16175177901) (lf 16175177901))) (node (node (lf 1810573) (lf 3539315) (lf 1810573) (lf 1810573)) (node (lf 105015911276699) (lf 7527109346167288709164) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769417) (lf 1153009475066789902) (lf 66526963769417) (lf 66526963769417)) (lf 2023603)) (node (node (lf 3825541157) (lf 918828887084204039) (lf 3825541157) (lf 3825541157)) (node (lf 1153024871049330848) (lf 9371981913024715604014) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 15101321435) (lf 8117459187627968741398) (lf 15101321435) (lf 15101321435)) (lf 14020088513050675216444))) (node (node (node (lf 1187975) (lf 3178785) (lf 1187975) (lf 1187975)) (node (lf 97318524477583) (lf 95669054717996) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 8855446081551400173658) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257865) (lf 8117360117232259432486) (lf 15638257865) (lf 15638257865))) (node (node (lf 14027202705) (lf 3244369) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957927) (lf 123159664394326) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 6493929530858903093260) (lf 14698569923) (lf 14698569923)) (node (lf 1974511) (lf 1153040264479834172) (lf 1974511) (lf 1974511))) (node (node (lf 2617548835) (lf 3359103) (lf 2617548835) (lf 2617548835)) (node (lf 16980091067) (lf 8855419034664868462636) (lf 16980091067) (lf 16980091067)) (node (lf 1117015867454570696) (lf 1153035863346249742) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 7986798647)) (node (node (lf 1400875) (lf 981880382318559237) (lf 1400875) (lf 1400875)) (node (lf 1679557) (lf 981896874993221684) (lf 1679557) (lf 1679557)) (node (lf 53332555800657) (lf 1153018271965249562) (lf 53332555800657) (lf 53332555800657)) (lf 141304358953151))) (node (node (node (lf 10403029131) (lf 3522861) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688745) (lf 112161863598126) (lf 62125695688745) (lf 62125695688745)) (node (lf 14966988943) (lf 846759199962005526) (lf 14966988943) (lf 14966988943)) (node (lf 1007725) (lf 8191345251910836518950) (lf 1007725) (lf 1007725))) (node (node (lf 3825410071) (lf 3539291) (lf 3825410071) (lf 3825410071)) (node (lf 9076626847213796245654) (lf 139653010145376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470535) (lf 8117360102938608271372) (lf 52232641470535) (lf 52232641470535)) (node (lf 132507192074449) (lf 1153049060707205182) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11342749859) (lf 12214255623) (lf 11342749859) (lf 11342749859)) (node (lf 12819292335) (lf 1144009971319865390) (lf 12819292335) (lf 12819292335)) (node (lf 122610379350171) (lf 8560009908611962896406) (lf 122610379350171) (lf 122610379350171)) (lf 13872496543863466164280)) (node (node (lf 12550758539) (lf 918834388602028086) (lf 12550758539) (lf 12550758539)) (node (lf 5973286983) (lf 1135030259721961524) (lf 5973286983) (lf 5973286983)) (node (lf 123710025113761) (lf 8560036935707285307424) (lf 123710025113761) (lf 123710025113761)) (lf 17249067249))))) (node (node (node (node (node (lf 90119) (lf 17249050849) (lf 90119) (lf 90119)) (node (lf 33538393350181) (lf 963872580610506757) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973352521) (lf 1144050653250650164) (lf 5973352521) (lf 5973352521)) (node (lf 123709622460577) (lf 7010591498306157215776) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13624270987) (lf 3244337) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 131953073193006) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14966907023) (lf 738678306463055904) (lf 14966907023) (lf 14966907023)) (node (lf 909355) (lf 7969822198936891752496) (lf 909355) (lf 909355))) (node (node (lf 1269787) (lf 3318163) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 136355548954736) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426780905495) (lf 1153024868095590412) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507057856721) (lf 1153042464039993412) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 30239724216359) (lf 13690830853) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551866543) (lf 9150404811357684154414) (lf 140200551866543) (lf 140200551866543)) (node (lf 9224371956933029609626) (lf 7305658333195195957270) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141303956299993))) (node (node (node (lf 106501) (lf 3211529) (lf 106501) (lf 106501)) (node (lf 130304812916909) (lf 1144026464598868044) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107521091) (lf 9150620988537844842550) (lf 6107521091) (lf 6107521091)) (node (lf 15839592644) (lf 7969930276531855818784) (lf 15839592644) (lf 15839592644))) (node (node (lf 1215980696489771014) (lf 3391803) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 3691421747) (lf 112162400469046) (lf 3691421747) (lf 3691421747)) (node (lf 12396716473473078722576) (lf 846773493613166640) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1126030764565676202) (lf 1153043562209460272) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 1269901) (lf 3285391) (lf 1269901) (lf 1269901)) (node (lf 33539064422427) (lf 918828887084269612) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804653068439) (lf 8117243010447808053262) (lf 135804653068439) (lf 135804653068439)) (node (lf 958547) (lf 1153043564893814872) (lf 958547) (lf 958547))) (node (node (lf 6715398561535624495238) (lf 16107044871) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17248526513) (lf 9371909855430677545006) (lf 17248526513) (lf 17248526513)) (node (lf 15101305037) (lf 1153022669743390742) (lf 15101305037) (lf 15101305037)) (lf 2072827))) (node (node (node (lf 139269) (lf 3326223) (lf 139269) (lf 139269)) (node (lf 26941189316623) (lf 1080987063388209159) (lf 26941189316623) (lf 26941189316623)) (node (lf 59929625468997) (lf 9371954898024021098554) (lf 59929625468997) (lf 59929625468997)) (node (lf 1108013067185733798) (lf 1153024869706203172) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 5436088337) (lf 3293509) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 138550948364346) (lf 1499191) (lf 1499191)) (node (lf 8855446076609772716176) (lf 999917871176597592) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16980484269) (lf 7305766440476973973564) (lf 16980484269) (lf 16980484269))) (node (node (lf 158331889188880) (lf 3449251) (lf 158331889188880) (lf 158331889188880)) (node (lf 9224218816401005428890) (lf 9371783753541599313964) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12691900403601495359512) (lf 8191147080333092323342) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 8121131061)) (node (node (lf 11342766245) (lf 1008900880973791237) (lf 11342766245) (lf 11342766245)) (node (lf 945866985711370435) (lf 963870381587218484) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 140202699612375) (lf 8191327228716233981974) (lf 140202699612375) (lf 140202699612375)) (lf 1153060609606779068))) (node (node (node (lf 1646761) (lf 3178789) (lf 1646761) (lf 1646761)) (node (lf 96218744414351) (lf 117659287601196) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 9298276032309361573990) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835915945) (lf 8560118003799113007142) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5570256915) (lf 3490135) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669479) (lf 139652339056726) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832836805) (lf 6493974566855176880140) (lf 14832836805) (lf 14832836805)) (node (lf 2089199) (lf 1153029269497610302) (lf 2089199) (lf 2089199))) (node (node (lf 11476983971) (lf 3506559) (lf 11476983971) (lf 11476983971)) (node (lf 2072765) (lf 9371954890327439704108) (lf 2072765) (lf 2072765)) (node (lf 51133398278171) (lf 1153042460416114702) (lf 51133398278171) (lf 51133398278171)) (lf 16712130743)) (node (node (lf 3154468875) (lf 1135002772669693998) (lf 3154468875) (lf 3154468875)) (node (lf 14430052551) (lf 1144026463994478644) (lf 14430052551) (lf 14430052551)) (node (lf 12986944728738600517664) (lf 1153029267081691162) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 140203773386943)))) (node (node (node (node (lf 155659) (lf 17248952545) (lf 155659) (lf 155659)) (node (lf 59927477723173) (lf 1135009369739460666) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027399367) (lf 8855274924974350483510) (lf 14027399367) (lf 14027399367)) (node (lf 8302034753247350751392) (lf 7674692299359418548256) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1155085) (lf 3424565) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 12214255668) (lf 11879702697) (lf 11879702697)) (node (lf 999913480043151502) (lf 855771896774901792) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 614443) (lf 7010609521500759752752) (lf 614443) (lf 614443))) (node (node (lf 1270064574753816586) (lf 3473761) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 66524279119897) (lf 139654620758136) (lf 66524279119897) (lf 66524279119897)) (node (lf 103367511432038939215052822) (lf 1153030365653811212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507057660081) (lf 1153040265150922822) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88858040197222780681601030) (lf 14362001415) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819341489) (lf 8264979110216524578862) (lf 12819341489) (lf 12819341489)) (node (lf 53332555817037) (lf 1153012774138593302) (lf 53332555817037) (lf 53332555817037)) (lf 141303956185273))) (node (node (node (lf 122887) (lf 3326217) (lf 122887) (lf 122887)) (node (lf 130303739076749) (lf 1080981565829988359) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698520779) (lf 9372080996614564446262) (lf 14698520779) (lf 14698520779)) (node (lf 1892455) (lf 8117540257918819696672) (lf 1892455) (lf 1892455))) (node (node (lf 11745239183) (lf 3522875) (lf 11745239183) (lf 11745239183)) (node (lf 12550856883) (lf 126456051843126) (lf 12550856883) (lf 12550856883)) (node (lf 16174948557) (lf 140754334187576) (lf 16174948557) (lf 16174948557)) (node (lf 7584194605) (lf 7674701319752812838968) (lf 7584194605) (lf 7584194605))) (node (node (lf 14832607387) (lf 3457393) (lf 14832607387) (lf 14832607387)) (node (lf 94905178124558541550665770) (lf 1035922479140732972) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061571222) (lf 1153006176531857422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974899) (lf 1153049062720471132) (lf 974899) (lf 974899))) (node (node (lf 8486322024707295297670) (lf 16912449543) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17248493729) (lf 9298140893534214635566) (lf 17248493729) (lf 17248493729)) (node (lf 16980353229) (lf 7674701301061115166742) (lf 16980353229) (lf 16980353229)) (lf 2072701))) (node (node (node (lf 204817) (lf 3277079) (lf 204817) (lf 204817)) (node (lf 91277957880799342247591950) (lf 1135033558995271782) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827885064449117683724) (lf 8486484176279750525014) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66527500755017) (lf 1153035864822644772) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879456911) (lf 3260743) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930775) (lf 123158993305676) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107586627) (lf 140752387334238) (lf 6107586627) (lf 6107586627)) (node (lf 8523751535) (lf 1153029269363392572) (lf 8523751535) (lf 8523751535))) (node (node (lf 1297089471455625232) (lf 3375485) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570860085) (lf 8043744281021662281772) (lf 68723570860085) (lf 68723570860085)) (node (lf 16711885015) (lf 7969840194643703595022) (lf 16711885015) (lf 16711885015)) (lf 8121147495)) (node (node (lf 11879653541) (lf 1116987273641295879) (lf 11879653541) (lf 11879653541)) (node (lf 1459208065340948484) (lf 918836583665713204) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1843297) (lf 8560289131788860375062) (lf 1843297) (lf 1843297)) (lf 69826975227967))) (node (node (node (lf 1812045835) (lf 3162407) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651750) (lf 131952938975276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027415751) (lf 17181925475) (lf 14027415751) (lf 14027415751)) (node (lf 16712016073) (lf 8117423167627042734118) (lf 16712016073) (lf 16712016073))) (node (node (lf 10256777027746147745798) (lf 3277145) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 100617327796375) (lf 136354072559706) (lf 100617327796375) (lf 100617327796375)) (node (lf 120960776290500) (lf 1153009474932572172) (lf 120960776290500) (lf 120960776290500)) (node (lf 62129722499121) (lf 1153035866567475262) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1351717) (lf 11543830572) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 819750793317351470) (lf 69823216705591) (lf 69823216705591)) (node (lf 50033349713947) (lf 1153006177068728342) (lf 50033349713947) (lf 50033349713947)) (lf 16577781975)) (node (node (lf 11611234467) (lf 117653515960325) (lf 11611234467) (lf 11611234467)) (node (lf 15503777987) (lf 1135024762163740724) (lf 15503777987) (lf 15503777987)) (node (lf 123710025212121) (lf 1153042461221421082) (lf 123710025212121) (lf 123710025212121)) (lf 9445881521099197104318)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 1008918475777507404) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 9371864823832450269238) (lf 14564270277) (lf 14564270277)) (node (lf 9445746396616225063072) (lf 1153024869437767712) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 9887797121270329483268) (lf 3473719) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879686313) (lf 14630469684) (lf 11879686313) (lf 11879686313)) (node (lf 1071978770662473870) (lf 140748226584608) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1941707) (lf 1153025970023153712) (lf 1941707) (lf 1941707))) (node (node (lf 14698111115) (lf 3408231) (lf 14698111115) (lf 14698111115)) (node (lf 11511308765289616048152) (lf 6862972516317008347180) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610110881991) (lf 8191327223218675843084) (lf 122610110881991) (lf 122610110881991)) (node (lf 9445818464107210014928) (lf 8117540284307098763344) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 96218610196643) (lf 14630838362) (lf 96218610196643) (lf 96218610196643)) (node (lf 17248542905) (lf 8043699246124900122670) (lf 17248542905) (lf 17248542905)) (node (lf 1567305453124927564) (lf 8117360108436166410262) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 1153058410315186360))) (node (node (node (lf 1171591) (lf 3260685) (lf 1171591) (lf 1171591)) (node (lf 8707655931444491223180) (lf 1144031962157006934) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663115) (lf 8855401027962940342330) (lf 1663115) (lf 1663115)) (node (lf 108203214782563297027211302) (lf 1153042461624074272) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1140973581) (lf 3309885) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286643) (lf 139650191573046) (lf 33538930286643) (lf 33538930286643)) (node (lf 16175079633) (lf 936852083230507068) (lf 16175079633) (lf 16175079633)) (node (lf 1974509) (lf 1153030368606601272) (lf 1974509) (lf 1974509))) (node (node (lf 12684894349) (lf 3391859) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124557991190806554) (lf 1144008871808237612) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777753) (lf 8117288046444081840142) (lf 1777753) (lf 1777753)) (lf 111830139851395718072385586)) (node (node (lf 3825541159) (lf 17046757502) (lf 3825541159) (lf 3825541159)) (node (lf 1153025970829459616) (lf 8855473078959908634670) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 69825498701911) (lf 8117450180428713984022) (lf 69825498701911) (lf 69825498701911)) (lf 68726792364093))) (node (node (node (lf 598041) (lf 3195163) (lf 598041) (lf 598041)) (node (lf 105015240155307) (lf 1135043454599921784) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912724082829) (lf 9371981935014948159574) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282196222757367775272) (lf 1153042461892509732) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 14026940557) (lf 3457357) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855638) (lf 138552156323916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728707) (lf 6493893502061884063756) (lf 1728707) (lf 1728707)) (node (lf 8523735087) (lf 1153035866433257532) (lf 8523735087) (lf 8523735087))) (node (node (lf 1843361) (lf 3473789) (lf 1843361) (lf 1843361)) (node (lf 1423205656064065580) (lf 9150548925446248644652) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 16711950553) (lf 1153025967741452302) (lf 16711950553) (lf 16711950553)) (lf 8523800663)) (node (node (lf 15637815465) (lf 1144008871808172039) (lf 15637815465) (lf 15637815465)) (node (lf 13758963909) (lf 1135009369000722484) (lf 13758963909) (lf 13758963909)) (node (lf 53332690018385) (lf 1153011674895384602) (lf 53332690018385) (lf 53332690018385)) (lf 14093884496544365527102))) (node (node (node (lf 5033287691) (lf 3309863) (lf 5033287691) (lf 5033287691)) (node (lf 8781505959233624260750) (lf 11677368366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730823) (lf 140747018625038) (lf 16040730823) (lf 16040730823)) (node (lf 9150666052579047833768) (lf 1153030367398641702) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14362534022) (lf 3440987) (lf 14362534022) (lf 14362534022)) (node (lf 7010591510958326464662) (lf 131956428636256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775721031) (lf 1153011673955860492) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577312605488510795824) (lf 8191345265104976052286) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10773132748219717271556) (lf 425991) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12819325111) (lf 1008901980485484590) (lf 12819325111) (lf 12819325111)) (node (lf 104576584816600607743361050) (lf 7969714098252183502870) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2039929)) (node (node (lf 12550791339) (lf 136347495333895) (lf 12550791339) (lf 12550791339)) (node (lf 1646665) (lf 1135026961187029044) (lf 1646665) (lf 1646665)) (node (lf 123710025179345) (lf 6789149504627947126816) (lf 123710025179345) (lf 123710025179345)) (lf 141304358969569)))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 1117004866834595916) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638143177) (lf 8855401025763917086774) (lf 15638143177) (lf 15638143177)) (node (lf 15906709701) (lf 8191210140623480274976) (lf 15906709701) (lf 15906709701))) (node (node (lf 13758505101) (lf 3277113) (lf 13758505101) (lf 13758505101)) (node (lf 16174686377) (lf 16643981364) (lf 16174686377) (lf 16174686377)) (node (lf 62127843418129) (lf 140754334023716) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958059) (lf 8117540266714912718896) (lf 1958059) (lf 1958059))) (node (node (lf 1319067) (lf 3342697) (lf 1319067) (lf 1319067)) (node (lf 16711622825) (lf 9297942734051098345516) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415255) (lf 1153043559793541132) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445818464106941382832) (lf 1153042464845299792) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 100617059360931) (lf 15435874309) (lf 100617059360931) (lf 100617059360931)) (node (lf 12685090993) (lf 9371864819434403758126) (lf 12685090993) (lf 12685090993)) (node (lf 14832853197) (lf 7969822184643240591382) (lf 14832853197) (lf 14832853197)) (lf 1024123))) (node (node (node (lf 139271) (lf 3211535) (lf 139271) (lf 139271)) (node (lf 1433647) (lf 1080983766396960858) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 8855419042361449857082) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805189808295) (lf 1153012775078117412) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731789) (lf 3178821) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025198314593337380) (lf 123157785346106) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353741) (lf 1130525564877914172) (lf 132506252353741) (lf 132506252353741)) (node (lf 2072813) (lf 8191345261806441168952) (lf 2072813) (lf 2072813))) (node (node (lf 1810621) (lf 3252619) (lf 1810621) (lf 1810621)) (node (lf 105015911211163) (lf 8043618180232095678508) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769369) (lf 1153011674090078222) (lf 66526963769369) (lf 66526963769369)) (lf 2056371)) (node (node (lf 7046766629) (lf 918828891043889196) (lf 7046766629) (lf 7046766629)) (node (lf 4765294659) (lf 9298239972726016966702) (lf 4765294659) (lf 4765294659)) (node (lf 15101321431) (lf 8191246163922941165590) (lf 15101321431) (lf 15101321431)) (lf 14020088513050138345532))) (node (node (node (lf 1384583) (lf 3211553) (lf 1384583) (lf 1384583)) (node (lf 105015240155279) (lf 11543150636) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 9298167939321234718810) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257833) (lf 8560081975002093977638) (lf 15638257833) (lf 15638257833))) (node (node (lf 7674638256168252850316) (lf 3260753) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107957911) (lf 126458199326806) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564352197) (lf 8117243009348296425484) (lf 14564352197) (lf 14564352197)) (node (lf 16175194287) (lf 8191345264005464424508) (lf 16175194287) (lf 16175194287))) (node (node (lf 2886000675) (lf 3383707) (lf 2886000675) (lf 2886000675)) (node (lf 12685107373) (lf 9298140892434703007788) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 8191327224318187470862) (lf 1794139) (lf 1794139)) (lf 7986667575)) (node (node (lf 3154485291) (lf 981880382318559239) (lf 3154485291) (lf 3154485291)) (node (lf 1630279) (lf 1008918473160097844) (lf 1630279) (lf 1630279)) (node (lf 53332555800609) (lf 1153022670011826202) (lf 53332555800609) (lf 53332555800609)) (lf 141304358887647))) (node (node (node (lf 11476770955) (lf 3457327) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688721) (lf 117659421818926) (lf 62125695688721) (lf 62125695688721)) (node (lf 16040730767) (lf 1130525562327777302) (lf 16040730767) (lf 16040730767)) (node (lf 893003) (lf 1153042462026727462) (lf 893003) (lf 893003))) (node (node (lf 5972893719) (lf 3195229) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651826838) (lf 131956831289446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641470487) (lf 1153018271025725452) (lf 52232641470487) (lf 52232641470487)) (node (lf 141303419363537) (lf 1153030369411907652) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11611185315) (lf 12214919222) (lf 11611185315) (lf 11611185315)) (node (lf 17114325175) (lf 6863008546213539004462) (lf 17114325175) (lf 17114325175)) (node (lf 122610245066907) (lf 1153009475603660822) (lf 122610245066907) (lf 122610245066907)) (lf 13872496543863466033208)) (node (node (lf 6862972516324592599178) (lf 981884783385329718) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047028807) (lf 1144037459110920244) (lf 7047028807) (lf 7047028807)) (node (lf 141302345490593) (lf 1153012774809681952) (lf 141302345490593) (lf 141302345490593)) (lf 17249067233))))) (node (node (node (node (node (lf 155655) (lf 141303956250849) (lf 155655) (lf 155655)) (node (lf 26941055082509) (lf 1008908577555300357) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047094345) (lf 1144052852273938484) (lf 7047094345) (lf 7047094345)) (node (lf 141302345441441) (lf 8117396142730743578656) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 11476885643) (lf 3260721) (lf 11476885643) (lf 11476885643)) (node (lf 11879702701) (lf 136351119769646) (lf 11879702701) (lf 11879702701)) (node (lf 16040648847) (lf 792721501991600160) (lf 16040648847) (lf 16040648847)) (node (lf 811083) (lf 8117396151526836600880) (lf 811083) (lf 811083))) (node (node (lf 50031738707987) (lf 3375457) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136297) (lf 138554572243056) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038939215151174) (lf 1153025967607234572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057856689) (lf 1153043563551637572) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 56628003282983) (lf 13690830855) (lf 56628003282983) (lf 56628003282983)) (node (lf 140200551833775) (lf 9297978763947629002798) (lf 140200551833775) (lf 140200551833775)) (node (lf 9224362949183415074970) (lf 7674593214670058078230) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 141303956299961))) (node (node (node (lf 303109) (lf 3227913) (lf 303109) (lf 303109)) (node (lf 130304007577741) (lf 981902375571374166) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107521035) (lf 9371981917422762115126) (lf 6107521035) (lf 6107521035)) (node (lf 15839592612) (lf 8117504229121800667168) (lf 15839592612) (lf 15839592612))) (node (node (lf 9961448974183116652550) (lf 3440955) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959857203) (lf 117659958689846) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461164236816) (lf 140754334122032) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1941613) (lf 1153049059767681072) (lf 1941613) (lf 1941613))) (node (node (lf 1548443) (lf 3375473) (lf 1548443) (lf 1548443)) (node (lf 34638576115739) (lf 963864884029063212) (lf 34638576115739) (lf 34638576115739)) (node (lf 135804116066455) (lf 8191029986742780477454) (lf 135804116066455) (lf 135804116066455)) (node (lf 958515) (lf 1153049062452035672) (lf 958515) (lf 958515))) (node (node (lf 8486285992611741450374) (lf 16107233392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248526497) (lf 8265123225404600696878) (lf 17248526497) (lf 17248526497)) (node (lf 1843421) (lf 7010609507207108591638) (lf 1843421) (lf 1843421)) (lf 2089211))) (node (node (node (lf 204805) (lf 3162391) (lf 204805) (lf 204805)) (node (lf 34637904994319) (lf 1135030259721961477) (lf 34637904994319) (lf 34637904994319)) (node (lf 51132458639373) (lf 9298239979323086733370) (lf 51132458639373) (lf 51132458639373)) (node (lf 1108016365720617126) (lf 1153025969217847332) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5436219409) (lf 3342661) (lf 5436219409) (lf 5436219409)) (node (lf 31339772796967) (lf 139650460008506) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728595) (lf 1130525566756962392) (lf 1728595) (lf 1728595)) (node (lf 15906480301) (lf 7969849227131725791292) (lf 15906480301) (lf 15906480301))) (node (node (lf 1297089471455625232) (lf 3473785) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9224227823600260169882) (lf 8043699245025388494892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12691900407449987383320) (lf 1153018271159943182) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 8389566517)) (node (node (lf 11879653543) (lf 1008900883591462956) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 981884780365135924) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 1153040261929697302) (lf 17114587355) (lf 17114587355)) (lf 9445872513899808129212))) (node (node (node (lf 109962438246534) (lf 3195173) (lf 109962438246534) (lf 109962438246534)) (node (lf 105015105904783) (lf 119858310889516) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898132620) (lf 9372081032898448162936) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712081641) (lf 1153022670817132582) (lf 16712081641) (lf 16712081641))) (node (node (lf 1237015) (lf 3178841) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 123159932829786) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810649) (lf 7674566187574735667212) (lf 1810649) (lf 1810649)) (node (lf 17114718383) (lf 1153030369009254462) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013854883) (lf 3539327) (lf 12013854883) (lf 12013854883)) (node (lf 16980091053) (lf 9298239971626505338924) (lf 16980091053) (lf 16980091053)) (node (lf 51133398212635) (lf 1153043559927758862) (lf 51133398212635) (lf 51133398212635)) (lf 17114783975)) (node (node (lf 3959775267) (lf 100064618266676) (lf 3959775267) (lf 3959775267)) (node (lf 15503794375) (lf 981902372551442484) (lf 15503794375) (lf 15503794375)) (node (lf 12986944728738600452128) (lf 1153035864151556122) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 9445881521099734106334)))) (node (node (node (node (lf 286731) (lf 9482770506747171700960) (lf 286731) (lf 286731)) (node (lf 90673421238059478307651620) (lf 963882479503720524) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270279) (lf 9150422830154240180278) (lf 14564270279) (lf 14564270279)) (node (lf 9445746397716005191840) (lf 7969840204539308245024) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9887652990688889487364) (lf 3522869) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702673) (lf 12482723892) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074081079438) (lf 882793494539173920) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 109412288176133264657432618) (lf 8191201142220318539824) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1270064576834265106) (lf 3490145) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 11511025036863824265240) (lf 139654889193596) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103367511432038389123694614) (lf 8191291194421656813580) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141303419314385) (lf 8191345269503022563398) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88859811084653856798556166) (lf 14362402902) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17248542909) (lf 8855274920576303972398) (lf 17248542909) (lf 17248542909)) (node (lf 68725987057755) (lf 6789194535126662774806) (lf 68725987057755) (lf 68725987057755)) (lf 141303956054201))) (node (node (node (lf 188423) (lf 3178765) (lf 188423) (lf 188423)) (node (lf 130304812884109) (lf 1080981567373705302) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980235) (lf 9371864826031473524794) (lf 13758980235) (lf 13758980235)) (node (lf 57731273252903) (lf 8191327234213792120864) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11745222795) (lf 3195197) (lf 11745222795) (lf 11745222795)) (node (lf 12282388643) (lf 131953610063926) (lf 12282388643) (lf 12282388643)) (node (lf 14027432081) (lf 855787289937690684) (lf 14027432081) (lf 14027432081)) (node (lf 8389501005) (lf 8117423177522647384120) (lf 8389501005) (lf 8389501005))) (node (node (lf 1319053) (lf 3482023) (lf 1319053) (lf 1319053)) (node (lf 94905178124558541550665754) (lf 1080958476085526572) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076770979996205891734) (lf 6493974567954688507918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 811091) (lf 1153049062854688862) (lf 811091) (lf 811091))) (node (node (lf 1384489) (lf 16912539772) (lf 1384489) (lf 1384489)) (node (lf 17248428193) (lf 9371927869829187059758) (lf 17248428193) (lf 17248428193)) (node (lf 1826911) (lf 8117423158830949711894) (lf 1826911) (lf 1826911)) (lf 68727329366109))) (node (node (node (lf 335889) (lf 3293463) (lf 335889) (lf 335889)) (node (lf 91277957943850287122169870) (lf 1135039056553410672) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 9298167937122211463254) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500754985) (lf 1153040262869221412) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14026940559) (lf 3293511) (lf 14026940559) (lf 14026940559)) (node (lf 31339772698647) (lf 126457528238156) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107586579) (lf 140754334498910) (lf 6107586579) (lf 6107586579)) (node (lf 7584210991) (lf 1153030368875036732) (lf 7584210991) (lf 7584210991))) (node (node (lf 1297089471455625232) (lf 3391869) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570860077) (lf 8265105209906579554348) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904298930391) (lf 8191201123528620867598) (lf 136904298930391) (lf 136904298930391)) (lf 8121147479)) (node (node (lf 12416524453) (lf 1116987274648551468) (lf 12416524453) (lf 12416524453)) (node (lf 13758931139) (lf 981886979388424244) (lf 13758931139) (lf 13758931139)) (node (lf 53332690051161) (lf 1153043560464629782) (lf 53332690051161) (lf 53332690051161)) (lf 14093884496544902529118))) (node (node (node (lf 2885787659) (lf 3211559) (lf 2885787659) (lf 2885787659)) (node (lf 8781442908838841073806) (lf 136350985551916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966989003) (lf 846753702403866636) (lf 14966989003) (lf 14966989003)) (node (lf 16712016041) (lf 8191210143922015158310) (lf 16712016041) (lf 16712016041))) (node (node (lf 84023517546404981246148614) (lf 3342681) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 138553095848026) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 6936714439023520940044) (lf 1761367) (lf 1761367)) (node (lf 62129454063665) (lf 8117540274411494113342) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 29140078338083) (lf 11677319173) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823216705583) (lf 837765192095268910) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608357357961290) (lf 6125039690877872898070) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 16577781943)) (node (node (lf 12550774955) (lf 119855827861556) (lf 12550774955) (lf 12550774955)) (node (lf 127008023044291) (lf 1144031961552699444) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025212113) (lf 1153043560733065242) (lf 123710025212113) (lf 123710025212113)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1138823) (lf 3260675) (lf 1138823) (lf 1138823)) (node (lf 103915728511147) (lf 1035940073541779532) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638012101) (lf 8043744286519220420662) (lf 15638012101) (lf 15638012101)) (node (lf 843875) (lf 7674701306558673305632) (lf 843875) (lf 843875))) (node (node (lf 11610988683) (lf 3178809) (lf 11610988683) (lf 11610988683)) (node (lf 132503030833321) (lf 15033172020) (lf 132503030833321) (lf 132503030833321)) (node (lf 1712209) (lf 140748226781216) (lf 1712209) (lf 1712209)) (node (lf 1941675) (lf 1153029268558086192) (lf 1941675) (lf 1941675))) (node (node (lf 14698373275) (lf 3424615) (lf 14698373275) (lf 14698373275)) (node (lf 12416639145) (lf 7895990184446622285868) (lf 12416639145) (lf 12416639145)) (node (lf 135804653084887) (lf 1153040261258608652) (lf 135804653084887) (lf 135804653084887)) (node (lf 9445818464107210014896) (lf 8191327260602071187536) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 100616656707747) (lf 15033171973) (lf 100616656707747) (lf 100616656707747)) (node (lf 12819243169) (lf 8265060175009817395246) (lf 12819243169) (lf 12819243169)) (node (lf 1567320846489067596) (lf 8191147084731138834454) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 1153058410315055288))) (node (node (node (lf 1237127) (lf 3293453) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 1008926169741606917) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504387) (lf 9150548933142830039098) (lf 14698504387) (lf 14698504387)) (node (lf 135805324288167) (lf 1153043561135718432) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214731791) (lf 3244351) (lf 2214731791) (lf 2214731791)) (node (lf 31339638579237) (lf 112162668904506) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206673) (lf 972880880249536572) (lf 15101206673) (lf 15101206673)) (node (lf 16980517101) (lf 1153035866164822072) (lf 16980517101) (lf 16980517101))) (node (node (lf 14832607393) (lf 3424627) (lf 14832607393) (lf 14832607393)) (node (lf 105016045559987) (lf 6863008545114027376684) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526963769431) (lf 8191075022739054264334) (lf 66526963769431) (lf 66526963769431)) (lf 2056439)) (node (node (lf 7046766631) (lf 94561490010117) (lf 7046766631) (lf 7046766631)) (node (lf 1153025970829394080) (lf 9150620984139798331438) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 69825364451415) (lf 8191237156723686408214) (lf 69825364451415) (lf 69825364451415)) (lf 14020088513050675347548))) (node (node (node (lf 598057) (lf 3244315) (lf 598057) (lf 598057)) (node (lf 97318524510351) (lf 1144050653854679160) (lf 97318524510351) (lf 97318524510351)) (node (lf 112713566560397) (lf 9298239994716249522262) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145191) (lf 1153049058962374692) (lf 16175145191) (lf 16175145191))) (node (node (lf 11879587985) (lf 3178833) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730988573316399126) (lf 139651667968076) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698602707) (lf 1152999579327774732) (lf 14698602707) (lf 14698602707)) (node (lf 16175194343) (lf 8117540273311982485564) (lf 16175194343) (lf 16175194343))) (node (node (lf 15100813457) (lf 3506557) (lf 15100813457) (lf 15100813457)) (node (lf 12685107373) (lf 9371909854331165917228) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 1153029266276384782) (lf 16711885001) (lf 16711885001)) (lf 8523800631)) (node (node (lf 15637881001) (lf 95661001654277) (lf 15637881001) (lf 15637881001)) (node (lf 13758963909) (lf 1144016568389681204) (lf 13758963909) (lf 13758963909)) (node (lf 53332690018337) (lf 1153012774407028762) (lf 53332690018337) (lf 53332690018337)) (lf 115457101795695841518534718))) (node (node (node (lf 2885902347) (lf 3326247) (lf 2885902347) (lf 2885902347)) (node (lf 1450033) (lf 100067235512366) (lf 1450033) (lf 1450033)) (node (lf 14027382927) (lf 140747018821646) (lf 14027382927) (lf 14027382927)) (node (lf 909421) (lf 1153035864956862502) (lf 909421) (lf 909421))) (node (node (lf 117659959222406) (lf 3473755) (lf 117659959222406) (lf 117659959222406)) (node (lf 9076653869361651925158) (lf 136354475212896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775720983) (lf 1153012773467504652) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488242360368) (lf 1153042463637340222) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10773132750418740527108) (lf 1105972) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819325103) (lf 1080959575597154350) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825607806998102042) (lf 8117288050842128351254) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 66527500640313)) (node (node (lf 11745452171) (lf 138546787024901) (lf 11745452171) (lf 11745452171)) (node (lf 4899528773) (lf 1144034160575987764) (lf 4899528773) (lf 4899528773)) (node (lf 141302345490649) (lf 7010510433512864399392) (lf 141302345490649) (lf 141302345490649)) (lf 17249067257)))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 103915728511141) (lf 1135019264605519877) (lf 103915728511141) (lf 103915728511141)) (node (lf 8560262142083443769540) (lf 9298122883533751631926) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709669) (lf 1153025968949411872) (lf 15906709669) (lf 15906709669))) (node (node (lf 13758734477) (lf 3309881) (lf 13758734477) (lf 13758734477)) (node (lf 16174686353) (lf 16912449588) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 846767996055027750) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056395) (lf 1153040263674527792) (lf 2056395) (lf 2056395))) (node (node (lf 10805797005) (lf 3359083) (lf 10805797005) (lf 10805797005)) (node (lf 136351858475176) (lf 9371729710346070769708) (lf 136351858475176) (lf 136351858475176)) (node (lf 122609976631447) (lf 1153049057351761932) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445818463007429755056) (lf 1153043564356943952) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 127005338427555) (lf 15435874311) (lf 127005338427555) (lf 127005338427555)) (node (lf 12685090977) (lf 8043744282121173909550) (lf 12685090977) (lf 12685090977)) (node (lf 1810651) (lf 8117396137233185439766) (lf 1810651) (lf 1810651)) (lf 1040507))) (node (node (node (lf 204807) (lf 3244303) (lf 204807) (lf 204807)) (node (lf 26941189349415) (lf 1117012563415990362) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132727140421) (lf 9298140900131284402234) (lf 51132727140421) (lf 51132727140421)) (node (lf 1108016365787996358) (lf 1153018272636338212) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 3288473613) (lf 3195205) (lf 3288473613) (lf 3288473613)) (node (lf 11363716799950966136882) (lf 126456320278586) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 123709085556881) (lf 1044938474623098940) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941709) (lf 8560280143281303289912) (lf 1941709) (lf 1941709))) (node (node (lf 14832607373) (lf 3375481) (lf 14832607373) (lf 14832607373)) (node (lf 9224227824150620029098) (lf 8264979109117012951084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691900407449987498056) (lf 8117315068041846112270) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 1728691)) (node (node (lf 3825606697) (lf 963864884028997637) (lf 3825606697) (lf 3825606697)) (node (lf 5033746499) (lf 9298276001523035996206) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862871) (lf 1153030366324899862) (lf 140202833862871) (lf 140202833862871)) (lf 114852565098911132447113276))) (node (node (node (lf 1646727) (lf 3244321) (lf 1646727) (lf 1646727)) (node (lf 131404458762415) (lf 100067101294636) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886822541) (lf 9298239996915272777818) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803303) (lf 1153018272770555942) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1812127763) (lf 3342673) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 131955757547606) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777875) (lf 8191029985643268849676) (lf 1777875) (lf 1777875)) (node (lf 17114718439) (lf 1153042463503122492) (lf 17114718439) (lf 17114718439))) (node (node (lf 11208532131) (lf 3408255) (lf 11208532131) (lf 11208532131)) (node (lf 16980091067) (lf 9371927868729675431980) (lf 16980091067) (lf 16980091067)) (node (lf 52233044189259) (lf 8560262105793049591822) (lf 52233044189259) (lf 52233044189259)) (lf 17114800375)) (node (node (lf 3959791659) (lf 981880385338818606) (lf 3959791659) (lf 3959791659)) (node (lf 12027664485213765386246) (lf 1035940071326974004) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 53332555735073) (lf 8191201130125690634266) (lf 53332555735073) (lf 53332555735073)) (lf 141304358887615))) (node (node (node (lf 13624254603) (lf 3522863) (lf 13624254603) (lf 13624254603)) (node (lf 62125695672337) (lf 119858445107246) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966939847) (lf 140754333909014) (lf 14966939847) (lf 14966939847)) (node (lf 892971) (lf 1153043561538371622) (lf 892971) (lf 892971))) (node (node (lf 3825475609) (lf 3244381) (lf 3825475609) (lf 3825475609)) (node (lf 9076653868811560468630) (lf 136354877866086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 1153022669072302092) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303419363505) (lf 8191291225207982391364) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11611218085) (lf 12482723845) (lf 11611218085) (lf 11611218085)) (node (lf 17114325167) (lf 7896026214343152943150) (lf 17114325167) (lf 17114325167)) (node (lf 122610245001371) (lf 8191093041535610290198) (lf 122610245001371) (lf 122610245001371)) (lf 13872496543862660726840)) (node (node (lf 1417261) (lf 1008906381149601846) (lf 1417261) (lf 1417261)) (node (lf 5436416069) (lf 1135039055815114804) (lf 5436416069) (lf 5436416069)) (node (lf 123709890961617) (lf 7674638256163890004000) (lf 123709890961617) (lf 123709890961617)) (lf 141304224751857))))))
set_option maxRecDepth 524288 in
private def p35683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1252616c4c300cd2e4e1b88b92982330448498c2c912725144494937928a24dc39a488b92a2222a855c93d11d542a642d90a7929220ea852c93d10bd42863a986d10a5e428429650a38ea61b44248848f214316bc1ee87d71fd218c284fc36b185942760668f94a137252c418509981ae019a84bc0cd00cd42561b6909386de2e1a848d0910e6e1a6433387170e2a1e5431381d301b6019c00c81d305360602848c7370d3219c438a84190f25423e06c8066a11b050c1dd508b9062252c4244891914a2242414c059105223b246dc8eb127a236a434c93d10d142260678066a10f0a441dc5085853e0a7403350838516420636e8270a0ff1e942d587c8a0fb03d417f507b8f521b9421987ef0e72160282fc7a90b0a160c34d905ea0f3161c35284db20ef07c483ac1ed004541ce1e183c109d941c63d387670dbe1fa2837c7a306da243a7a4c7a51e9140be81787e891c32514470506d83a641ae06d8066a0d322ec4565067850e09c2832c895123324bc48c4fc58f460db47e2495b87e218fa3e8c95b11461e7c3e8872d0659418e7ba894ca0c31bcc13b826ca0bf1ce43f7505d899216c42b7505b92a2242282cc359022e408282bc1171ecd41561ac9020a0a71d4c36887cea0a310cc3524fe791e63f9a827c2b109da41361e78022a0971ba435250498d6e200c3e15047895a123a822c42908c1410e20b8066a08310b4269859d0b0d3ce63d58f37068a3ce41588fec90a72524429503f828e0fec81ec861207720a402c4f378f561a8c0fc81fb1e6d40e642f889b927a226a81bc1d10ce93f261568fc8913f241444f45098992142280cc549203140d62a4860ea0671ae438a50318d9a23c2817c73b067d40b636687ce92471b7438d468f92461a3a815c6d90fcd40a635d902788664002812c6dd04d9408e3b487e69fd71eac39f82b11fd6162240dc81b129d3f6e3d084230d5e3f6a410c821129a1ee2810c7ab03ea0ddc1a1501f83ea1a9280ec42f0d49406e1ed846091e31e8447988f11fcd4066268852ca02b1b1c80a501783de0d7480ac09f046d23c647887cf10421c844a687b6a02725744784fe78f4215cc2b886831fcd3dae3d5811908723dac80947d58f3e1f52809c7ab03f604641a2501187e23cca807c6db0e29403636c87eca0171b6c7d1490f8eae1f4a479c79d12b6257c410881b129a23cc805481d903a243a805c5730ae219f439287b6a0131b343ab87cea00f0c0413b83b09fef1ac47fb87cea00b135401145318f560de43f7452b8a621ce429550038daa1e7c3ab83710fa1400636d86a49fff1e7c3db887f1ffb1e7c3a986d10fa118d630b86349ff71b841f8876d0c8d3fe62a4860c9fbb10a47ee4ff790fe1ef27fac3870fd13fce0e581c50c4d3f0679f87ce91a7113c7e088d30e5e247e410891f0d1d23e640e88f89fe325444794fef886a10c40114fed88723fae21b8022885f10bc21580229edb3db44794fe9922e25827f3c72b0f9d3f964aa88d5925e23527f1c6f31fc3253c4a889289fbf3cec4934fdd8d8e3e8a7edc95f103623cc4ad8821129a16443db87250add3f663668fd78f3e1f427eac1f504e13f4e3608fa290ff3ef44ad481f903e21fa48bc945122d3f460f1824a9f9f077413c824a924324843474fcd8fae3ee67dc824a9f971a3c47b892f12453f2634e869906ea0cfa7e3c09f04713f16155832c9f87078c15583348f9f1e7c3e74fc18ade113c478895d11a53efe4788fbd92ba253243ec92f10f93eee3cf81e306de09443eb8fb990fa24bc4b14fb7834a1b8c0d44fb58eca0c643cc4fb38626016444e8829924a20a27d8c039038e09640d24faf92962172088c4d70b05043e088800d021d3eb605e81449f57013c024806d011d3ea6079877101e93cce3b78f329f4f144428b87409f2f18e42088f969f4b00e40f581ed034d098e131833d02ca07f223fc47f1f4a0fcc23983c108c13e96205840d08c13e8e3d581ef0d493e8637084290d493e7e116845d01413e5e01c8f969f3b003c00081bb02e13e6e0f586c7085a1a927ccc94b11053e5e0d4802107e53e5601d841100cd3e4e71c86ef1c553e461c983a9075a3a52433c94b10cd3e360e28f8c9f1f0e4c1d68e709f1b00e40af81a89f1709647c34f89807207240334f878072071c0d548c9929223227c2c7a70ebe3e0a25dc4bb00cd3e0e373837f0fd13d7e3d28f5e9f030c740334f7f8836019a7bec6790cfe1cd41968f7b926e25144534f798aaa183a7abc4d30b3316643d485bb1ead3dde37484949eeb25744514f73855e0c5c0cb82f69ee31e7c1558757066a3d343e84f6f9eb6178a7b6c81b12bd3dae39f85889e6b3cd42c44f6987d6008a7b3c7ab03de0d5c1a14f65909624f441f4f638ee21d027b0c7a9085a161a7afc5ab0f893d7620a87929eb73cec4834f598f52135c2e18f57886616027aac7a909ae170c21985889ea70f6c3154f518e8e1ac41a887b89e9f1e7c3e987d50e4219dc3dc4331865e1c9c1984f4d92be22964a888a49e970a9c1964f498b561f02198c3310cfe1ee27a3c4170ce93d163cf88f111e6208440d894d12be1edc33b87ce9e870c143be4f418f3e1b540ee87d11e7f1a3c4af892192a2248279ec7430d5e1ee279dc95d12b53ce62c3873f06893cde2c38f3589b6008a799c6e30346191a798c76b0fdd) (ReplayFast.packedGroup 6 0x406a8a7c6bf2035453636187c0a2971d7c3f3514986ca1f128a3c5550f354516147828d00cd450e216859d0b0145062c68423125944fe2ce84d30b01444e2c69112a27b0dfc89dc6e70fd944e61538334a26f164c89ac6af0f6d435e35f90d69f071da47c151278d86449a899c74322631abc2c8911f225f3efc3db512d8a6e3c92895c5ad0d861f1a894c5150ab5449e2d687c0a23f13242c89113884615ba87fc6e50b821f9a87dc7690b92417287bc299052a019a878c4230ae5435e1ed8624a1ab14dc3bc50c583c60cd2861c1d50ce9428e3af905ca1432384283448d8d361232849ce790c5e3c3283ecec30eee3c9283cc3c107e5417637287e6a05f1e7c8504ff78f3e428a469c7a111a53fd601290d69f9f1ea483c4fcd8f3e3f327e3c79d1fed3f0e01a911e9f7b005c8494fbb8f3a4312616c4c118593df687b907c9e6b1ea479a467b8cf63df2198c79d06613dc63d3902e9e971b547dd447f807611fa4aec36d1ee1252e30b911292931ea487d49458f4e3fd24a1c7a31e9524f630b90c292771aec878493983a64262499c2ad21a924be3cf8fbc925b1e8482e49258d9e3f3a48dc6c71f8d244e1b58fc2921f1e7c48746318c2e18c20bbc02702ed05ce013817282eb009c0ba4171804e05c21e6c02907990f2601483c8879700a41e54093804a024a047c025011d02460128090812b009404a40ef805e03ba076c02f01d903c601780f081d700bc07540a7805a029a052c02d014902a601680a8831f00c40c74191806206420c6c0310319064e018819282f3009c0bc43e180660f821f1c03307c50f7e01983de8fa71e7c3e946338c2e18ca415c95d105524464ae8912802b249400a48c3924a230a439c92510e520d6492883491bb249448d4887924a221a420c9251081233649288dc918324944664815927a205245dc93d118121c649e8870909724f4425488f9176223a43dc8bb10f5239648888e48d1f24bc347491d925e24b2481c945128522364a2888c917322e448148c79172231a482c8b9123923be45c88ee91bf22e446f48d19172234245ac90511692226482888890eb241443a486b920a21aa409c94b102523f64a588fc917f252c45f48af929622ba42ac94b10a920464a4881090db2524436473592761cd2416c9390e6920ae499873480b320b402c482590560162411c82500b1205e4118058802b205c00a48199032005240ac8150029204e4098014915b22b445d89670fad0cb63d1832c866b1e8c19a432f8f460cba199c7a306651ede3ce87b68f7f1e743df47bd8f3a1ef279ec79d1e791f5e3cf87d68ae71e842b945778f4215da2b7c7a10add15c63d085708aeb1e842ba50ef8f4e43ba869c7a721a543d625690fea1071ae487a50178d8e405a824c1eb210540363d3900c8f4b1e94824502b8f4e40aa83dc5c720f5408e3d390229f5300dc7d44fb780723eda088c7a90221098e04382629f2f072c7cb4f9f81aa3e7a7c1c7a71f05069601c81a4834f00e40d341a9807206a20d6c03903590fce01d83f28fd71e9c3f547e98f4e1fa23f6c7a70fd91f9e3d387e68fdf1e9c3f74f318f4e3cc20d5c039035516163d485848b071ea42c143478f560d1a2c4c7a90b1116063d485808b0f1ea42c347c58f4a1f1207ac03701e903de01b80f6816300d405840f3806e03ca19fc7ab067d0d063d5834086871eac1a143458f560d127a8c79d1ea11f263d287c88f8f1e943e347c38f4a1f0a3e0c7a50f8131863ce8c60a0831ea482050c78d6a431a7c2c7f71f09449644f8312a24708241028cf4a2430d641c448119022005288fc0b10106021604286a4a23b3a043778e76a2373a9c74f87771d150f0e1f983c30e8144660fd81f90e82445e26c8022a22b385476a85e11db5444e3688632a1db068c87651118cce1e4a887caf90b662bba630c7a10f3e3182886c7630db6197c4ad510b807614aa629c7530eaa314a884cd55048a39c27aecf5d0c49441e3b1854d0f2d441636a86d11771424e00f8435212544068808614a207103c20a83c4a203156403350ff8db643f62148490a1f7134c3a050f98636019a87bc03700720bfa87ac6db095a1c6a879c5570f2520863ce8820a0b7185c369875b21e5253e2f5905b129d43ce0c58632a1e30a6c11d47d18f3a1f423dcc79d0f7143be3af90d290f324bc43c47bb8f3a1eea7a5c1e31e9543b632f8761219943ae13b824aa1d31b6c25a871aa1cf197c36b87169f7b13242db85708fa31ee47de87d0914716dc3e748219042228a872c18304d9438e3518468a1c30acc3a050df8f46078c1b5832ca1bb1a7438d50db90fa22a286cc40521693dee7bd8734a16b42d402c50d780b242d404a50d586320dd417b50d38db21fa2868c6db096a1c52867c6db0e2d433636b8640a1971b741488716a1930c643b28794a18f199c31250c58b1e16cc7fb483b805a252441d80a4829b21840a650c38da218c2413c93d104e0162431c8df028e22e443150c191ce211e4a4884692a3246447b493592a224d439a50bf98fe0b3c65150bd869a0d3c4dc50a5828e3e66852884a906320c47cc8284a1770d3459f50b9966a0d345a250b78802151a85ad09b104923ae475893d2167217c0a750b19112241442150af8b22163c50a4ccb8ba6332a627cc5d0b6e313a856c1451f5f3ebc418509387e6)) (q (ReplayFast.packedGroup 6 0x4c1e4aa891d0de14c161bc92049fd7162421c8feaa607135c29452d587b61afc96a530187e21db429448a38eaa228a859c82721654bfe3b29230a5fb1b0411b52fb892e4be632486f0a4631eac91852f792c2240c3bc4883a0d2259c7eb45b98b720442141c08f11060a0a97ac0bf0502023c441d09b11054bce7eb868506594bc63bd890312554bbe156833ea5db1a241958934a5d7195c36b8714a5d31b64811525da4ba3f5a973c5c123494b96152882aa5c723e44ab87bca5c31b3435592df89361bc296ec1df06594b6e32482770de54b661ed90c6a5af057c0d252d589564112969c3cf078949ae9358960a5a33cec7eb52cf8d7e1184234862501aa19bc3368066a59b247437952cb89da4b2639c8798a58f3cec3e752c58e8e0d343dc52c39fbe1f3a960c11720814afe3178f2ca57b135c8dc52bb8ce6019a95cc4c5019e12523c4c7910f12190417180f691a30f7c422c8d110894ade371826c88d7146c07a446388d61a542314863818a218c25052b5856207e41a252b382fa4ac63608626a55f001404852ad83920b8c18f52ab908e03aa954c6970d46119a953c05700a6013c475c8eb0a81124e4688850891b12342494dbd806600bc6de52a58dbe1fba951c5e11e494a861e488c71071424e06d84c49e4f424c793529f81d6004c0c6513f885a44fa87ec6e521f94a76348869b08cd49f62b0927c9e5f1bbc797529b8f2219d294cc073107549ce3549272a52f1dbc37181a30c814a5634a86a30465117622a845d0d490bf601c8067033203ca17ac2fd0e760bd2949c15b009e21ac0ba52918ec21d0226ec4dd0e814a3e2148466a4df0324937528d83fe0602945c08f107620ba944c2e705ba1d0241bc86b106d4a1e4348833011d4a160068090a5070b3c0ad8190907b01ac41e527f80d6029a41ec0a524fe20f2940c0df021a03b44258856a4ff426c048527d80da023c93dc10d10a620ba93cc7290e6249de7eb92759e9a0cb2939cfe30f6d49c67f79250a4df01e4050526d89ae14b2935c9030ef546d62db91b4a4d31d3c29b85b10a0d499e33b8fd6a4cb1cb4196526381be03aa930c0730149497e42580ea849f078c1275079881641e292ec90312c1496e0ad8170a4b33d6c2f352578f560ab47b1525590fe1ef20b7c2a902de0b0a920c2ad2481494e37081a10c8d494637086a4a49f1b543eb524d911a0afa925c2a523e149260de903aa48f1d0c3dd5245855a0dd41a0524386f20d641a083430e761a743f45241870207d41a3523da07648f291fc74b0fa5474e1c291d2a47b23b42a25119a2320cfa91dc7550fa548e639586830add48de4b28957246b1f543e9867724671c843db5231855a1d023e1c74b24150d8e36283630f853f3636a8fcca45f0ab41ba833e92b71b843b6895aa45b0a9449b522b8d1a0cd2914c37506320d641da5227869a250a909c765242546ee1ab91baa44b1b143e148b586aa22d440c49458ed61b9c4a252238e9a24da910c2af034d487e18c9106a43b07ac11b521b83d609c290cc0bd0129485e3b5837d23bd48563b591de96931abc5a4521386321e5a908c6e7070a1fba3f6c6e50fd9483e7f786a4a41b1d1c89b520b8f6e21fc3e951d59fb61f4a3f5c7eb0fda1cec8ea52098eda1d028d4c6e12351481e343856ea3e71d1c35891f2a40b1fdc901c75f0fd5470e37391c2a4031ac43db51ff8fee428a8fec7610c8d2ed636a8bb4a3f70ddc14383b6a3b70aac8ed515d8d5e45728fcc7471e8b3d147f34b498d622d228fbcfe920b547d63b68640a0cb1d6c0c5905b20ca0b4a8f9c3510f7d47c630b875b126d47be0fd8342a3db192432051eb8e8e1eea8f4c09f0d8e07ac1438236a3cf20ac4a651e58e5e1a3a8f1c407018a40f681e8144a3c31d7c8efc6e50fd147763a19136a3b70a945e951d98d4608da8ebc1c90355475634e833ea3a71b9c0fa8f70a3a31a043e751cf879e13b28e6c4d3238d472e37287eea3931da43f751c7886616028b5c35d22d547163728490845708ac35251c386fe1fba8e0c6c10c5546fe08b8f38a37b045c8dc51bb83de0cfa8dcc42d0b42161a8dbc8f912ca1f4a8dac74b0e86467a8d9c3650f9146c64af881b0f6d16b62d687c8a35f07e40fd9004a35b1db41f884d10a9214a28d5c6650f2946363b0918ca3530fc424551a78cb2435a8d2c7670dbe1f9a8d1c37722cd4686363809f08cd467e7a2856f0cfa1a0c3db887f0f9d463632c918ca33b10b435f83db22aa17d4230519b82fa008a8c6c63f0c8a1a443718ff39fe646340d251998a6a1de28cbc4d309d9465643f87b8a3271b8c31f519182c606028c7c11706b23ce28c6c15f0c4d462e8aa90d7231310742ad518789a213b28c2c1cb0349460e7f8856ea3030f244638058a2ff3f0c247517d922224fa8bdc5a908c10f5626983d50b3a13b28bcce311c4613e46be4f5d8cda3d728b7c7630aa2019403184d121e63e548b743d78d7e0f5c3125177926a257a8bac6bd0c4945ce04080b0a2e3155c3cb516f81e614ba8b6c81b128145ae0f78344a2d309c413981f30351459e0fa833ea2cb45742b95163854e0cba8b0ce391c621ddc704507da0fa3cba8afc8bf079145767df87bea2b710cc26991598b3e16028abc3651ebd4556269859d07b613b28a9c813107945464238816a03712ac21486bf0b4a) (q (ReplayFast.packedGroup 6 0x511e2b98f6d0fad4a4633b867f24ed147e33388092191066e3b7864681571dbc37083f10c8e066c929895b055a1eac3c692910cc60be428f91171fde125405593a8a88b074c03348c3839a06022a2c0fd077a13e41e588c30a894f8628e80f68a87176c9f0453f8a7e01542a15443880a031c40b5441a10a19d2271c4e30e81149e2938540a87f1db4322543d805e03f4413543b836e4a860ad81728e0f1c1c11182a0812b015c02792a1012950e6374848ea86f040c41354358d761c62005c0291176209c00583c8a86703348b954318d3a1a8c24a542f9f5e3eb241ec447107950b6348869d0465221e44388609eff07547bf40898112021c352446d88da1a92a15c0db03aa1c44150542981b21312a13c71121855096122936c907720ec0a354238d5e108c2c8844891230aac16b889106594f861ff843f27c20f22869c76921a540ae3f9902a84c30984a10c0cd1f85507e7f086f4a83b1ce43cb4f65a4c2037c7b2541ba14e211c0529419801a03aa139c0630ab509ae139869d04d5247e30b86cb123d505e32c9296a82b1af43e4541392ce1f52a08c2ad06ea46eaa07c17d02d550161568375280950361569166a81740b47ad85e8a813135c2e28580a1030a4484054078d720754388904308c1501618c82f8a8071aa496254018e864c8a4aec1e312b94ffe29180f4a7fb1fec86953fb85be03ca9fcc6b50c4d4fde9cf83f2a7eb110c9f9c06b27e53d4e35f8f52a7e702d4048421d843a1a929f8c15b03194fbe01483ff20754a6694c885aa6b34d6404853ed881e019a9f5c025018a4e9607c93a4a7d3110c41e53e7812220e49f2c8df09413a0e74682cd1d0508ee22092a127ad08c6118869704754f8e42688c107bd3d967b280eaa7c3230c2a053df8f220c7a9c6c3e3271a0f2a9eec63903514f6e1de83dea7b34d440c05357a6ae05129ebc0c1088202429eac0c1088602429e9c06d01214f463b485c923954f3e2b08ae6a79b03e485280eca797075c03353c98b3e4f1e2698586a78b03ac189889f109d4f0e05a883ca78301ac05a80a4a77f199c35a8716a77b0ffc9d693b4a777051481c8312a77321740a253b785d60bc43a050ef8fe643ba9dac85d029d0b8621f83c885b30b8416c87409f2b07447ca483b9076216a431c3ff087e218a9d6d09b117e4eb29d9c4d30b054ec64da8066a75f1064302855aa75b111c1e4801101214eae0b182b2a753005c03353a7888e02429d2c02f20794e8e3b1876107e54e8601983bd230141e683c939f8dc219029cec07d00fe1a92698c0c5017634c29a3c1c5268d4e6e42f8144a7330344033539788e211f435253958832180c2625393a50204340268859106a02429c8c3f7077a0f7c9c7c3c9271b22fc465529d891a10a4245929d26d31ba49b4538b8e861ee29c4c6b521a1120624084870d49098612b82610d494e1e27c80eca70b035422a807f014120de049883724b54e0e2ee88eaa703146407a537f904a227c1875249804e03f4017840924914df607c80df214a03aa9bdc51f01e94de62198586a6ef069c9bac01d016105d60d8815b02e94dce0eb81cf0c4d4dc606190b29eff036c7bf536f8052100481d536d80e6029a9b5c0c926d301e40585367a0761ddc44e8314a6cb02f49b1c06d011d4d86619885ca6bf1a3c4548332a18303b48608540a6bb02d481d535b817a01b404793599f5e051a9abd2ab10b54d5607c80eca69f16c461dc4c90ae130ce84d808e852f0a5c0eb87169863104c06a845b098927d6145871686cf0d9c3e448ed822a008a46ec6cd0e963f5a450c5b70b6630ca414cc310b6a30ea26ec02f09ba34aa3c4c8290a8118f6348869704e1149e46088ec89bb00cc0188d591a82149c31c863b0c7a13743c987950a361e2226ecc79006235040198d590a4e18f431c88a11ac24d24176819b09ba4d52450c0311a824ab46a480331ab2149c31c8d690c5a00fc02180410eee195448288dd114223b49a780f7058a0c4a293c0311a8200cc6ac803718f227d417982ed0a4e00cc6ac90790062350463c83c300ca10449aac62926a74d1c9a8c6c10c4927d60188d410066356463c89f50352059c29380f693eb00c46a08f8d1a7a00cc6ac89f51ac24d2628d80f693eb00c46a081c91a92072c6b485350eee1e6c4fa82b91aa204c49a48d3aa69f00cc6ac803f008613bc28d85451ac1230e46188eca69b10cc24845278a42149c3a0534b839206a29a4c0331ab200f401f804301ee13bc291851b028a359c6b0885f0bae42ac2a0534782be0602934c4c924d14d16156876f05f14d0e15881f9067d461632391850c7d4d0631581d10c494c7e3af931ea67f1e1c3a0533d876a1c4c1d8533b819645ca99cc70d0e021a92999c7fb26653fae39f8feaa66f1a8c0fc81fb1e694cd62648576a6670de480653318e3a0ea43cd46739f02019c339879aa65f0a6c38b532d8eae3f5a963d2c7127d4cae4208858a6531d9417c53278eaa13248cf515da23e16448ae53258d624c8e8ca87cea33f163c8cf471fa10a1c7638f86910e393cde35c84bd0e2915e639f85790afa3cdc1a353219f7e15d298fc379263b1fdc3f4531b8e9e163c29b93198f6e4c5e8b68778a62b0a943ae882aa6271dac91853118c621de41ee85350a514c3e1f8930d81e614ca985c3dd092e122a984c9111299) (ReplayFast.packedGroup 6 0x192c3a88917120652b4165877a829700540a5520792a6253449b9013240d052e4308149829201340a550078d960d8480352db83e64b6aab5c26b039645a2ab4c5a129c1552e35a954aa3631b348d8556789ae170c98755659f1a09b2a79d06f29e625843408936aac73d3419a530f8eda4c3aab0c6850669557e0c594ac926b1e7449a893712be254c933555d8c9618c2aadc74b205924be4978f6d9eda228aaacc6cd1145555e14d9082a9e71e843e7896129e6257aa64c76f299155561b788dc92470a444915553854e1d2c93bc36f0daa078c93b45719eda15c2aa8c4c7238d553e35b88030f8d55364af88a525b9552e32b8716aa930d84aa3c29b076d5516148826aaa870ab4aa0c35923453e667cc80f0a14342844b0553f818a070c81e553d9eb2048c7aa553b8b423d62a9cc01510c154de34e8236aa6b1b549f455338d6a1892a98c19d05ed54be35893e8a4cf499c3db552d95022a5ca2c834d054e4a42a95c6bb046d54a634e9014aa4f162c7ac55258da218d2a91c5b715b554861b794ecaa3f204c46583deaa3b045ca8dc3592489546615381e30665401e32594a7200e1bcaa26c34d2899479e15391e72589545e0f58287256d54563589458aa27035ca88c1c70541543e3b5837d27f9058e0b18740aa1b0abc01145c5a8121a6c2e2550b9db63b8c3bb8eaaaa131da43a055078b0204b42c45505822e3d52a81c5c7239554060828f54a9ff0fc43b686e1230953f61f89184a9f71b548ca54f992ae44d2a7bc65712b553d60c58634a9e724dc7f89206a9e31b6c25687188e6b1e7c39a54efa14e02a2a76c6d51fad53ae79d88dca9d31b343549194a5a34b444a65279914e53a239ad2790e6a24dc83494e992c24bca93cc68924f15136a268942a03f1b7480f545d8dba5172811c5c720b917162e29022a9cf195c38c528f8d7212b494754e58b922b6a232c4ad08521192a71c28b03d64052a70c4ad085246828a8d15101d9537e1f79184a9bb060415782fea9b708e423454d9870a459a972c75125c9535e36f863ea9ab125c246549fa93e03b2a69c6bd0c55534621684668893235422454cf8ede0bdaa66c657252d488e30b9222a997223c4ac54a18b365282a64c6e10c7d531e24b860ca4db1d8c93652db833e4b6aa62c4072165530e07a82f8a983101c41354bf8c9252f635f8626a977192494b54b9807200ec32354b78d4608d2a5ac18d10e62132a42c6cb290952ce211844ea963060c31a54af82be069aa56c6cb0c961d3431954aba152051a9acc06d017a4d62a54c6bf0c49529e325874d0ef5525630b9494a94b21d440c54a3820a52820b5c2af02d5528621985bb0b09438601090e0a93f0054426549d89ae1d021e8c02107a2136aa4dc2a3020a0cca828c6e920a15266374848aa92f03149be54958eb224daa49c0e70a6547b643e891d04961bcc0c191eca92321ac40c548f8dbe1d9c32042398d2a1a8c11c548d8dce0e1c798548b8306190221ec43d0de948b63a8922ca913034c0505487831645f2a42c64b0de54cde0fa83429fd74cdc7f58344a9071ce42c4445f96022acc0c58a8888af115c22f86a4a90305b4160547f8d9e1bcaa3ec65928f71d84320540d870250329f2c40527ca0162a3cc64902da189a1f7c03b07de008aa3bc1c9034d24464888926a8eb1ba4136517f8d3a1a8c8bf52b783464adaa39c19d04d551c69a086750c4945f63a686cb0c9618cc8be877aa8df10bc2334f478c4e3d1c3155241a66e3fac1a344db8c564d040c04119855a490426b811909b63df40ce8022a307228c26485b72306257aa36c29b28d71aec38d489583c60aac0c582d3049621f444a546983461dbc94b82f70c920c043bd52db8dc609b496d864082d707cc0ce816aa8cf1a147eb5465834205aaa31c42d013e494e3638468897f0fc48d492531fdd12ee25f84baa8c31aec0f78232a4d749ac46e535f8f464d7a830c6e3252e068c3249060a8972534342944aa8bf07bc977545d83d61aec352500b8d7610cc8055165884616448b252f1a5e21bcaa2dc87b12b146568ca8fd6a8b34b148319226a5bb0a9c1a592dca8a30c143a8877aa8830754a204673901219ca95dc671257544663d59118a05f185c8174ff78c2e3fda827c73f209d234e21188d29e7f1e7c79f51b18d5246c2a00c6a928a14e0e0809382a7430fdc9d04837836220da1e1c03b0785220e3ab88828a8b0fec2a2483d816a20f29e6c0df27994fa63a59400a75b02ec9f452ed817a4eb2450c0f9028d20a645088288d171a2c97652798d0249e28cec5a5233951561559454a8a71b7ca29532d8d9a4cb2383c1d50e0d423e01b908ea8af02ec9305427817602929c3c0fd270d0a5e35d8296a537075c94d51fb86ae47ea9efc41b284d4f760eb93dea6d3072c9ee525b8362496a1b3c6bd06cd4bae35a92eaa4a71dbc929527f816a49fa5a4c6a9169147a61b091e892971d4c4a5493d8ea624f2499c7651265244e3d18912a5af03249b452a5838a4b5a26ec02d09b91b0e3b392a48b5b1b0c2d650918d264242441c36d11063f12a2ac1df06da0cb2a29c76723093cfe30b8f3f1ff946c68d8932ca8a3465499650758e9e24da7e7c09f085a3f3c23486a5022a0f4483a544f85164872a26d06912b21eea815c75f2055512e7ba832ca89307bc1ab83791ee1)))) (q (q (ReplayFast.packedGroup 6 0xcd40ef81e703d21a24197895d033e1d444b08893116a240caee87a3126e133c26684c9102a0c14a2894a705aa0b4c3be86530ca203f40c7854111de21da184c19f0f460aac1b6829711ba25844af88a5066a1a243a88743126e132426684cf2bce19fc40d92c50b72079c0f4895d0612275c8f489e886130aac3a8836d11ba258444988b5102623a418486490c96435c5ef895b17b116e6155836d052e23744af88a5066a077c33f819f10361d442dc8743258a579c59289b70f460aac1b688dd12c21a243a889370992133426781e703d219fc44988b5102623a4184864921ad0c2646e89611206258c48e86cd0ea21bc43bc926b080a0c242a045b985560db446e895f114a0cd40ef95dd0b722dde3a28b328b730aac1b688dd12be229419a81df2bba27440f381e90d120cbc4ae875112c2224c45a89030f4624dc26784cd0b722064182945110ea529c1698653031d274e0ff861b0c3220561aa88b113ee205213fc61b0c3219e43a88015102221840a48c8d192a0e541cc8c89190e0c24183827f2b3e194440b45b993a216e245ac031005e0b5a2dcc9d31169067e1b6829711ba257c40d819f0d524b147ab8a94886f0f4c8cd419f852e067c36095dd06da23744b08903111a0aacaf483050e8a561a0cfc5a702aa1bacaee95ad06da1f2c3ba8321058a2ddc082814118be1ea4269919d0b72161c93786950d461a6c21c843726e6522405083b100b60e24011826f02ce067c3b9c7730e812dde1b688dd12be2294155833503be3d5c5ae49b98d8252043134297985a56d41a6829717f20a5c61695b5069a1d0cad6836d0ea20aac0aa85a713724e24af38be123d2027c5bb959702814e26ada834d1eae2fca4dccc2d052e56d41a695e1165d0a5e61687432b5a0db43a882ab2712579c14b89b9285a538c566542d985a4e2414b875124570db4a9649b9985a4e24adf829785561d441b687432bce56d41a695e12b5a1dd4406815513720a6c1dd8297058a0c7a4dcc80d2b5a1f2c19082c5285a169c0aa95ad13712c469158576937320343a88b1113722c94ab984bd12c2185448185350aa61df4842959aa71330b4ada834d27122fc49c495c50d765794af6c1eb2bd71ea482855e5985a56d41a6859f0ea22dd4ae6c1e32b61571661695bfab6a0d34accd5e116554e2640695ad0f961dd419082c5285a055440687cb06420b141c49599076e0a7418f4c2dabba2c1caee8af9271230b29b9d373063d50b614895cca7134e240aa880d2bba56b43ba82c514e20a6ca1683baa71357741b6938912be229496e8a9ea7130db4adf4c2dabba56b43a88c2d271231745b187a909a60a6c2cf95c528ba16040f18bb0ab8b2924aa4d29502fa3fb29c4d5dd06da1d4440686b52712258444995492bca2d72aa4c155101a5774ad6836d0f961d441558321058a1ea4acc830105a6060c538829b2a920e2436e81eb2b8a248a8ced19d227d30b6aee95ad0ea2077c6168c5d2b97167cad84c2d8d6a077c0ff836d055620349c4895f114a0cd408281550b4e0504ae584d32082161c616869b270a1c6a9c4c80d0d6a3f5c9c4829121d157a67ab8bf4abcf1abca3355e5853643a29c4d3892209519e2c8920b226a24d42b5894d1e763dd4a3355e3886616ec2c455e1869e56d2aefc69b08d15776ad695db8d7a41faaecc74528a1527e07e949eabaf1cbc2b695d58f46077c356868eaba7126424e8788aba32d8c96e8bfaab9f104c2765491a92205caae6c155096a169c30a959927ba1c72a23c3350d0a1a34a234c2d853a0a7ca448017275230b42a98614ab972d7496e8bf4ab93077c58e50358b4e40d2ae3c5490b7a182aae2d45d08e209baae1c1eb0465486e374921aab5f056cad755c18a6e178aad6c3492b6a56b41b28a9eab7f41bc7fe85af0b6e2c048d68ae2ab7b07ac36e828b04d94e2632b9388ab7741a44b388ab11f213242db87d72b731a0c2bb55b78d4609baadac7510e865622ad6c7452b5956ce2d99112ab63134c2198580ab5f21ac0b955ad86921d441b682ab24f2223418282beab4f077cad34c5f97ea2d74aa68c5eab130aac1b692910f7256248ca55ab83d609baad4c4830d49569e3668882ab4b1a5434d8716ab47018418f55a1842a088c3525467a8ce0cd2acfc6f30de2510c3bc559d87763ec41da46618cc21db436b83e90c7d566e18083baab330eec1da82910711565e082895c9e873d0c599495d8daa2572acad4ff1505564e4ad8a82ab23256c55f54c78ef21bc429a94c6ab1f1a8413852fd83de4bf2a50c11729415636325893cab17166c7ac5195a5224652ac4c94d0d0a3dd47e2554b83c6552aac3d45128f20b02a7ec6e1256a1db4a7e55858c962bcaac1c85b0291520e2e384332906408aac0c6bb0e2d55f635c8361053655f438b554b865a418c3df55298dae552a968c7fb21f524d649a86790d024b443db4fcfaa523f3aabfc6c120a150063669400a9171b7c3b3948aaafb168404f94630c4224eaabdcb3f1ea22f421f7c3ef0c8d419e3739066aaf31aa43db4fcb8c2e1b4c7e5557787d60f12abad24d12a555ce1b894ecaac71fc43e2465d8cba196c033414b820e04240a5554daa9a23722c0c36d055616042c385af020a558c3e945a38b4655baa16c31f052f073ca168296aae3062c453889305a555be1b2954eaadb) (ReplayFast.packedGroup 6 0x2f6c5b88a2097b71d440bb8963123a05cc0cf95dd2b9619fc34281df16ce4b7c5a54b778d9a1bc24e9c64921ae19240b995ad0ea2274c5bb858b05221b744af88a506da0aac2698b71066a160408286950d461c64865938502820e6c238827096ef274c14886dd0c92259440e895f114a05cc0bb95ad06da0aac5b88335020a2dda5ecc0bd20792dde2cf84d32766161c2d786950e32125c9c285e7028605025b8c7a903b61ad48284b478d562d2a4e9d5dd02ee067c0b9823d13a628863a895ca93a725844818963123a23543a882ab0f4619fc34286890d1a07a40ef8b671696194c24d86f525ea113c226858b078e274c5bb893693a71d44263872509da14d47a148198f521b8c7cd41738ea257740cf817310321d144e98b46903305cc0cf81772bba1d44510881916e12dd60f195ca96e30db41628fd720de55cc88285b52ace2e8a40cc17314421b0440c819f2bba1d445a3c59f2b9a2de240cc96112060aac40c4a2193a605ca50fc1eb2afd16e68378ffd0b6a2c04ab38ae2865f067caee8a9e82e7067caee85b9033e05dc2e695dd10d605cc0ff819f02ee1734aee896112be22344498903114a443c577819f2bba0db43a882ab0f46511ca798a9f020e1324160c751060a514416a82d30efa03f407681b7109e56bc1604173968e067c0bb95dd0ea20aac3608173143e0cbc4b08bf51206206618294510c92189c0b68818943f57740cf8b4702ee17340b986c12b5a0aac0f5828704662fd40b6830510322584435d10f20dd206644682c082e707fc0cf81772bba56b43a882ab0f4616cc2c6906f1442287c4b0888d12062dc45cd895d0212041c2b289370c32186c40c886b17c60c14a2882c1037a05ca5b8c6c103d60a1c1198be302da0c141604b478b522d1caee817723d217341b687cb0eea0c8416283891dee53844074b47813e162c4ebc6c707b61cd62148468865f41bcab985b31759067e197859f05560db43a88743033e56d41a695e10e6a275a4fbc6d729cd1cd62d4832f85561d441b681770e865784ada834d033e1cd44fb8b250d5e164c219832e93ef0aac3a8836d0e865784ada834d033e1cd44ebcb252bce2ca249ac58f0b262d1a39ac1770b9a1dd419082c50e6a1ea489f8f5322aa462c9d58fa68e6b067c0bb95b5069a57843a1836d0ea22ca42d9858f233e27a426388b4865f24d4263920b0f6e16bc4a685891e763dd439a419fab6a0d343a1817706da1d44155819f0b1624d426389d70d5e519c89b832f241527a64a0893f10363cec93349d7833e56d41a6827f8b522a420cfd5b5069a1d0c0bb836d0ea20aac0cf86af28ce164c89b89352416253426385af1e763dd47eb8685066a04142c18a94833f09fc0cf95b5069a56b43a889d109a62f844f5829b13a62dc40f195490b01274e36095ec93a30f6ca31427fab6a1d0c1b68751055609fc33b87b51fae24d44b084c7120622d4ada89b7869a2a42443c887028922d686b83db0c924664276427f833e56d41a6874302ee56b41b6875104fe1b045f98bdb0536027c1ed8815a1c6405239acfd7020a558232ec6db241d0cbe4a685af1e763dd47eb8685152a0cd4192c105061310cc2c442978b3e4eca13fc5b30b1e482a0cfc75106da05dc3a191b111ba257c45285930b1e162cada834d033e0414192827f2b622f6a13fc6c1013e0f6c7a9904108d205f44f7842e833f0db4155895d066a076c360819f17b657ac5b8419fa3d20f6ca318b7282ef57741b682ab052e23744b0895f111a240c40d8177033e0c143a2954d28a21924a0189b916c5067eaee817704fe0db414b88dd12be22940cf95d084ff067c0bb9598833f57740bb8bfb06da0a5c3a1940102ee067c8d8858b04fe0c943a895b117e109fe1b68297055623740bb819f12be22944ae833503b62fc45ba87a92afd067e155875106da1d0caf3817717ba47a4915417785561d441b6829711ba258444988b512062234aee87a3033e0c24084810702ee09fc18287452a9a514416a877d0ca6194421b84c90e6a48b41a686190c36274440c886b02e60b0213fc177033e0a5caee832f04fe1c8c1b688dd12c61b342d38b332baa108c96a8be284ff0cbc0bb819f0612041c084815505561d441b6829711ba258444988b51206258c48e86cd2bba1e8c59989f72bae09fc49b432f82ee0c24082819f02aa0db414b86cd2b5a1d4415587432802578435491b12bce0c942c585671e7e050485e8b2d164a435c04e865c82ef57740bb85b903fe067c184810702120aac3a8836d052e23744b08893116a240c44687a3065e0c14a2882d50efa194c3288437099248b430c861b0582009ca48443781fa4302197c177033e0c24083810905561d441b6829711ba258444988b52bba1e8c21b86ab065e1cd44e98936886f05dc184810502aa5774ad685a70282027c5f1432f833e0c242b2856d099a1cbc0bb810702120554155875106da0a5c46e8961112622d44b186cd2bba56b43d1868f03ce0c942d38e11029227dca9c4177833e0c240838109020a0554155875106da0a5c46e8961112622d44af881b2b5a1e8c3a186a923624b14af3858b0aca050449b809f012e186c30c81ff13d627a440c8813102221ac42e88bd02ee05241e68c85086e323a184d5dd06120cbc2dcc745153d0cbe18482ab06da0a5c46e895f114a)) (q (ReplayFast.packedGroup 6 0x512ab21c37b0771590634b869d0e2d58fe3258b02ac7b10648444fe9a0a63fa486f563b9be633b41038e02ac734f0c12656379c6a3c742ec8f2aac6b38d479185e11e3958ce2689256ac631b0432c8626ac5f177c2ee8f18ac5b15343c94f63aa1a3d8ab15c36520fd46d626491b4ac531abc3a1864b260e44d2a72c74329c956ee21995baac4f1b94214849497bf163c5ef96259fe2206c88987252c09411e36d803b006a10a482356238dbe1d9ca5c56138db61a542378714aa0b103c20c848aa8431b6c21987a90e325084247513b86fe170489d54cba9960b0a2c4cac12a0a1622529c037007614ca2c4c5891582294cb09962195be16d457a5613a9422b02529c5af14a6584ab0fc73b261951f62558462a2a7454c05242d78ea6062c801837112c6258448c889305ae437a7f9d47d0d8219647f9458995820de456085af239610cc39c8588ac3b1d944a4561b89ea13e46e7483b80d620eab0cc0fd25014fb601d93ecac2f2ac41b88a86ac2b2bb42d98b0cac27045c1ac8feaac23167c7ac52678b52499ab07c4c92929583635888f0ac1710a4255848eac130de4b01c5c12c05436e36990daac0f0d3c0ef836f0fa31b543e856058b2244d28f7c0b122e647baaddc6e509290cbe2db84c92b760cbc19a895f0d0a1f5ab01c7fd0fd958067fe8fe91295421e1bf9086abff1c9c3dc55fd8b3e57ee2698c8cabf31d4c3eb47e78e7215f43f34f9b8eb63e6aacdc0f9207920864a687bc88a72084199444b88a619f422554b38d5e1644a595275ab3625323e8c7d12bf21c9c93a55f99fae1c843e855f786da4cb2afac7f122ad57ce35487b8a5e71d5c97955f18e4e0cca86dc36b13ea062c86d824aabdf4b7483489591ea157b63549458abd3075c18f55e7a56a0d041a1873b0d2e1a740fd84db230a0f040114347856207e41a355b99e76404c26485b72b72228aaf2c5af264557860e582f4abbb0f4c26d55cd8db20de43fd8f70a36f46dc2b9549d8f525272ae5c37b228a09b2a25c3f1033522b6399872b06de22b48625195a5224654a2587b8ab8b3ccc0d1848504d5570e4ad8aa68593141c28483e10592124c0754f3f88523cfaadfc37927a156d6a878b06a9b71b1ca6d50d58e9e4352ad8c6d72309513e35d944ea6231d34988532f8d764cba230c6a308c156be16292a4ab5b19241ee8f42ab3f0dbc544559b9e76400aaccd5990bce030c05e8212ab33031c0608212aae70dbcab9558987d6122aac3c535092e1852abfc0ff029e40e4187557d8b7a14a2ab9c1e31f99143e29c83e10a1d307e5d19297183d55c6ac98a7caac31b543e7554d950e400c558549386de1f52932c7d50fa61a149324589822e16227e2c37927f90b5e16b83dd29253dee3cf82ab1ef63f12aa4c27d093a1bd2a9cc6cd0fa954b63ab9588aa4b0df4a81551786fe4ff2a36c80d28d953e6019803121bd53ce3fe90fea9cf1b741488718a9cb1d34354864b26314c2635494ad26121edaa71ca8904f229c27dfcfbf0aed535e2aa87969ebb1b643af8f5ca9ab122ca48c40f07e552063b18798a8cf0a6ca955465826613b2897c6af0b1a1cac390912f222548de4009156a0db16347ed92370fa623e439595b29ebb1ad433393bf1eba1c548368794a8c7022408d54518102046a25dc3db08c64d0425d544788364f2aa16c80522ad50963669182a713178c1ee94d4a6e716d4213c75520590aa607182a9084a109c00a53278aaa185297cc5b7226145ee35a842907b612b48bd4f498d6e3d22974c101038240f2296c4d10a9a14b296fc5cb0915094e0e3816504a60692604c95b18114b563af87eea53f212c438929ea53710a42568460a4f344fc8c58fa722a9005600a88590215499e36381ef06ba246c04f83db02fa10bc23446138c2604cc3055033895a1b6c819504b83ea412a916c8f929f148ae2019422a41f247497c51c7886e000c3c451ad88461a3a80fc7ab203d46762e094e487a31afc1e8519b817250928ccc5b3264d462e8ce918aa20b16f48d649f78d6a27da871c37b2a2d437e3a9952488cb1ae423250c1855e519285ec41d253541be14395c2a0a3108c2c6844e9f9f16ac1b346c58d8a1f227cdc2ab2ae227d27a1c76729ad2fce14d8bf28d1323d447d893720d21a241994f3f895a122a647c67925892dae1a58b6a991b171c8e34c8787da4612642c7fb2019317e7f8892c8a1700cc017850a985b0dac5424bf98ff64ba25f9d0150d3a55f25f1c7a90b423f3a5efc9090bc52f7683189f497b71b2c3784b7586d62dea5b8c07325012d2e1bf93d08b7f1fe42df4b118ffa43ea510cb010c962c1a4fac2ab21bd16fe2df92e893a7078c196486b88121e222c0c89324f10cbe4528ff11621067e7608eb70bbe38220bbc6bb0dba27d2072d5dd02ee17340cf858101ca21aa160c6db091d03961b6895f114a039496e832e82e71cbc88940e582e6067caee89611206039486b86492bb22cca072c173033e57740bb858116ba16cc155875106da2584449895f114a3fc4481888d169616348a09113288e1c9407282c1166516063a8858103be572a2dcc49b0d561bd22c0c19f2bba05cc2c0875116ea2c722c0c19f02ee57741b682c50b721ea43a8877513a610b42c081db0d7e3d4c8aa90d70d4a074420e86dd0dc619d22c0c42d0b42134c2c049d393a6) (q (ReplayFast.packedGroup 6 0x122a244c4892b515ad612181b3253d5ace28c80f6ad0f0404b4356b1957a2adc2c98ac4a6f74dec94480f2ad5f0824b3856ad8a024f32b41c0b72d05345e67f8d1f0eee345ab55c3bd07ee0f2ab54c1c902ce0acc82a81a4ad4f0ffc01480c501fe208a170c3bd05c159d601280b5102d58b605e80c51a21485690a85caaa971d943cc551780c6018433a522185ea488417c548b883259d298ec0bd27a54c6e48188930ea20c14aec82d30c92522a973c0811f79354e12382451cd934fe6a18d3f0486354a96ac7632c594a1e24d91410b62404c48395c0a2cb1ab40ee8279041d3ae607e80fb1d71436e57d8aab06da2af27ffc123024203cc07a933b010250347ac811a9f4703f40764f7b83ea09b27a5c067288a07543ca4dfb817602a26e6c02908820ffc8c04dc58ffa4b9a69ccd39048a37ea6e0c747069a552a6dec7472af136de3548da186d651626cbc75f26391fd63af87f521fd362e8b695d89aff0c147554d799d2233f41058e3e9ad7078c86d4d27855a0bfa66fc2a724ed0d8e400836298fb0d343e8c36f0fa12946239863e945b1d545164a458eaa16d499147d183c61f42516c5b50f9d28661ac922e941740b44f0c87f2af127562fa8462939b1b3437942258d6e08924e5c6cd0d524c8a4e4c7571ef526ee21185912305221e18282a505792206156901103461dbc7be47ff8e5640b231dc49b260d188e2d9955a8c3f14dc3a7877c890f1d9ca8b42838d521ef2132c6af22c908d63b391c2845f1d0c98d42258ffe1f0210bc5af22b504de3548ffe808300e401a86a30d3609d2003c2250d7e001a01ec0cd2a21001e11286b5005a349c6de8235000e373410b8136800f010401e8cdf000e08940168d270062362c0e5861d0c3e36dc6bf84411376081c6cb80cd054104de020803d19be08944e58a190882110c6db8dc90c46169c2728d7f148a371410585e11b5204dc6bc40418d82089201ec02d1a4e4dac003c007007a337a003c00703fe00b469380311b16096c1328d96807b04e401e4007807a08940168d270082337c0648079045e001c0504041805a349c0188d8b04b6365c11e800500824bd201ec0311b1600b4693825b1b2e08f400280411b520a0c01e92f519bd00f601e812f1af1001e0188d8b000e068ca46822500661b1c4ea8fe9139100f60188d8b005a349c12d8d97007a0a0e112802d1a4e07fc1048cdf0d7e49ba01ec02d1a4e00c46c5825b1b2e08f401e803f0082221a003c02d1a4e00c46c582691b62096c6cb823d000e001401e8041090e3e3414181ff0c7636a411882811102214c0928d6b0646042a31dc361050700c46c584871f1a35fc0168d2704b6365c1418207040a337c09c8da885070a0c243802d1a4e00c46c58269044a1a446de89c9139618ec4ea87ef25aa1da44e68f970c96373231dc03100663fa2141c0311b16121c7c68d7f005a349c12d8d97047a089434a8005007a010463e86eb28ba1ae49378cdf040e0a0a243c2250d6a36f40188d8b0c7237340168d2704b6365c4d286ef046b11dc6e04225805a349c11280ad005a349c11280cf1b82032466f80cd1b2e01840188d8b1b7a121c0d281ab254a059431d86391afe08d46e68719040e085c4e54487805a349c6de8c7d090200b46938225019a00c46c58487019e37040308dbd0d3a05940d386391b9a1c6410b89e106ea0df45058a5107e23d2c3aa8a2c890f121c0168d271b7a31f42404487805a349c11280cd1b2e36c40678dc10192337c03080311b1636f434e86a302ca3cc40d386391b9a1c6410b89e114a20dbc5058fa3139609969a382071afd085e10b86ef1b2d08966de822518fa00b469384871f8508960168d270062362c6de8c7d04ca120210bc6eb005a349c0188d8b1b7a31f406681c704b60a8410b84811f4a00c46c5802d1a4e033412d8c7d1b7a085c31d8fc2842f1bac0188d8b005a349c12d81c7019a0a8410b8da10756373a10bc22719be00b469381ff000a00f402092871b7a002463e81ff044a120410b82152d4d08960ff822504465a9e6d48d7f2d4b0ae40b8535d804a00b49ae56a3848a0a02b50c0bb27dd5a7e0e3839705e95a7626f8740ad371dac87f557f837e55fa980c5c926015a6627b8436ad2f071c03353e3809a01449f1569584ba02c29f1d3e301d952d6a5a80eaad27030c0a75691a15a4fcab47c3f920755a361fe903aacdb0334b36568b83ae410ab44c4f90a815a1e2ee814ead0b13e43c45683a9564db2b40cb290b1e2caa21bc0df086d59fe1ab91a2908721d4421567d8ac21404940543787f650da945c06b251559ee05e93ccacf300dc01d852ea6af03e406f9356acef211c60356758e26424ab34c4190ab521ce07d82cf2cd20c4c439889c9143174c4505673840e59c603680bf011d59be035808eacdb09748b9566b818a051ab34c1b5059e0632b33c0ff2ccb030c443c8870501598e1828b429fc31bcc7f095f2acc301b497a565f816e5976b2c80a6acb702dc9b69659a14e301e42d814496d742e46258b6b180d40e6092823697af40e40a248958eb61b4c1b5889496eb2dd45eb56578b4e1852b2ac405094d42e685c8351069e2f5ab29c1cb034d594635785930f79593e3ac8632ac9b02bc138564b9016535aabfc0c32afd5926153834d0579591e1af8abeac8b153407a544b8dc2) (ReplayFast.packedGroup 6 0xdc4605568986de0db45c15647abf22a8ab0fc36d151557e61b7836b1569576e3ab82d2aacf008415954f584ce11c43524b3996720dac58f4b1386de0db458954b5884616342b947af8cfa1c943d7856ea95f167c9bc525989364962a07c35f11f256ca9cdc747069a54b2998c10525c7167c94fc433278d493e1b793a0a483055c92092bb0ab2181438f524182ae19cc95d84c1266148ee0828296a47316c486a86ef2b8148d60df90b2a46704149e344f18e9e245c48192230c6213c43bc520d8da653d21adc35b2bb5446618287510ef9443681095e6a1e7020413a429389720a4c05690edad761c6a62cc6250c521a4462c4bdb8d56126c5ed502f8d5e4b8c8a04c6588020f2a62cc6410d824d1a5e7c36b1b810a2605682892b552ca6594834f179d27864f0937298af52e45254c3781f20512615c54d0a922bda5dac6d10d9a2ed25bac1ed281d2dbe5ba836d06e22dba614c0bd26ad074e0e981cf0461307eb0f939a981f009405f903a981b03f41fd9688887b1aac48e843d0d1d30263a585b30f9d2fae95a865c977b0d349064b9189ae170c25f9566971f4f4407a4b8b81be0432455c11724811f1e3a987c70e920dd44d082ad06b244623e3c7550ea62b72053c5b306be1f4c3ea88f92471003e0d9929f107e029c006800f29691ade06f84f701d916ae1b7924e81cf1d5c3b1854d220e134496a83010c920b54073902e84e307d41bb827086bf16cc4b287d30b6625941af87d486c71d8432c879486bf1adc2d98965294a54e42d5835f15fa1d543ab8aaf2022315c2d986b712ca5294a9c85ab06be2bf491f8b050daa1a143aa87570e5a22ac4408b8f065a2e441a583628d6f16cc4b295390b560d7c36a8a848b5725944ab85b30b1e48d21afc9650b661f5435b85ab06be25942d987d3121e1d545f546b78d6e0d7c2d9896518a61f4a35bc5ab06be16cc4b294a5221a2c022d5c35f0b66259491f85ab294a31946078c0d0faa1b5461545ab8b66259491f89570b1e2ef21afc8030d6e16ac2d98965294a22ac3e3834924ca591c2d98965115648fc2d587d50fa61d5435b87c706924994487953906be2e2a5d1c7610cc643ca2d5c5ab17452ef63e9875517792e8e2d98965247616cc4b2923f1746162c4ab8bbda94a1f4c3ea890f0e4219dc36a87b717792e8e2c585b312ca54e44ab8c09181a303c3e987d50e4219dc36a87b717462fac62b90111851303e2d98965247530362d98965121d30262d989650faa162c4b289570b6619dc60492330fa530262d98965294a2c025f5c6d50cbe443460f4bbd985631921b1c36314d92e468088bea97172e445c54b8f977a2e3a5c8cc0d0cbe43b46044b8b8daa2e2c5c8910d171d303661b9011181d2ef6606901118692e8e5d1910d177930ae62c8bbf202230aaa52c6d12bf151fe3b585af06fa472aa25c10326fd4fc687a936b251d4c8621196050b224c829cec37d235907160e294aea3534e74050511788361312844c76f0dc252e4a2583f112b606840e584bf222e10d48d484950836422225fc95b2896072c0d083f10ede1b84a5c84bf0a523fbcb1e8494a35b1b947984cef806252949f846378c6e3e3266cc27928fd28163d091ac93db027c11c91a0937f009c0128cd919de26fc502834b13d95b4e1679356ada30de487756cf93e20d3450356cd82a24aea92ac6a924aa4dcab65c6670e291146357845099e7395c725862f1c7933c63af879699b300940138cf119e613e466c56c981a60a82adbd5b728715b1e1b49226ad8b1ad486890e90cd24212228c0250052108c2c88450a9af202c18c876529ad5b0e3c883ba8217037c08556b581864d5a85ac0bf036642d4b38568581fa5a12b51cd05040e3912b50d2e5127d54263d39508ad2b1cf415881ef0cb941ae20c906aac9303ec0755275806649d284ec6b12139587e16896b4ab7702e4b514dc1854e3702450c0bd114150de019943690e706d4439432f8eaa0cba8bfc73f2c3d41b62d9906c8d431a848bf52878b1a4a1a825c7ab209555de01696a0a9571d1cb2448ad8daa22b2984c74326113e6e1b58f9aa7b70fdc9ed425b819a5a5201ec25b007922061c08880a7e306c49f8513b8ffa44ea26cc4d92aed51862e395baa0cf0dfc8334007805e001aa26c35728c12f8e35f8be2a40f1e84903517f8d2e45fa9d0c74728994b963a292e4a4d71d2c935519f80524e824e8c5b3233d16862d089d0a0cf07ac8335427a84e1764a554dcd837e4dc2002c441001620cc048800500223732b47c2e301e549d6062968ea41b206c45282a7258a19fc19651b3a4ea44d28a7cf5302da0b0a3e0c035007612344da87c10b96266c4c7803b006a10cc24786db134e1b844d0937312c6257c40d86c9287225c448e91b3229e26228d9c49b0d561bd437882790c9625b44d48363135e48344bb47c1936a00d401d96bb091a16bc7ac96c1133626244ca91b30f8226bc89796c28f831f044d451b3932a26243a596c3236626bab61cfdb20a61f3c4d086c90eda52e2b60c429229d200601a803b2d7658aa3e0c8010f815afe01d80370ec61534b5ec4d10a5d5aee3488695091d5ae60728982ad6f040407f877cabe326542c789aeab5300e401a803706f60bd41d5826a9c53176c714509d83be0d3caf887b8a06740cc84181d5095a1b6c21490f5213a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff43fb807d09d218a431591890d22472203ec7fd00fa1fdc27486290c56107434a837d071e0de42ad84d12a122c5427381412812046a03ec7f70dd613a43fe807f0fc21f643ee807d1b26361e0e7831f1bea46246c384d105b654226fad3512e4e53726d6c40f2251366e214848e9b271fdc3fe807f00fa13a43d38d9303920c7c16d86291f4e46226c9c07d00fe1f743ec87fd09d21fdc37586291b0f42f48c485150c8d01f6092807c87af39040dd81c31ca501f603f87e100fa04e41d8407d80fe1f843fe87f7291657d403e936b006a034c3fe86eb050e0a348a2926f2e660f5a529ca531d5a36b41678e6a94a7294c6cd82cb1b0d294e16682d11cc11f7e16682d11cc5118616682d11be901f626f813b01a601fc3ee87d90fc21ff427487f70dd601f404f84610fbe1724b9d47df8f4e0a3413a93ed00721d040b3842f091d01f603f87e109be1f743ec84e90fee1bac3ef807d08b90266566809915cd1f7e1d2902108bb034c22e801d012e230c0318d930c511176a448e5d238101f63d382872912007403e88c304ea1d043148b15083a068c86140998b222be203fc7fd0fee01fc1ca91ad063e0194b98407f8ffa57d427487f70f4e1bac09c84df00fe0ec494d87df0fb60df41bc90e121fa03549ca96690132294c01196f108b95cfe2c6859315dd43f63d38d9509221a54315407f8ffa1fdc1cc807f291643f401a92d726d645142149504a9174f44b3444618d2e118203fc0d30ffa522c03f8295050e4fb49b5848cae7b03e407f8d9aa38b1dac910449f893e1264566407fa4de522403f91c4ae77018c2ad5727a6a24d1ab8bc1670045534e33a81d129a559de3728491091a10c41f954c5818a5312957c029018a5c9a6c2c02f1b09460602e950c9adf0b2c6b750a9acee4d527ccc0f91f3205126cad3ab0e8134ce0638d329b270754b8b400b80164abc6904d259f5a42a49e04c3380d63eb4b2e885d04f230ca66dc0ff1a42336c2738d249a4300a44138833088e4e9c008918099b701ac01288271d7e20cc13c808e907b336c6ca8d93107a3482957c833255d4d4e0d793531cb15c9e1ff90b2aceb2c5408d4387870e0bd275fd7272ce9361601980311b09390672081bd1d7d058e0e6816327b15a5e01c9696ae73121474c529ba5364daa6f8c06b2cb12ce659c8df0ae6f07cc0f58180ae6b030405a8d5aa6cf070c9b35733883a1e2cb8b880eae634f442ad572f80524e92b96c0c1018a33b2a1cc04128715c7e062971e84770ffc11d572b86463a5284bc035212d5ca69d480a0ae4f429c93f4dffac3e2e22697d2a31d490c46167831099f3351c9e18cfc99cb339405e80c519f1339667280c11bfd335666a8d2f016a3392b92c5610b295c8e035965cae4300d40648066ae3f02dc6ad4cd5817a02dc66a46f982a6019a37bc6f90cee1bdab8ec5df1d353f8635487431fc15c6e1c991de8e6b1cd426240dd815a0372b8cc49b284502160fb808504dd34ce05c8d32ae2f19d4b118066ae2b00ec2058066983f03e460f4d23805a348a669c0b9017e334aa77d4ef10b55a160179684acb35964052568d80665a329b3c40926cd5c4e06a84c4ad6b0b3cb5a57118a4603da94dc3b107760dfc407527d81be49f25f7c6b92535253e4a7920097cf2f9c5f7570f881e146c2ad570d8f4e1ea42e54e8987fe3a229f0cd1b1e0a37b40368e89877a08ea732ce891cca03ca744c2f127c13996175969c9cbb0884a444e599cba39640e081b31cc9396672e8e59036e3a2272ec1b5038606fc72e570b9cce06cc745570982be3ec2b83c45d014153060e194c0ae0b071c0d25703954a0dc453d57018eda14bab7fd5392ab6585ab7ec3050316576aa5cc6e10f560cfc938873b2971579e1a083432bce1cec34e94b8abcf40847b395e6ad470ddc82593431fdd003e122800e9b0706cc0df8d829e033c04b518d1b087e342ab51c44108863c12780cf011a22111c78e400587fe00126bccd792247448cb5156fba91e2afab7cc3d30c5157fe20984c49ebb0d3c0ef86b12bfe0cb23f9c7f31eb95bde06c9446adeb07ac36086a4a5e73dd479d82ab06da4bcab79c58d27e5581e35896069107077c1a78882a3ef47dc80141738f42126c21186f512523fc40b98920ac7b00d4b1e56f182d21d02b77c41321255bb60b08180add71a6434f848eadd300bca0d80a50002205ab73c03b08224f2a475c10111d5479e3ce91e6aacf2abc1828b04a5bf1ba496f4b15803a0aca589cb13162906a60b381a887870f0cab383f2adcb373c1688e7eaa47373c1668ec296af1f2c5a68b5696bf01942624b5982ce191a5abd52316b12d365ab85b30b6a2d325abcb5f0b622d5a60dc7570ea61d5460d4c158bc2379a5a2c36b06de305258acb1516895b8e2028546adc3172cb6fc6e51b2d4a8e60592a315f55b7621486e1091d5b6e01b803905e95b660b482b2adaf00e40e580669b9b03fc6e656d59ede54e2b44c1df0669548e2db8b4e97d312dc258806697cf2fa42d985b517cd2fa65f885b717d12fbe5fe8bf70b622fba951d52315cd37c69518f1e80c7018c03282a08a5b1d8c2964c239bb6379c3778df09817302c57885b115c9302e2da85b315b12ce62ec85d71e312cde546837114e92c5658a8371166d2c4e5898b38971b2e346228c2306d62eca5c6d689171a) (ReplayFast.packedGroup 6 0x1b949d7807f019602c400f843529a937d61fe8c0e9b5b3c2479684471a3d3446a7a8fc29a1b02fc0608e9a99ab06ec0da8e3c99a7334c66a4c3385320a5474149d587ee34323f4cc331b950cee20183fd1df9067e045807d2145022e0458125033e022c094833b09d227547a5433b8f4e01f4045875f033e04a427484df1a461d043f4833b0b8e485cb3a419f9a22067c045807d09be171c2e082731b5a37d40409451238202c26fac5c70dca1e9cb5d848f01121a8c08d81271ee21f8c6fa51c1824e474a6fac7a70fca4782688c75f011601f43d384df1a221d0437285c70fd20ceca284d119a221e9c3af84df0e82022c8e0833b0cb21f942ab85550dd6518c84985c71be9518e045811d1a2201f409396c2a38334448e084df09d21d7c03e87a70fd21a443a0866f232218aa688c07d0ebe1e543d384e909be34428f0c7410676518a8e0c07d23c2022c26f84e90ebe1e9c3a091c106760df49d554ddadda1a92a69d3471ea552de6768e35088638aaa48c2cf1cf9523605b80bd19ad522e84d93a6a8130ae441b53eb8b2616345d64b9797622e9c2c88b9699f33a5c67c93e19d4647162238cfc9beb37d4a3194912d7546ae83895e110e5022e2e0808a9d0f38246be82cf1bf9376654f8a5d069e2a3a04ecdd91d4d022e04e966901160f0e2d496c0813b022c743809d08521b9403e87a70ebe155c9218f85242e4dac1e1848f02721bac61887a700fa1d7c7c2809f025e137c8d5879528560eea8d5c7911a21452636586cf15050f0e01d93ed07863e048d54f4bacd23ace27484629d0f022c2d4842909d21afc2344b3f967e0d34b404b3f967e163c59e4cd38186334a72dc6c7046d381e07c80ff1b4937e66e88d990dde370a6ecce5f0c5e3a626ddc6ef1df5348e34895de99df056c6774b1585a20b3c759445d9b6636341658da48117139c045421bab0a2bda045c5c10116086c27481410dd62c5403e91c91a460df41bf831f08ba0eea691d1df1a460ed266ec0992751086e58a819f011601f47af85f9043636b420a812f0b8e0fd466e4d238ed60c7a58ac5c700fa15543af855701161e9c3758dbb162a0504b8984df2486485c3a082b30032348cb6193a8962b36ec2aa807d0ebe1e9c37592431f0a485c0a892531bb202c458a969c9bb304bc2748f011aca4f0c68d4dbb8aaa022c03e8f5f013136d66c98a230b1a29026c9ca151492164451c4d839b260acc0b4826e9a2334443a04d2381a63d2a688d3510c52073c8c8408b8b82139c274808b033e01f42ad8dad07ea04e41b2948319bb026478e8cdba7c23c424a2c9011e024c72480ccfd1a3e1bbc6884873928a471241ec05f0ab50cde06293ef087e24042cb421b8bf2156a0cfc4190bea156a045c07d027a022c3af838d23bd022e03e819f0bea11ec237847322921d7c03e86eb2906477c20c84df09d20f14372925301b202cc02d80612e2603d43ba87a70e820cdc1c5821b1b2618ac34b808b0046056404c8873107a336c619c0f91a3630cc6b24cdb9a4636ec66e8db51b3e360c1fb8cda9a6b2b545488ab728b229ea41ec83d1d0e396cb698dd890e738046bb8d351bf2381c12288728437086c8c853bb837e40f20cfc5c7033e01f478e92370aaa02620cfc4e90aaa03d403e813102723c040cf92372775067e9d48e35159a127c3c8819f1d46346c6e581bf27d54eee03e8555290602629d4cf1d1d461bbc796525388321312749c1d12321354e6968c3319c5026604c973f15aa163c5654d3f9aa634fc9298e929f273e4c701502f8b1e40ba007c0fb001d4e560f988ec80f701ec050535f885e4134735529b85da09d2929c2491cb5003e167800e9a4700bc69151d9834a4fda8e4c0650ab545d63609470a253075484b4d539aa634fa87ec42924a506a60e381a8a1c31a548ec422b8d2254da10dc21b045542f636186e7291a55923c0c43f233d1dfe3bf87210f01181e0ef935e80fb181c03e839b27a13a0e9d4811a8c0f1fdc3034e639fde123a303ce8300fa181c731855b00ca10541d7839b217a1b9c87050bd80fa181c139855b00ca105485e8e831cc602c400e81810c51438631493472e6e09b2596c34f165942f603e86070ab6105420793af1cc65aec3124e8380fa181c7318d9189d24d42116ce831b210876116821ca06f1a54a5b4ead94c20d345384b6996d20d345a14e6b804640141e24e638f16462203ece6300fa0df40794e63a7a203d403e4e4186c243dc1d84b478d521ab45a34d878d524c1c3edc7472be5058e07f93ba80fb1bac3fb807d02c6073c18f876b0ffa0df43ed87dd09d2361a3edc1cf063e0df42748f310d861a4485e862482c701f43fb87a70dd61f6c2fb87e10fb21f7427484df1b5a390473183b1039a058c3a0973305324642731c36106b24d1c17a8d949c833f3c9a386471c81087e0e6821f23221d02730c01d02351f6e3fe87da8fdf0d841d847db8dd61fdc274807d0fb61b0c3f78e53883a40da3f7c6250d221a543f787692a0a156a720d175083a534a3edc07d09be1f6c3d3874106fa0de49d54ce783920b6c0d44ce599ca339a691c0331a4501f63fb807d0bee368c2e491889b4713a43144d8fae7a03e407f8d8f0dde368a005c447001533960618ce499cf339406380bf19cd37d600f811a9b27059c17482b280ff1234207967680fb)) (q (ReplayFast.packedGroup 6 0x17742ef8f16a57f03548d452ad9c6e17747924e0f8b9e174c7074e0d9c1e176c70652a19c26177476c529f8b9e174c71852899db6177470a48299052311237ec6fd2511400635d9000a4132b140728ab2a13f2a84563920914e5312e5e1909f189538ee5578a8515822a6c583836b274121ce1be907110e60bd40e383b8985f07040dc81b31c752d165ce8b45185d4a7635f84daa5131c24352528381aa5c1a6e8cdbf1ba218bc6c64b95a7d62e542c78b9a96cb318c5fe928316c9474e35891d29ebb1f4c4af88a510364a24ae88bbd1eba2caa944d57b18854a1657c8a97157a29a4941c74324131ac415391d383be114a87ad0f50131464669582451b19396636d849487af0f5c9a38e58a213107420c871ca15306541375031a0d2504a7f1c035007612327d3c1a100453e4e78892bf1cf93cb64e9832d03be296a78ecac106de2a123d7c7bd0f5e1eea741c79f0ea645dc8294da39fb6414a665c6b929e10d7e2f2881d06bd0f0e7a685aa843716cc575412186ca04843758361043600f47fd854b0a9a3a0c84b81cd1b45086e09083a5071a0e8c1ce8ccb09de0f0c10d85190b86026409e8dcb1aca38d47608f1d1dee0b3405d8f98843704841d2854d07461bac246915b07e20264741813d1ca6086c79643c399960f0a78fc4d72a0d3bf605b93569ca758dc6c48e2b0ba63c7a6c4c5d10bbe38da66ec6a91fc60a0a66dc6a92061334612a825f0d49333e354941f0505332e37581210832424c06d96971ff615342748e832951308e36686cb16052d668e9837114f1091e8848243048e3502480c0cf24a522e61de83f707c521160e882292321048627381208fd34f046a3469f94422c2a052c8450149171642d885d108e426c94280ec8a3b03e406f90a88a2f426c98e451181be4d52140c9b329f2267a090c13102720d943758d890a9a04842888281024e13442c184e908c63c0404c963715990a061b084d109d20a0492984bf2a2d0a062688f530502394c0e89191241114462a681210a3a36241b281270a2a145c28886eb09d2118c34f80990b8a161ca4e87c10d2a1a6c21a8b591df91a7e78e8f1107f2336a28ec51906ca0d840908d8908f61fa42748cdd1ea60a040e891911f4d048609c83650a9a2404b87851909a2362428e812102a2160c34f93a9253a026234fc54b0dd6435ca14451d8a9a2404b8785190a3a13442a58d890dd6049c07984e918460e2c34f88b89847308c1dc469f9cca1a7c34980cf0e69308e95692890c8a333c6688c991996086a34fc69f1cc924060988d891f2613bc1b28df9024e24047598c229f2736241b286eb1eb2435c9298099019e1fa266ecf590131308e66e855d1f2603e4611806d250149e605b8146a4831d0c9394005818200128f6c0c5284d478639f8f7c897f12fc987517f855a45fa8e9c36b2c3d471e40492408d6f040435b42938dba0a4a66cc6ad19b147061fb82e0a32706ccadd5181862e5a7a8bac1b12505430e3d492789a67030c69950b183624a8279fc6db1e7d1366337833a886310c426c42c98e660b2280ed6db20393fb636791ec9fbf03f48e34119870204627dec6cb2c512fce1b08bf28edb1db4a6f43ef8eda0fba6ddcdbb1dd9363e2e993ce99cb4bfc07947e999a61fa24a2c89b062522e678093a918463e4c67289450a3220e477f88b91a87174cb924ce599ca3e4c6118945213621746c781448d3f1a6434f849485031a4c34f84688153091c05c80a921620a0267dccd319f6350c6f88e008fd338d43f48ea29b131534375807d06ca203a5c5c07317150b2e16682cb1b113cbe69d93c319d93c262ef966a9dff3c7c7978ea49bdb4a7c2e54b5796ae2d345b24d099a123c6c68c84411e0531563a4874b0e9a1d3c8c98c549bcb46048c84dad9fb23f7c4e64d0f95aa2b5c55b8c7d14f534266d68d09087e343a6d6c443088e3bfa6c2c6910d2e09b26a9d34723220bda6a2d50d299d34d606180b71a8933e607f80f91b3d303e08b85ca968f4eac15981690465275655c8a8f15862af43a290d4886b3fb49e3433b82fe4ac2103c03b273e0fb4b8b419f8d9a306c045d2c30de901fe5508a5d153e2a3cb038a74803f01f404590a30dca139c00f95f5040e067c27491a50dd644f49b5807f083259a425591750869081e03e808b2146474c00f84e72bf613a43f6836901ea4694375913d06f2354c0a0838b071a0d8419d8b47083a462433a95171ca65b5c2e68611035e34d467c91e108ee36141038e351e2237b46e590c31e55081e8e08e07181e081c22389d4840f342c7248de5040e4d6a19dc07d01161fb427391a52bf60de419d8d538dca514408d807f08324b9a19dc07d0116428c8e9905d0ed6007c9f08b470fda0de489e84e72bf613a41b480f5234a0504784838b2cd2173469a86291b5a3e349a98cf908ee361419d91e1181e3ef471a4c0f818605247038861181e42cc0148d0a99f3334c67c8d530fd238d26a9cfbd0292381c42d8d53214e49846ab844719ad4f861b082310776073c18f51d389ce13a48e9527d819e45ca8f0d3e11d2d474ea3e8f4aa38333b46e98d7d1c6e58ec05f927ca187030cb564fbd99da111c7104f7186a22da2784c61119b93bf620e94709d0710748614435a4de3ef405042738176031c6a3419f84e60354308401f80fa022c89e819f234a) (q (ReplayFast.packedGroup 6 0x1e1c18c8741056605a40b3863d1b0a57aa31ec63d0f92312c1a68ac68f9327dc5ac834d0f9101c619880710d7e0494a68419f955e0db45604071866238bc8c7816100e25054407819f0f87465c1ec9144833f5054717839902f638942bf85af1c221ea40ca819f16d638447178e250b5e0e640bd819f052a03d44a4841f03562d1424d87c2833f50544fb8b3104ee0a540cf89498dc25684b18419f8d52067a3e4d64716f91f0e5298ab4883f1d94910419f833e1d9407a9220833f067c24d970283b3068c17a41959e3a2c220bdc41f164a176c2ee8e1680e30cc40b080711c5e5054407812501ba465c71683d911da019c0bd81950cde0762038ce2f282a203c1d88e250afa04548c787a907121d945ea874080df01c4037868e866345541988f168f0702dcb2c470f8e1e175c2e78e1a8e1f3bbc2e98e188d8b37fc53c463d966e2dbc5e543d782064d9a03dc0d500f50cc60b0918f22b611ec23c84730d8a1f24198863d22b61eb423984790b5e04146298c03076e0ec440787870f1a18fc3878b6b07ae01fa387cb490f5a2ed460d87cf12be206c03f8747226e343a198c161231e03d48ad847b0d8a1f2409284790b5e045421984970f521c3c11e87c3232e5bbc66983311d722cec71a8f231a363594080972286630dec8c78d8312921d243d68105072a1e0c1988b6b15420f5e3a3909e866308f41b48b49020a1f4c4af8965114a206c40e8331167633e41eb85e724161d1c67d9665213a2a3a198c81b114a1ef419887b90b261d1c5e647c386f60da43d68b5f101e3ae41dd90b916761f0c668470f89a6463c3d4838917da314c1c487ad101e1c3a3e4c6c502c2456c239847908f6463c5968c390c7b1f2431e91972dde57fc1db83b100c21e1c3c6863f22d118f631e96ef232d1f268cb96ef07620c6431ec3b70c7a1f244074c39a2b611cc23c85af020a314c1db83b118062d7c91b87870f1a2c3c4fb863f18362ed461c87ce96bf568c5af831e9807314c1db83b10632300a629c0632125300ea0a880e965b1b140b0915b08f211ec2d7918f06d22cb41bd8c03232e48dcb778d8312921d2458781050fa630e64af88a5153e2b145388ab3054a5a22601d18f282a0dec4078eb91dea2daa596c161022a463c1c48b2d17db58745eace2d2a192cb6a0a838909a61ea4407919705b25bbc1dd46c582c204948c786c5165a2f544078bed076d2cb63d4843322b611e4b7a86c509a6463c1c48b2d101e0b641dd8bed9efe5bbc9a84bd5a32e5bbc1db83b104620c643c393ab12912cb68cb8fb52dde275631082308ee70e24387c2d9077505868c781608dff07d41bb90808873104c20683c4883f2c9477485df1c3107f618b806682c3134c0b08f61024a4a3a0b0c1fd02c1098e1dd8263076d07f6778829f03fa4f1c0a08439014107f614e829f1de2019c148954f0f52045407a84b31c5e389440483ab07321c2c37f857f0d4a07f40b282f5083e3b4c5928b6b13ee2c4c1a88b36883f38345b58b3b1de9058678b8161076e35dc71783bb04c711ec25984b90db64f2c0338f892c820c5c137838882c3202408a8ef12a9e1ea421986db22b62f543b981611da62dac09280dd04c60e5420f426381ba3b4c2d786db08662024aa787a907620da41bd8ef50f861a941338ff71fd22afc1a68b2c82c3456c21987a90e1e11ec25984b90dfa0584033826303920e54135477397aa3bc4aa787731da62dac4ea8395164a2cc64fb8b31151e0d445304b31869a0d3c52e4b259dde3bac2f08e1a93ef567c56249d59de2553c5ea87731da62dac8ad85af0db610cc404811509a61ea41d8836913ee1f0c352871903fa19240b487410e921f4c4b0895f1206206c4ea834d069e2c948ee8b308f871a9c3e18f7115391f0e3a187c293ef0da48ad85af0db604144fb4773a2b61b6c2198809022a134c3d4870f08e612cc25c86fd02c207f40b4816500ce190c13183170ee52f565f68bd4883f300c381863d1b0a12140e48f89063e107c17282db09c5300e352871903e65b9cb458e6a97db1b6c21987a90d6a38b49ca86a497ab3bc476b8e0d1676553c5b5915b0b5e1b6c404810513ee567cb5849f78d6a27dc38c8c530c921f4c4b0895f120622945ea4b3b8b262c945e6835116752c961a6834f16492f565f6872725122f543a28c4897db2fb46018c3921aa3122601c2a725112fb65f690d518053fde219848f07ce0fb403388ed03e642a27f4c6db091e3fdc1ee86491fd21c640c1869704dd4a2686295c906693b5e8ad86db0866202426987a90e1e11cc25984b90dfa019c0b082631f120c5c32196d90ee5098e1d8826303b105860b08ed69edb1d2c963877a9deb48245854ef19e2e40a40f68ed791da38b61e9919698331d543ab8c188aef1b347b685769c4b38947164e119c1a3b4a707ce0f1c21387670e8ef10bba3bd275cd2891dbd38be71796349aef4a7c956432b865624da67cccf91d7235da708ced71c22175c76e4ed39dae38442f08ed29e2b1ce43c94e2d9c5a4b0c2eb85d91e2938b67168e330baa389a714d2bb0f2538967128e289c1f383c95052e782c2230a706ce0d0bba177c76852c39e36178479052ad9c6a3c8c2eb8f2a9e2f134c6f685829c5f58bc71885db1c5538a678b8e291c5d40a63d49028a53f4a7c9564e258b9e174c2e88e249e2f) (ReplayFast.packedGroup 6 0x982387c20910625aba2eacf8927ed15fe06e8dd88afb3bb42ed8ef689e7105cb6b448184ba0e2222ac0db0e22445a229ce370baa38aa198ce5d0442007446142b397164cac93040dd9d5a0d2c1a88ac480e350541598071231e4a8a038c2b301ba01c48c78c6106624084922814115f22bec56d8ae715022aac3aa84c90daa0dc43eb896112be3fc488f8acd013e2be454b83f30e8e0a9465d893686630acc06e807106623c847198101024a03d468c8dc9017a053c42e885f213642ac6068f0f1c66346405e8edd07e634643d581ff03de023c0358d630d821202205c1ef28cd0cc61598113231e0264198904f23450cc6038833115f22bec56d8a69152e2a041f987550d621d1c36a93228663102c19882b2885f1eac143841fa1c208acb7a440ba4ce0aca1f9caf914d20d4454b4331a31e0262159c0dd05660cc49d992a2866303741f98ed905660cc40388ddf1c26040465d80f51b52037c57c8afb15b62af45348a9702921d1c27981df10b6272495543f3866201c425743318566050406e809f27660cc4038845485b32334b2a42b385b20acc0828071095e0fcc4148be716ae0a9c0ef833320d225642058f5118c5102e7a88c4e87e701c416c84af01ba0fcc21d82b3024a514468193c31a9d0fce03882d90566037495184af06610b6615992a301ba01c416c84550663026476e42d99cc2027c363842f167651bc1988c328567473406ed41501ba37b2131c41b2e25037606e85ca82d30ec41db8319101d03768aa80710e1e303c257812501ea15f42bf810501ba05a413182b30f86303c5c68712856712bc159831908a50ace1da82f5101e00f40e38b6f1f6a0fcc147841e84c715fc36d8291210a50cc259848f0816465a0b4c7a9020a01c41cc839102d2465c3cd92130c3a33441c44169895e114a06ec0710e1e303c257812501ea15f43d48263232e03741d883b7101e4cfc3c383190f1a0acc9d5816902ce41e44df82d928ea2e3216cce8d1b4e3b1c6808ec51d9202fc61784092d09037609280710b5e303c3878263232e04542be87a906d22c941dd82d907121ba45a280dd2d1638b41ec88ed00ce3e040f990a915ee121462a8b2c968b0da416c83890dd216bc23d8d830e821d24596cf5d15f52c961b48b2506f62bec60c8f5c964b203c5f6838884c7303c387810500e2098a229d28515ed098e13183b710122bdc25781052509098e36d85af00e20da422982630a8b1ad438d4453895e202457b84530a891c3e2e581250e1d1c4ea198e0b1d8e352c68080bd020237c2387c70f21ee0f648cb470f846238b40be88ec8e131d94a02454596ca3112257c545095e0d4485d454597f62f441a78b2a895f2d8c1a58c4288ab2af457c834d152d114e3a58f5c84d31d1c153845280e350540384003a8365ba440b883f0006497a133c0012079058607f80f91b3901c607a807080f73c8c6e584f91e2101c603d8141168a35dc71280710e260eac6188b5f101d01c603d8141168a389406a8d7700e2115403c847708fa05841d88709181602c493781eb04da3e242598413101e1dd404c8f211b923c3c2a28f0282c32d146bb839500f6050422a80711c4a11c423e807901aa302c058826904ce05846f58e3319a6372475e96b51cf505867128bcd02c24a0a22ac07b168a38940388c0b08aa1c2404c8deb1c663c846b180731a6a2f5222acd77072a38946bb8141095e43d404c8c31101e115496744af9bd638cc6b18cf900e634d4b2c44a9818a4d5a20fd04309d90fce20f82f51f6a1b8431c848e80f701c4592807b168a0fcc07a8e251c1e35dc21d8125183612a438784af0e260eac4078c0b0eea33e47198dc91d7a02f41668b2d02c6082c0da8e51268e39ea257c7091c4912a660d8d77072a0e6467c8cd304122d345968e3287e72d1403d8b2507e6389425487091c1e12bc08993431663008c80291ce895f1c3c5b5914516610fce0928b4500f601c46058d771c4a12b440784a9095e10a41ca8bb506ee45cc03383db1a4613b424a84d5259219941f94bb5976a10eca2893c31a6e17746ae4bcd998e17746494949816e506c6034709895a0ec41db8949101d01ee5928071168a35dc7078e2500f62f3460d8c030226302c61c80cf08e202c41bb91672d464d0c39f8709004610e42624c399c663c8408080bd1c4a35dc6b18c3900d60824b2e8cd3047a1c4c6294c0380e251446014cd39d423a742eb8e0098072d145928e2500f62f340388c0298732d347198f211ac602f4080806b26c2051260dcd191a26175c6744c039816046c7198f211a32358c03480bd17ab0404b2c4bcd80e202625dacceb0bba34525a2c0710b952cb6a179218964b01c45a28125165a01c42e58d77075643841158fd30d822c925bec73909d92d1e1b790c4965b2cb40928071168e203c5be8b3b1efe43dc96495ce96771b1c8708b3b20292df65968071168e203c0928b6f21c208ac7e985cb04564384a288495081a41cc9d183f30cb21e625b7d6ef16bf3dfc9654b478b9635da5a2c5cb1c492cee0f881ed209a11a2596c07105361aec59681ef20712cb614d86bb164b049411b81f10235252625784a91f011c3e3878e1c8f932d1c3a04331882611a20bdc19f1611058637496f480e33c5c1988e2f00e20e540bd8e250afa38440b09415072a0eac8c787a9101e)))) (q (q (ReplayFast.packedGroup 6 0x83e358904d28b6083a866c3b507760da487549b5936a25c44b69607130542ee01b910aa1731b9498f50b5a1f6007a857c3db0b52461a854c657219a4d1c9fc4b638d962d8a619d4c9007630ca306c5a70c193f4e1bc87f72dc23f4a35ec6bd2c5542861b8875729f5208694892f31041427e8298afc91f31d8c472c4d10e8112a647c881d11ca4d3c2f285e30952142284ac7471ea20d44aba50818e8e0d34a0182a72995210e421927ea0f351440a0504d8d621ee27efcfdf1611228e3aa88a30b6e132485050398ede4e7a79bc74d09e9119e2d2842908ce20342d284290d721b6c82390e91e6e034ca035031a76e4a6a813c5e1292d40563a1931884df352c1374ff78b6e2a4a7efcfdf15bd3fa68a296429fbf16dc5754fd386f2480a362c6c52bf22b1a38ac6b50cd21c527dac105236d3e9e7f7958900453e6ea2e8471209101be03792f49ed30d641bb905523464d0c0898f6922fd3dc61f5917e99a31b3c6684f61acf633f2493d4eb124d3d76a2e83889e431ba47bd4ce589a233942964f0f878e508a781c1e322713bc6b5b90b29ddf031c9f24eeba40e1efa774c6970d3a1c523b9c773076d3b66219949897d71aec0f78bea9daf2b8c2db8aee9da72aa41b88a7e9d731d0cabc89531206255448e86a929ca4c247de9485294e00c40d9849d1d713b2621186a90f3a55e499091e512a93b1e3b8931097db1d0cabc895312061e74365864b17da4c22762c74d1d613afe541836f157d3ae60818d009d631b2caae4eadac7e2c3274ecaa1161a0c1455a4e8d95860db45584e838e961d545704e7d8e961dea2bbc5b70aed09a61a682689cf716d489649d38daa274a596cb2d091917560eb85d49ca30a9472844bb8b4a12ea08cc739023139be05a928a885f0d5c217431181f60c4260fc0c3183d39ae35d96949ccf1ce48f04c278e96309a205c3570815058608081609cc30b6cb54472d8b223f6c816872108461cac916856e85931cb416443378bbe0cda72ec3ad2e3505ce35581729cb3009485a4e5186e25bf2719d34329712fae3d58bea9c5b0fecb424d45837e599a25dc6bf09752e5eb6d8d44972b2e545cb42078e76081a188c1b5062136d640696c499df009c6774d938b523572608c0db083251125c9cd931b6a42bc2c98a108e6330443988b928f8f1f1c5564e1d8dd256da6aec05f00b6131238dd1090ab5151636c854484c3120c36d847b04c21c6a22ec45d059a357270dc0fb01fe35f270ccef5161d383eb868e0e8a4b149407b4e17960a14dc56f4c2d955e30b45604d7581fe35d24dfc9bf2e15384e06b82a09c232e145bf85371705136e35a84da9aeb03ec0818d749c1f409c2e54b37966e1d443ab8b0c966f2ac43a58ab488df2cdc55042ff8db61a94237871a85f30bfc17c4e0585ea4d140d34df79bee38123e1c7c31bd137de1678df6962b39c458a8db29c1b3b7c76d85db1da9382e032831e9bff559c54d457d8afa3bca6f8c7a9086649426ecc121003d37268e4831e9b772a1457e8f9b158136c65308a7314be0394537422b845643842474da787e25c026cfcad715a62adc0728aa49b3b2c145578b0901ca2b026c1c74b24ba1df26b8c1b72d19309e3a88c269adf06ec0e18e569abb0b4473348858a223782418d48d106233b2438c1b3048a464c0c788711109353e1238e951cbe09246a34d4b8d2e43723efcdcb1cfa3b04751800f1ac90b2e3ef82cb1b3d236e1de83f7271e0f8a435c5dd10d512962a088db094934de39f852e984f1d346134d358ee2488268ac02f1fbd15462a880669a2735bc6b84d0f83a20602680c4050f1133ee0e886bf29b933e62da925926e5317e29b9118845f435411789410cfa317a675d5ad21a933a62f18779092e1924a7349d386de40c44e94cd391f225948044cd184f2333a663c4c90b62481a649c53729c9319e29b8c638e8a4462630c74b0e86282a62ac8092aad313e86b92fb2d81311635a96ca892344a424847998cda4d4420a8798988700d401d8e588aef13242bb4bfb8c962fea61cc6170da62812619c76f29924e7c1f68fa6985f05b4a5f44bd86ae551a233c4bd0d72119a60dd00525fd30163a18c050e8e319a60cc6ad04f207741094c158c2e3a0a2bac7230ae9303e95292b08e6342546254729901a248a344c7430ef115d639787290e621a242ba487f90fe491a603c74b29d92446488948498070a9498d4bfbaabe244466c4beda94e0b1c2784bb58d7e2ed25f3c7f72425132e30c84cb126d2f5648886f097a31b84a3d4bcd8e761e5a5dac3db09b50bfea3b82fe971b3b6c6d584f71dc11a263d1868897170f4c1e2953307ba192449e4b6f8dba0a445b2458185561604aed4b6590124efa5b1c64b1fc113d635487430d9a57cc991895512a62464481864b127a13d43bc4b5f8e8e479a4a1c743262e491a145c6dd051651aa1e1c36f0786250a5abc3db259d2d362d58f4d168d2d167588b451b6100b60168ebe968b0b3c737400f8172003a34dc6950d361c5259cc73b0f292cb6b0982c0964b36ec74a49c9a2e25b5c3ca49bf836a06fc72f4831a91a02d469d482995de2aec1a68a948bab01942ea4711839e0602229c4530e211f0e60a8dd28e2706fc97a44539672114a388cb391c611c3e05f81bf0e1d19a6335866900cd1c36036807319ad1c06238870d0e02) (ReplayFast.packedGroup 6 0x3a6c2ff8e9f0bde3a9427b8e030b9a3d86094813b1ec2376a784c155002204ec67e81551c06031407c80110b9a051c42e909b1e124f5c2758e969e130554008806d0252376a775ce9b080a376c0978cfd1a1a01b422193e69c7704746ed40119c06004471d85f51dd63a7a71dcf090c29004670180f9005e3a8c2e68ea50c1e18440088e3b1a8e033c2748e9700520494093963d19fa06bc05e88a1088e42cc42e840307ee426c7538e9924323e546bc4e3b81f23a8c71d885b214e04949e08cfc9e13380c07c8ea31d361844784885d213642c46ed8fed1a8e4fd48114fed9fda03e47518f0910c2233406285cd0942110c81150b19c0603e47518e9b1e1221844668611018a17348588d471fda1284274843f1d2d42c606280f925323c22008ce031bb63a8c2fa8ea50b9a158400896ad05663a6423b8d468023037c07c80b71a8e11dc74c85012cfa00449f150939a1a01b483ec44324f6024283cc56100da5862775cea30bba41f467e81251bb611cc74c83fb09f210da5a0c4ef11d51fa67518cfd0202177405e814710b6429c3f48ddb168241e474d47e98fd2366407a84ef0a463bac74c47e9820233f405e814710be42ac6068e9910b6429c24287e881133a8c74f85dd1d4a02246cc84f7024e049467e80bd114223ac42d885d08121004423909b1d4e3a5c9aa8621001a35e404740899d463a7c2ee81430c1e266c653812501e603d467e84ef017a23ac204840508020fec7538e9b1d2e3a641e0852108ea18740448f62a0fb040475185dd017a051c42d90a720f311ec3f4503f88ee3a62811c12519f93fb61fc97389f17138c74b4f2f818a02dc74d8f2388f6351a775c03310ca04940948cfd1d46009405e85dd254e40fa73fc3fb1c9711cc74c4865994e040407f80f91d3e3a2c6cc851381e6116e07a82e705ba144c3a0421d994e035422d8e4b2b02087431081392529087665380d508b6104c725900103da087471f945d2b0207fca94866b2ca6397c8588865214e5c846a3812f024a380c6ed8e55816e4982725c6b5235138ee2e992789c5b105c0468133026204746bc8e3b01ae07548949715208600dc2748e2d1a7a39546ea8e4f1b02392c03580df07f613e4b0c84371f46422cb794e2d804a082c0d88d511d9e3b6c6d58edf1bc201ac05a83fb01fa38b4a1e84f9250220ccb794e3b9c7a082c7344db79aca355c8e08d5a991b077413c8fec97ab1b3c3258bd52abd31064b18961123a240c37895870ef130f62cf918e97eb16a487b8b3a97932ac40c58a8696bb1534a404b4188864d6244ac85b0a8201440a347158646042a229c0df05a203aa20aced51dc2176470a427f9a820b3c695416182c22fd484284b3053e1b941cc871482c30e6487d837d01ee2f245a08bf507220e341bf8379072e105461f8161187a171c6204161873243ec00f839717ea30fc1bf839116822f245ae838d06f2058456c8ae715da14dcafa88291db505861cc90fb003e0e5c1be8bf5187e0da41bf839116822f245ae838d06f21e9c13b845320ba16bc44a95f504fe162c04c843b191a41e4797814102c259d408d84e300d243f43c1857f1aa13236069809f054215fc0ea950a84ff323413f8af915024e8454b4c8d94fa2a4c9d08ae284ff4a1c29b8ebb1e460c1413f4895950e2bdc36781e302e62b4c8938b0b0b1e4e8454e4453873243ec1cb837d17ea30fc1bf839116822f245ae838d0ece1f8c7c58453150e2b8457b8aff0b62062c73f4453803e3d7c743845315f22a5c6db8a8088a735dc22985a927be424c83e840d112a175c793489595ba16c4579441596ba09dc54284150ece2bf46ff8894882b43ec81190ff15d62bd470b8415191a29b4afa8b07069e3b6a646cc8d244a2c1a646c7ad0b1e38ea20ac55b231210549a8806296bb43ec13b875f246e45c45ae8cf121ee007c5838a6d150a0d3c6b5836315f93106372902328c24d3439c840d2286424a61ec3992cda520a3f3c6e529061f9c6464bc996820dfc1be8369188257f45e48a771552163c9d08a8c97930df41cc8397179230f45554bc998822d041bf837d06d22abc3548eeb170651645e44eeb86fa2abc1cc8397187d35fe3548a771a6351645464c3fa1f6170461f4c4186fa0e641c68f5f15652d061be837916822a8a61fc01f1e8530f62d38c35896a17043084b4187220e641bc8c3f1a6235fc87087f521f6428c2e385af21ba2d046208c3517a6476c61e83510d621d743a384c90b1e3baa86ec75f21b943866988c3f246e1d7c1c8839906f2311c87d90dc9aff30fc5fa839107321d7c6bf50dd803e1e5a6bfc7950f2e107487b4d3197ea30fc1cc83910ebe2d7261fc37915860e64698829b187e1eb41c8838d151e15fc6bf4d31987e0e441bf837d07320de41cb83691a613d0e2d3860e9a6309dc5618a7915821aa44888abf1a6224ac6018a8e9a6309dc53c86a912222afc3b386df234a4374367898112fe1bcc37a86490ca619447a18a8f2e220c146d28e091a62566a488c9112abd437606680b1090a00748c24c3f871a0e641bc8f5f15892fd61bc8983071a0e645fa8c3f21a30d344bb4c3f9ebe26ba5fac37f04ee30fc5fa8970987f0df44be4bf5ac4635ac4d04b5da2e2421259ec74b21a212d432486150a6a1a22594cb5d16520d441a68b3c96bb30fc5ae834b17e9)) (q (ReplayFast.packedGroup 6 0x358427f8505007235040da80fb18ea137415d867b09ce04c45af8d65066e34ea09ac0371a5600ec6ac84f91ac20c043b287950a02359c02d85f50112494c22a86fb277d022601d8d59006e34ac27c8d6109de14046b385f52cd21dd401c8d41087602246a480fb036a09fc2748d5707ee0ef41e491251189027644c830e811313bc27c8d610f2259a2008c40502062092005c00b1d3e0224701809d1b3204bc099811d19fa3a8c6ed806d00223a9427b85612c3100460448e0300223a6c0978cfd023a376c03681331d4608ec0058e9f013a366409a96191f46212484d821d2de63c8a10ec0891c06004474d809d1b3208ec0058e9f026a3e8c42888ef181a392a09ac0891c06027410e40118112380c08e81331d46002c74f84970bb63baa005c00b1d4602240998e0280170224701809d1b32002c09a8e910022036420c8f911f1208ec72f82d1025e04742748cfd1bb63a5c0368323088e042c42b8859109620d4075804d012104d60058089073e380a008c0891c06144c00881351d36174475285151d3213bc2219391106d004674d80891c0608ec09a85d11d4a002c00883930566172c2ae90931c750ace2c5907b2ac6007c468854515d5002e0448e0304763a2c159809d1b3203ec09a8011025e047467e8ddb00da002c2b0858d1d4a0fcc27780ed1092426cb7980911a8e11ec68643f38aba162c2e587c5003e2342005c0891c0604bc67e811d1bb601b411d810d10b213a441a8e97088e4f5c9f98e9b1a8e002cb1e42b3811204c47014225adb625f209ac0891c0604c4008899b026a3a6c11280891c06036420c806705663a2c0e781d31af229a2159c011133604d474d80891c06036420c800b00cd0896044812f1c0504d60448e03026a04bc74884970b16004467e8443159a4aa48958e5b07e504d624b858b0112380c00881350b0a33f2044c01101123a7c1598cfd044a3a6c29c858b2e3a16162218eb3159914e63f48ea2844b08946ed81291d4616142e98ea508f6351c1598cfd00d602f44328539215a02422c2c2251bb6022474f82b319fa02f44328011194e051c42e909b024e17bc7328d990a724fcc2e28d4709de11ecb3490a322b634ba29ccea3056633f40448e9f088e20da159c8db044b089406280b71d3614e46a3422581123a7c43285851a8e01cc3f48ea309d23a5c3da8225028e04e442e948b19f908960448e9f020a1fa42748e971d4600442e9971d112a3a9420c96691bda0acc00f914d044a5c4c8e28ad08f6b1fa475185851a8e21940088e910f8a0acc3e2810513365a0c2f78af906d21ed454b945906a22af45348f39202e0262159c0891d3e04143f48ea30b0a351c00885d31d4a225407a8ded1b32007c15988d18aba163c04c9083160d22563f48ea30ba63a940448e9f09d23a5c2c28d4700e6219427785190a2a366474c80df01da4a041de83f7109216348af47e981122caa2c2c0891d3e139c29c8e9b01123a7c4328ea32e3a13a44318e968a73022474f8105002211c423d8ea509ce3a8c2c28d8e843b366423984f91d310226044821d11ce376a10ec53901123cbc43288951d461fa42ee968710be42ac85b8e97043a5b8c74d4895827633f40448f2f112a3a4443281050286051442e909b26ca07fc6bc83bb0e224ad47af857e8a7322544688e2d1bb614e42f74e2d8112239e09481250fd1234644a908c8a7300443ba80891e5e21949fd8d9911a2265c0a393cd26fa217c29c82c5287a06bc18f48d181be21942ee85371d463e8c09d884719fa216c7d64895811204e409e87e88a4323449304089811213bc75284f71f29022675285d710ca022474c83fb11d6150406280bd11ce3a6c67e88c9043a4f6c74b40898a6a3a942eb801115b602247b08d990a42004465380f3027a04a492b93b71d22376cb958abc8223214442388ef1129022675280111d46022408893cf1bb530c61678b4181f2498a595c4e71d3d26fe019802907ee42ca46dc1251bb508760088c310db6087241bc4e91d2d002e0058513825e33f2005ce3b01b2002c8ab8513047602740368ea71b3203ec18081af002213a42758e9f22361e6c751840915ee173c752847b1a8e4d7458588590b1e0432289c08d00ca00440e896d71c7e397c08e8ddb00da13ac0988e2d1d463a4411882b9165620dc2c98b3280173a5c2898e971d4e100c04e8d9901f604cc7518e3b00da06bc00580b51a8e11dc23d8e992cfa3a92289c08d00ca03640e896d71c7e397c08e8ddb00da04cc0988ea31d2235e42239408847702746cc80df1c75027604e823b02620ecc17580f2847702747458ca7023a08ec07a80f31f5204bcb4e813305de33f474f8ea31cbe26fc01885131a8e2d0446d8d0d08ee11ec2688528968310141fd903f1d35144e0818ea31bb6004405a85131d36236c73f8ea5022215842e78ae691b7040c6538d211f15144e05a802521b24fd211dc09d02620eca04ec011194e04746ed93fb1d2a144c74f81331d4604c407982dd06823a441918fed1d4a4ffc74c812f19fa01b407a84ef2d1e3ea401b815109c63a5c22383bd11b608ec5a0809c9fdb173c55e4b41a88e3a6a008cb411d3e00446cc854901e92d060aa85350b4e1734701860f0c2a3cbc73f8b4100223e5607a8d989e13106cb6b45ff83865a322f7c143076d00460aa80111e12) (q (ReplayFast.packedGroup 6 0xa1c4658acd04da03bc0c183df21bd08a63b8906103461b8c96d81f707dd06c657c8abd069a2bd455581b121b6500457d41b195ce2be457a86a9036207e66d08a8083632be457a86a91f0a0dfc57b8305258a254c44689032956529c0b68af31ea61b0c56685af22624672077c49f2456361a04ad3d115b5024e0d881131336024c1ae8fcf012a2bd40779343004646ec08b8ae724ce2b342118a9715f21d1c04c810526425814264894d15b6404c2b985af1ee1025654b80931f9e2be43a381b1022e266c93381ef06ba1aeca0895cd2d46025455541358b522cc2049ca9714d207e455582a50362045c573810506b208a491b8af90e8e0d44358813515ea03bc9a18273012648143fb85af25aa09946878f531599024e54b874713362bec04987570d9a0dc49918a810b5e3da2139cae70f422b6c7e992a30b9613243ae8afb084e32ec8bb4135952e48dc57c87470362045c5738113020a266c40496d104e6099456685a9026a1dd43d588f91856413a139c5af19ca4a8a114c22914d108ee01183d309b508a61ad81f915562a5c57b8305054a425457c41f9952e06c4089811713360ab41ac91a314322a0434b81f9235e41fc60d8af90e8e0d44358931315ee2be457d874b0daa4c8c92b92a2843f108c2bb409595f6025454041b183620d6c57c41b1952e06c44cd87ad0e8e087c1ae81ef24ce3d9c8b58acd013203bc1568af515564084ae68a8123662bea10fc1b106b2087c57b8a6920422a040ee92b5248a1ac43d68a9715ce266c5da8acd013247cc4aa8c3915e61d8488690a901de2bd210fca6920422a040ee9245256a1ac43d68a9715ce266c5da8acd013247cc4aa894d18723cec579910d06d20de46038afa8363266c61e41358b9640ca077caf901120da44cd8a9706ee0de41ba8c3d15022bec55580950126499c1a88a68812b2be456680992365024ea7494010eaa2aacb198ada81131d1c54b4003805e02ec00140058112354400280ef1a91022604a8d3b025e025469d803b1ab200e46a080371a56006402e84dd19ae009408e81331a5a359438680df0112355c1fb83bd088e0f2445e88bb102220cc0ad8093251a34f2044c0371a56025469d811d1a5a335c0028d490076356401c8d4109ba02242748d6101fa0ea400582091cb1025609a8d3d0362335ca46802500ba00640c081ff006e34ac07c803b1ab200e46a084dd012a355c31084eb09d235a46b28d61036e13e4435409580763564044802509ba0ef4b5588bf1176208c4198fab012a34b422381291ac906c609a8d3d00ba00640c0803b1ab200e46a080371a56088400581b30186087c044972f1aad04d609a8d570362087e01d8d59006e34ac09d8125011213a46b28d2d1ac213e42ee8436836304d46ab80391a8206c401380371a5603e401d8d5909ba5234275808909d235946b084f90bba1e2209ac0391a8206c401380371a5603e401d8d5909ba0fdc09a8cd7291a082c7fa8823088e426c6b29365025234b209ac125007635641fb80391a8206c402d805d00be04d4b9480371a5a00e46a081b1004e00146a48d2b274a030c00583911aaa3d9c1918982826b00dc696803b1ab20ef41fb8d2b01f200146a480391a8210ec8cf83c9018622f4005884708a60e446aa40ef873e34ec0028d490072350401b8d2b07160e746aa8c1f001502261fb83fb0476355a002c9770602006402e80891a7a06040028229044204bc1dd400599ae001401c803704fe34ac07d81351a7604c408e8d511a5a1c3406f80ef1092426c42a96af0e2a002c1cb8d54826b001401c803704fe34aca468f988113001401b8d2b01f60ae46a881310272049c09e8d3b19ae52346968d650e1a4f3428892811092163428b4005807200dc13f8d41036a34ac07d803b1ab231d463b84dd09f2140428284ff1ac2359c10f8135000a125c2fa89ff09d2139c6ab8d6507ee022469e82b705760ae449b8d51121604e466b8d21291a17a2044c4ef006e34ac01d8d5909f235842808d670bea59a402f805b003201740c093d9218e1b0404482630e6908763ba8312800b356c01b8d2b0076356427c8d61007235040da80fb09ba13a42738d571b6e22fc00296a719ae04bc69d4135806e34ac01d8d590a02359c27c8d61007235040da80fb026a356c10e85ed0bf2359469d971f09d21e046ab421d826a00dc695803b1ab213e46b084ef060220f43ba87650f2a08742748d56826b00dc695803b1ab214046b384f91ac213bc09a421f806e34ac01d8d590a02359c27c8d6109de0acc09a82b304e6355c01b8d2b007635642808d6709f2358427780391a8206d402f84dd1ab6087c2ad85ed0bf236dc69d88bf2d4d0ace01c803704fe279a09ac5f5026a59a2139c0371a5600ec6ac84f9047713a46b0421f807635641fc803700720c0417a8d2b1a8206d407d84dd0eea0c4444e8969043e40ea10ecd5b006e00e418082f51a5600ec6ac8d41036a03ec26e8029043a0c4444e93ef043f49d413983971a750876014803b1ab2356c1fc80371a560c0401c82fb055a260c17a836904fe35040da80fb002e006c26e821d057234f47d98de52e6a09cc1108cd6843b00ec6ac83bd00520fe439f82a3007235040da80371a5603ec63c84dd1aa2087469e821f108a09cc66b88230882457a10ecd51006e34ac01d8d5909f2) (ReplayFast.packedGroup 6 0x4c9a1b3c1dd18710ce601d8035067216bc24643398672006c01d80350db643b40b085e88673006c19c8f49135e0da4823803500760b042198f490db643b4b5d8367247e1d0c4af881b0b76123c5c99201053626f2247c03500765aec1b4923f12c2240c2d3848e8b77257c40d896112061d0c8ee8fdb226a28e42c5848f82aa2cf21b3ca3f143a3f6c82987d30e92315a19cc03b003600d43338b2c833700ec01a8d9a82472bdc50a9133147102564d489892266265200dc01b012a1fdc4d440958bd2066c2f687ad012a203c7f189a7024616a43e0412386ce048a115c97d06320892091c5af0d9a5afc091895f084e1f3c5148ac9225e289a091c7ad17263fc440d95791b7a1c944f989eb222627ba04ac01b0bda066c7f185af0ff6202452b8af7007600d482382c1143a10cc51f8fdb225e41b43e783690daa06c44f1401b8bda066c7f1801b0f5a1dd440787dd0e8616bc01d80350b8e1724247842917260254abc8957103a048c50a8a39226628a2091d6230246285c6498ac88247126c7de95c11455025650d8a3d226628ba00dc5ed0336006c0d887fb0eea08ac09180951369048e02d803b06b216ec1ac87c100b600ec02e812307621a8450c831e84571fec3e081b105360e944da812900b600ec2dd41b1807200d4aa240958ff60a6c3e08361007600d409d822a803717b40cd8fe307320e3c3fd805b0076005c00d80350f82162c19c85d12b525bacb5d86db208e1a8438c8e0f0c92138404a85351306016c02e805f27621d2c0d845d1806a00ec01c8e1d07110ce601d8019006a1bfc1ba83390e9256c461343398bde1f042c583690e8616bc2f4920b13d21a9c35785f10672383c2e885350b521df44fd830513d517c602d803b0d420d122f7c1290f8117b640089ae8ba300ec01b873b1a6d16ee350834289eb17b44be44a1854e274a1b3c59f0f81066e27a819b100a2034527419b901613d42e88fe30b7a16ec02e819b0c5a17bc405805f0dd619d427a85af20a6258c48e89190da217dc2f885cd2b1a52b432585fd290a1bdc33e86ad0d5612845198367138112861fc86810176128446c88fd0b2e460c4ca45fd807600e401a82771c3a17f43408245100a2792340c035006e34a427c8d5e8bfb201451944f59fc6066c2f7880b0b5e414c4b0890312c6247448c87530c5a17f42fb85f10b9a00ec01c802b006a00dc02e805f0d021bac35486750b7616f437d87432b1a52b4a53864b290a35d43bc82771a66387427a83fb13b225ac91a8d3889eb1d0c48187530c961de4a5386d10f3e13d427882c7056a13e4abf8d7a8df71aa48298963123a1b4451f872d189e2872340cfe3033617bc2d790530d0216bc2dd85bd145e289c8238fdb141d1a067f1819b0bde1b4433d89bb0b76203451e467b934e181e82389888bdf1ff42f4c05b00ba017c9d8419b901a202c7f185af007600d44d096230336295c2dd85bd2dba290c51a8a252266201452c419b9fc617bc2e885e90b5e00ec01c86e10336190c324955b12c2240c4028a012bb227e22f7cfe30c0e1d2c2f746078b5e00ec01a8b050b765b7451f872d143917be7f185af007600e401a85bb2dba1b840cd86430c92181c4b089030bde25da303d55b134d17be3a1877b2bb2559c4fe872d13f517b602d805d00be5ae49d845e9900a293a2e8c80514a916164d4898921a23cf22bbc549217515ce08b82968ad31d6c906454589ae1ea43b187408a731d2c97b88dc8a2f538c58344bf89a212fa289c5370b6213246318cab2d4114168a087a1084607747e544db8a6e16c48a0858d11ea404c4708907271249a224fc4a912ad12265ee87ba87e710a415d83f288e31b1c0f686a488a700d401d8fe32c4e35721f9d0d719f63d4a1f8c3f123190fbe3ae83df8b1e331a1adcc4717fe0d2c5b34337a58a45b46314313823a01c2188c59f24650bee2d494e08577027c2d489d6856f248c80f84710dfd0ace2d988f712c61ffc2b742738f4e0dfc83381eb050e122485e823284cb167c82f41f98dd209c20d8d01512861abc4db40ef837e070c37940958ee259e47b140938a9a007a044c6bd152e024c55e809515f60224540836f15f20a9c1a680ef0fa1022657c81b10112025457d81f916de2bda0fcc6b5159a1abc0498abd0f4603943a1874b1556533457986170da22a5c153834d258a2d7c9f4895512a6131c2d788d5123207e4324953329ce0f1c24b942322b62b9a0fcc90309e23b1c56d41b1a2f6022204ac0892a1e2a5c55595fd012903be3a38093157a0d3433f86af065a2b34453888d229d025657c80890e8e024c55e834d0556025454089f5114e223407786af229e2b32077caf9069a1d1c0fc80958ff62b9c148913d1f0616bc56d915d21062b32044c0890b3e2be457a95fb15f602547ac8ada812b024c55e8a970d524b144a68f3b042e109a044caf5152e2be4044809303622a5c077837d15ce024c55e82a701121aa4962809515e651fc36f86c31b2e2bdc8ce8093157a2a5c35492c512aa2474573834d011213248ae874f159a2d7c2d48681189d02564a987a32c1e0252077cae701262af41a682a70d521e8c4cc899715f61b349628c7d12aa253454088d51232247479d837b2ab22b6c1148af30c2e1d4c8298b5f099e13342b4856b0dd21a3c30381db03d2079c534881323d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c001801b0b6e263a00dc9951eae001600b898f0006022400d8005246e26544d791990e8e25da00dc089000600dc21980350b6a0004002801b1342414c4af88a51036456c9e48479020a045c4c1909d12da00ec14d8b648077269ca018976807316d49b9909e806b005c4c74005802e263c04489a9000616d43aa801700021f2c02d805f0a6e00d48ad859f1bda045c01c800523161312002c0030f96005c8ad859f1bda00042d184ad000a00ec4a68585135d00ee0018f3b014a1f4a01cc0030002125c2f1802b120e1b3479d87d3134e02944c140358a6e000c2da87550002125c01a85e30056242448386830daa1b347f88f3b125a1f4c4ef8a3d06d206c201ac0010d7a2e4c25685370006005c00096690f96203c6648e7b08f20fca00bc035002e00de02089ae806b005ca1689ae802f005c2bb801722b602243d6803b006e005c29585350006000424b805b007200d402f807500ba13142148ffb092a1b244d087532be200aa02ec00300ea1eb401d8037002e14ac29a8001092e00e47fd90471726178c7ad805c80eb16cc4ca405d8006000424b905314762f7c50b40418002016c02f8094802f005c04980752a76046c1ac85ad008216f409180030f965afc407404180be16f409180752a7600e47fd805d00825afc33a85a9027e57c4044413f807600e47c989a0824700042568074814b000c1b4836f036225c203ac5bd000235740528075135d029640180408127000402d805f0b7a024c04ac3650f4a16b42624093811216bc00189af00ea10ec95e95f10cf63184b5f89a880eb16bc00180391312170c7fd89951b462682020c001224e0d943d28d5c805b3c94b0d8f1280573dbc3e7401b8dc200ec01c91fc800b2e4c08b8a0d1406164c50440038bd2000c01d80352c461fc43fe87fb0fee114ca3085c9011226844d3898f135e26a4af88c928007000c00285e8803339a41678eaa800b1fd48ab96230002125c25a969b227626bc4d089a912fa25c44d386a917a9000e2f48001000643ec00d80052cd2139486340058006006c01d803528c2000425686b51e92588c87d858b0f4e001424b80a501264f7c324800b003216bc17f802b03b601045198a29144e2b245188bdf0d5e589489787430a76477429e894112aa1dec46a8c39037e00b4a5940418eb201040918a48808301045208a3f14221abc29b9014808301d45118a1d0a6e010203ad1412026241c2f1809500e90066000801b000600ec01a9461095a1ad47a480932c4602949ef800b21f61b943d38c432862006409f92bf0302448c4de89c71386270426d89ce83030d240448989135e263c8178994827f08cc09f9036803300049ef801900ba04ec09e952b0301024e05286b5095a00ec01a946121f61b9438b80930b5e058480640a58ebe4442049d623007600e40158f27058201d65248a330a6e2952015ca3b142e293451591331495000e001801b8f4e000402d805f0dca006c1f984c48037006cab789ae8037022487d898f000200ec01a802b28c200dc6e5803b1e22140424b84f909de006cb3480932c4600e44d384ad008228ec3338f9280832f7c4c4402b8f5a13bc000858f005659a404990a30b8e2e4c8238a3c8057163c01d8037008236fc6e385dd2c3614dc0158d7c8083163c3d680410a0213e479287a70dca171c1f98b92808300ec01b8f0d0b9e177429b8f1322f200ae2e38a3f0ebe3974678401b807600dc03d40039b26000602089a7003600d401b8005044a0004001802b1afa370cb8f8dfb214e216c0a281490202177c6e384e71b9500ae11280010006006c01a8005005600ec01c8035006e25c470e837b07223a1c4be402bae3e53bc61b4003807600e401a83971c3a25c2000c2250036066c7f185af006a001402d803b0072017402f822b000239d473b93b101760fe465086cf06d21e7ca9c896312be21f448c80030016090437786ed129624841df8075014a0f82001c36904ee0e5c1258dfd03ca1292000c22b003600d4002803b007200dc122800b072e0e440008e231c563a1c70483f9036a03ec0014001803600d4002803b00565c7c07c81450f06216c000941b030a0b3c81e8eb507f23ada115c01b006a001401d8039005600dc6e18d8d1b7e464405d83f900160e5c1c88d7d1b4a381c0da82670f05089600d8035000a00e401b822b0b7608946d982491b1908ae0cd85e8844b0ce401a803b2d76006c0cd8fe30b5e010402d803900ba1b342dd824700160a841b086a109ea08944be822b06020ea4a0889a912ee260c3a58745054e0dbc5a68eed1c3e409c6c144f5807200ec16283711ce2062c4d086e11c66191c27a8761135116ee19c8970894b03e43c1419b8082006c01d8035091a269c25285c9003e022401d80370dca066c4c7898909363c2c6e184f91e3112962e08fe2894709e40054339807600d4a1c404180360ce42dd84a30c0e10ec02090d321de40342d785c7058302544c7404180b600ec01a805d00be0b043518041094a4ec44b88371143225f2252c983006a00ec160804100b6017402f93b106de25c2251c33900363bb401d8ee707f200d400280bb006e36cc37584a30ba23b9427484eb1de615f427c80fd0949128e05d84a311ae2364853909b24c24fcc6f181251a0d174621f84411dee04ec68345bb80363d244d7448f8b4e) (ReplayFast.packedGroup 6 0x23240c9824918e644a42088cb307c613bc07a4011808e32dc65482c50c36185c1768c9f036a064443b890505c632fc436885b10de426c1e68cb1082e13ac65c845b191604740978c8118de009400881d503a23294b398c9a80230b1430d861705da327c0da819110ea00c40238cb700be423c05980111969116e01f85dd2d26053c65280b303aa06321e6c2c50c36185c1768c9f032221bc45f804705e732dc30c8c6485db31a417682f30e82134407a42e38c2e1ddc0e184090ca9038e0e380e280a703140618cb5194a071c23c4047858a31a430d86190c2e011c0298c8b026632e444e812f09d2327c6378cb10322111c43788bf0799011e0238ca918d206d444e8c9e80a70b1401f8c690c36186430b84e91962227464f819110de21b445f885b079601440a2404798d2116a01fcc69007e322c08080ff01f232dc6548c7b08b600fc64580f918f6040465b80550c32185c07b934909de13a4659938d196100fe01f8047195203ec0798c7a808f0eb4660403f809a014c30d8617058a00fc65b80fd020631ec654811d05ba0b8c1738c81193e0644437909b18d204cc0978cb918de01b49d384e3196100fe2358c7b009a011c01f861b0c3204cc08e812f1972320463780df00da204441793a709d232c2468c06d119f04bc63748ad80e622ae08e8c80913b0bb4179969c88d701540298c690c32185c07a846b1f5213bc65983e3119e21d444e8c9f05da5a7244ec61b0c2e064416280f2912b4de4b70465f8ec2202432f87948ae31be4456857090d74ba42f34865a166040407c850890b301b4060907c827f169c09f46eda56e07dc3764857820a546a428c5b30936000a425c429209521167fb8a94843720dc10d8c5a907b07ec0898342906f16cc0444293a45e1dbc0cd923084df109425c80ad05263e5c13748038e8e1d0c54e48018b223ae23ffc7fb210d1fce3b595248f5f163c3d747f18aa6017a3f4c5c9097d1f062d38ff88f6b202c2d38f788f4b171c8ff454f8a9e18323c1c4c90b6e30523c0ca8f01ca2a320cbc17d16ea43040cb8f468e6b16bc84492a285131ba4144471f8dc2321a2c3c231252a047c2c341e18d9e126c0b985e30bce09f413d853d0a7640f203bc72b0add005603b81e303c2005238ac3eb0455033e0678d10830f1d4c1b794ed12c6247448c86a918fa1d0c32580e51d8a52b4a42853924d6061c13e83fb28951c362c582328e131fec997420f869e077c10746ff9a9617dcb2040f181f2429407846fb8df648a4499831906ea50441ac8151281a54441d946fba4521c2418c80f50a9a13943cd46f98daa524a37bc34b07851bb6799946907da091a364d371298a1bd2350c58f269d08be2c78743045d1a060f1826886270584838400180020c4a33dc001187904d600081348477000411d46758002499a339c00117e919a60008fa68cbb00047f4464780023da2303c00117d517f60008c108bef0004b7b45f18002398a2a8c0010aa117be0008b568bdb000433445e980022cc22e8c0011c5101c6000807083fb00040fe45bb80022cea21ac001086916b6000935e8b470004720458580025a8a2bcc0010df115de0008be889eb00048e344e580025b3226dc001115512ee0008db4895b0004b4544a5800239aa23cc00120d51186000944688a700049e5442580024aea1fcc0012b950f8600091be8673000425d42ff80021c7a164c0010fe50b06000865c84cf00045f1424d80023faa123c0012a19046600081188157000405542418002511211fc001288108d60009398846700048c7422b800223b2112c0011efd07960008672836300042bc419b800246ba0c6c001208506160009270830300048a2415d800243da09fc0012201048e00090f881c7000484c40a5800224e204ac0012109024e0008f38811700047f7407580024012033c0011e69008e000802280bf0004033405d80023e0202dc05b08c237da02dcd131ae501066e38d7d0bc2370a01dc747099213bc2c7913100762b443fd86d92a1e2a94152875d240e1eec900834d14c6512455b403b8b1e36f44a6874722621b944ab8f750aba17343ce803b1fa63e146cb8ab72d8e29ea01dd013125a1a1c2648ad30a6e4b943a784a8806f060c1264035806a57d4559403592f225ec372879d00822ac401a8aa70b9200ec01b84bf155900ee01a8aa70ed200eca798088806b016c01d80890ffa016c01d80890b82162c277801f006a182c55484ab0b222a9202dc04115621e744bc897b0dca017401b805b155a1b0c1b483791afe2a8a02ec04115621d0c35487b712ae20744a6901312a6240c470874f0b5e17042e380891552435429b83df125a4d3c32586510bca1df407184252d6e0b2202dc04115621e744bc897b0dca00dc11a8aac80833e14020403b8b1e00ec2e38aa8808329dc35486e5263e365c55183691a6100ee2c9858f154a44fc55440378e861aa43db89531206255448e89190c2e1b2c325930929ca1d34a4294a7006e03bc37881030842510c347886d047e05740c640378d96192c758930b0de100d635485c721f6428c3f391a5154e03dc558858b155a1d0ca7287b72c36255448c8ec480371ab46464017800210a47d08471190e41da002d3072715000e366808a8003006c01a8005000212ac25a80170006269c3968988806b26bca168004802f)) (q (ReplayFast.packedGroup 6 0x2f4019851d1b55043e70a8ee1044e04442748ecd09ce1f1426f82851dc238540198dab05ba13bc280850309fa3b3c08780c5016e064a087cedf006636ac07c814710b62174423909b021e049468292ed274e0b94a0c410f90ba23f442d88531dbe3b840078de10b0615846a18bf118ba043c2228b5e85bb38540198dab05be4f3416e82e7824a378216fc0c5017a02dc76a8d051aa201e421d847727223b3a0c9c1931da90b7676f80331b56385407c8d051142111c2e242859c2a03b408880331b5603e40a3885b10ba211c84d82dd26fa0a1407542dd82220b742778ee1006636ac2808ecf05be385407c80ed028e217401782e5216606bc9f684e909ce3b3476f861125da035468242df80520b7a172c2c5006636ac2748ecd08063b8c7cb93dd00310b760198dab1c2a03e4076814710ba426c42d884702224f349aa82859bc2003409481251dbe34149d382de82233d0c0198b8d1db6385477080331b5603e414281111daa3e8c288800d1bc204a40928edf1a0a228405e885d0b8a23ac84d843b088e10240478ecd1dc6188422a8d78806700cc07a42278ba63b7c2eb84e71db503b606282271da900ce01982dd1dc203b470a82e51db6175c04442e58a363b3c27780ed1c2a00cc77084e709d23b7c76685d327b62324ac142df89d23b3216ec0ed006640d2113c0c3017a02dc7488d051aa212ac1134285818a074620288ea81db05540768edb00663b840998edf0b9e02220c9c4771aa1063623b8ece81db055407a851b1d9e13bc019811d02660a5c7af84e91dbe0224b9f93911d9900ce9c0803301da063c68240ed825e03b2019c0ed05c600cc9ff8ece80670b740c682df1bc203b407a813309de00ca0c6c2df1bc201b416e8eab037e070c0c98e911dc60a141128ed480673b7c76d83fb006602340128eab020650dc3c48d21247a20cc7068ecd2a164d8c06c8225031a07446bc42e3825e341216fc11d01d90b76661937a850b3a2476640ed81da03d20c9ceab0376064c7224165906622ec02440ed8a323b6c2918ecf07f613bc70a8191198605949bd80ec84b7177409d8ede82cb00a476684eb27063b7a076ceab0a323b6c2918ecf07f600cc70a810109de23ac9dd91151d22089481e81c31dc5029606c84c50dd601e468284771d9e11ec7708501005e330c06f80ed109e213444488c127b63b340528eab0e023414012800b017e06fc2ff82851dc618846bc40a58bee0294771800b038237d2064c0fb00be3aac0e7816480f3032403c80b124de032412d86bb08f60b74aff85a7025e13a430742dd9d9a0b740978e1485bb096c113800b00f23e7c72281b924de1aec0ff80c908f63b8423b8ecf047a002c6a28eab05ba022448085d71db50b7600580c30b9a12c44df80f91f1236ac9fd8d8484b749bc0f58cc3272d089e9378cc3043308641139396849311ec770424582563b7a0c9ceab03861884771418f818202d40c74191818a02dc0c7ced508f635420b2ce45039239a40eb8ee300ca0294005811d025e37846828d792ce220cc434943a81e304cc76f404b85ca18da024c3bd07ee0f22022c6bf07b64d0486b84290b5211a482280d50836017a01fd3b701e5004609e8d76801f003c65884e9196e01240c7800f1962004463d803f18d2185c2758cb9032231bc0228c8b0bba02f402588eb01e2051c6598409058a216c42f8cbf02ca21b48558621193e14fc64d91750eea57a46544045832231bc4558049008a004463d802f0c36186406f806d293d06460078cb109d632e4024801118f604946408191025e322a0c8c5dd279a014421b404b87f6149c0c84049831e00440c98c7a808b063c0078cb1002231ec012804900960114637812f191613a465b84eb1972177468a819389ee13e465d84731965063e0078cb10326063c645801118f6091406f88aa848b063c645824918e6091412d811d11a23202122c01118f613dc1228cba84b7004463d802f0c3618647d1884904b6204a124ccb5031e322c456824904b7009446742498176004463d802f0c3618648a94245802231ec27c84851965063e65a81430a6a063c30685e1018a10140078cb1002231ec2758cb911d613e4659848518e60914853885b2d0d091693093c105ba32020c8c6190c2e13e41f1418f8bc20222029d38709260b8a007c05305e6014c30c800f197e100c1e5400f80a618641e5805707fe0fdc65a8cb303220894652841d002231ec0c784532dae32a40078c9e831f186c30b80d518de092464f82451086063a124c6390972545c3c58cc080a7092464588bd108e004463d825b196e0b9c06180c500a60b7c6528cb5193e32042fe8c3119510b9e1248c8b117e21740088c3718f50b8e27c88b885bf02f416ec12518dd096e01488bd0492322c12d8c810492322c45d88ff117e23a442e801118f600fc34386790e5e04a40928cb918de177422388a10b2e165485b8fbf2715096e423801118f600bc30d86190a22037c35b84f9102232ec6598073090a31ca124c8bd0052004463d802f0c361864097811d18de320403680df1021004600880f2832713a465b416588ea18749b4816508d9064623b8c72808f01e412d4011808e32c400882e705ba31a4271404780220b7c65782ed193e011c65b82c50c36186430b8401079a06dc0d98cbf194a0f2c46288bd10ea) (q (ReplayFast.packedGroup 6 0xe5c1d79071026604743e2924301d9016611c8059278e0262076c2c501e60e8c1d48397075e00640688f8701c70a1c2bf40d188ba2c52065c3af22ad03265bd8bc306a22c7a061c2c516b21b12060ca8f06da2a82019c2cb006502d61ec93d90c51029639f873909a2530a03cc1c502be0f6432d93d8802f1b1c00b407386fa3cc202cc09f046227b4a6d841302b9015e04f867280a71d2c1b7887f29d9012e23e80ce806739b41658daf059e3aba00cc04b018600cc6d580df00a6015c00c8ecc80af015c76a80331b5613a476d8fa3270e064c5c64019809604bc682806d004a04cc76f8053006636ac06f80571daa036402c802f088e0064419882f10a604342b08ee100e63b6c20c805f031e03240d7919f01d606e4413407380ae3b540198dab270e064a00cc44700ae3b540198dab274e4fcc02680bf1aa203ac74880191db64e1c0c6401980ae3b5402580331b5610642fe80e30031014e0258849213621540298edb09d2139c7668edf025e34140368079274d014e02580f1109221540198dab01fa014c6a880731d9a22fc02b8ed5014a1034b558ece814b212442a80331b5603f40298d5100e63b342008029109a012c02b8ed501b200bc02f80a5035e40ea052c85500960b8c03cc0331b56037c036818f021a15847704073806636ac06f80571daa012c0978d0500da01cc76f810d0ac20922039c0571daa104c02580331b56180422c80a480a7012c02980b505c5014e03980331b5603f442688411092037c02580571daa0364017936d047a01e474882251dc6492472281cd00be104c2068ecd1d9e00a41de80531ae2204c3168e6902b2069a03cc0331b5603f4420804b00ae3b5406c919b1cd23c24771840903824d7417140578096015c0688d05019635449d680f080af015c0198dab01da378406f8497009604cc76f80790bf204bc2748d051d9a118c03693d7105e214c086855d0f8a026203ccedf006636ac0768de101be012c7708561025e21646824057809604cc76d8405006636ac07e80ed1bc2125c0178edf1c1a015c6828025088603049e98833107242ac41388df035e129c02f85410a8e13e43298ecf08223b8a02cc04b023a016476680791db610040198dab1bc203e4770969900f23b6c07c8ee10096173c07840f9806636ac6f080df00f2016476684ef009603e40978d0500da3b7c76d80331b563e8c424909b031e4e9a07cc133009501e602c8ecd0096139c76f80790a2a3b3c08e812f1bc234140368447031e05949d340798096030c77084e71dbe016476684ef009600cc6d5812f1a0a111c03680df0ac24e4a02cc4e900960b8c01980591dc23b6c277804b1b5604746f0907901e101660198dab1db603f4277804b00ae341403c85cd0bf63b54202854111d2426c02c80c280f3015c6828edb09de012c04480790186012c0198dab01fa037c7d18849213604cc23d8edf1aa25bcc5b840ed823a012a061c11d1bc101e602581331c19016603685fb0be63b549ea8ede80af04bc025ce15021e064402b84ef00b23b540258ecd09d23b6c88a81d08097016476a80571c2a043c0c880331b5603e40258edb09ce145476f8ecf0bbe10fc1de82dc80b3015c2778e15021e064408880331b5603e401780d500f23b34014804b00b23b6c2a5805f035e205c4238125110901e60768e1509d213ac0618eda80b310041fb8edb0a2a3b3a02bc10f1c2a053476d84e909ce3b3476f80570bbe3b5402c83f7032501660a68edb022238542738edf00ae177c76a80d50832017c0d784e91d9a00a40878191006636ac07c802f104e016441f88c700f210ec024819280f3053476d8e1509ce3b7c02b85df1daa043c0c8811100f204946a892611bc1015e0a68edb09ce3b7c2748ecd1c2a043c0c88111006636ac07c8147024a21744308de1117e23340de81af00ae089c76782e11daa035420c805e844f015c0d780331b5603e420793ed2e42034c06a8d5100163b54b41843f04f6129a0dece15006636ac07c810f0322051c42d8847022204946f08b41029a3b6c2748ecd005200bc4df90b303730b94767414d9c2a03b40258ecd09d6030e16f8ede809714d470a810f032204440198dab01f20f1c200804b1d22034c0a680c31d5606e4b7384611d9e3b5488a84f9077a10dc2a182451bc106e677181bd036e3914b938e68818704440dd81b51c8a39a4110934680973854061814d037e012c755414d8222385412d80331b56385407c802f26de0532025c111198607040dc81b31dc6391473481250096057c73093470e82025c03a4111850a139c17391151db6043c0198dab044e34141768de102223852176c12905090b9e1428129050a13ac7668d0505ce110476a84e71db6100408780331b563784113843685cf0a1468280331b56385407c812926b23782142ce1501da3b7c1428edb05bf17740444285821e13a476682851c2a3b7c2ef8ed51a0a111c70a80bd006636ac07c847b2d223542142c08901db043c0198dab1c2a03e42e680ed0b4e3b7c1428d0505be13a42fa8ecd277a3b5216fce1501da173430a847b006636ac70a80f910763542142ce150b9a00cc6d580f91dbe0a1476a861509d2218c76642dd87fe0f2445f93b4850b385407685cd006636ac14293cd05cd0a1608785f51db600cc6d5822789f2064e2398ece8223) (ReplayFast.packedGroup 6 0x404c39d876906820fdc57044618b16163c1198aec88b30de422c93d115c111664a6901306f20d6435e8b0b10060bcc57b83f72a360d0455882a30eba540c1ef8aec87ef041408b86a115d90bf61d9901d03ee008a179c2f305fa201458542fd9eae200c1b28b0d15da1184af9894d1e76556457082fd15622cdca96932d205a11a456142fd953a2bb41b28b0d08c2200caf9894d1e76556457086a92c662b0c17e8c7d06f62a1a17ecaed06ca2c3423088032be6253479d955915c21dc454e8f7512aa24743d681550d521b345618459054e31f40078a8704522bfc3a9905316be16bc1fb87c120321ba453784b1096e07ac17e83f881030d64323922f2a363f249a186a303f6020401183eb092911862308a6f08d70d4454e446190060d943548b0d0d9a2a741a68ac30cea50442308ad315621cb42c891b108d316bc323961685e72a7435e8b0b05e62b0c1a6801908b32c2c56186eb08b22bb42cd8361294609a222cc365161a0d845858ac32806253479d955915c23dd44aa891d0d5231f4543939b15620a9c1a686cd14de0fdc1bd822915fe185c3a98b5e85e72c2c1b28b0d29422bb422c874706a229bc33a8155282247ec5698ab105e62a1a230c74729422bb45708e83137616dc56993230cea0d44537445d8d7a2c2a22dc35108b30d6400c44538862008a224c5a50956571a222c2212d9111060aa8f42887f07346a94437813e0d840a08059016907b63248064832f07b40cb442d804601d41e984ed26821fc20cbc2af032d10ae0688aae884b0a9c3a28936883f1b3caa44269960a2a7453786a904d100163548004882f1b9c7ea4415880a50f2201c221039a4e14b6492e726710e5e093839687ef077caeb833287c71cd457443d99c86393c3bb8e56879b1a64ac743cb8b1e127c3db43658ffa055461f43278d663d0209cc4250e3900a60138025027233d40148d0b064e1884274879b1a2e2bda193c327027327c401481390276049400c87c506ca291c78296cf06a24ad44e283d3012e008a193c0250052342c2758d1b064e0d964f880190f8a291cb67835107c20f2a193c02513e20c040938ce307160d841ac83651a0e27145038a47064e42521e5c9c5146e19d42c88a1287931cdc47c875f00e10ef6729861101110ed6211858d09361124159411982324bfa195c6170da21d4c195868e87670abca98426b84d64b5c13643af83d608dc349841e84e306947db827087532a6453a8aa123ee2a321d1c12f25f90e5e09480708103020493e958900450bce2c891b285db16247ef42e797822ebc5ce8ba522662f0a14ec095083a0a7423c829f27da2cb402d82e7012a107414e8479053e4fb414887fb0e161234a1085ca85cf025420e829d08f20a7c9f6880d1659016e2a580948067016c52985df00650b96b108b0885c73b5c58742e1959216dc56542df89ea201cb2b84c30982017216ecd4d01763b42165c80f00310a165398a670b6e299213fc245218509a60ef826884f7254c48189570b621d3c29b8c630951096e1b682ab0eae2082124c27b04fa40ea122c42d0bdd08e63af8792844f38bc30a808883a30d3400c41bd86c204420dcc6db1f85069e06a846080f301e40b090ee83430d6408840fd86d204441ac80c316261b1407e8a772c0e2a8a07ec7311895035e3ab80fc816b027c06b406580ca02d20c9c745110d0086010871e83231fe461a418f8d0e15d2030c0610ba9063621592d2827f1b643844111876601641da40fd86da1602071c4d51715035e2d485ba819709fc6a44079853e0a7403c80a58aae017a03cc809053e01e4212879a80f30a7414f880900b2032c09f8809053e017433880cb1dd21a6c1c8839d00f24d0c19f83430e761cfc2e891030226008a03cc809053e0174065839d014a0a6c91b80590aae01c42cf85cb00f1032e14f84b300b90296404829f014a017433892d4814b202488340798afe10540444059875e016490b811d072e0ea402c80a5075e455c065918101ae017c1d180fd05ea00640aa80e300f215fc088818d1a6a3e9448d94af242a4a8c04c81331e55063617a81a10dc20f9ca6482250be1044602f936b26ee1b841f3823901e253249e49215044a122a071c3af22ae0e5c1d483a3019601648c080fd01c6006202cc3af22ae0ebc1d1801900b20e5c0888ab3151a0d4452f811d1ecd057e5598aa3069e297a0a6c6c515460dbc53b4111875e0e8c00c8059021b2acc546834d154503f69a1940d1c0903e61ec85ed2a65032e06583af074603f2065c0f305360a1c0a6811d075e0e8c00c80cb01f20e5c13b811102ca057c08689f70b26163c1a68ab7208220a20afc58b02ba0ebc1d4839701ea152c052857d08265192088c111032a057c0b2caa1158e0d34587415f822204344fb86cd069a1d1c6de89e124e625544a68ab90c92247479d85b9156e564495e90530b662aea0a6c155011104460998ef6821f2a84086ca8f06de29d207ec019019615fc07cc3a301ae0ea41cb934301e65034a2f82ad01ea3ea417b81c72d2e544c33081a681e313442a583e92e0103b6a918ef880b303b416283a307520e5c1d7811d01e601649a190212e0a034202cc3af22ae0ebc1d1801901c60b141d783a300320e5c1d480f301a203c40e3812f023a04cc0aa80c31c264a9402c8ef681e30a6c2bf40ed8746)))) (q (q (ReplayFast.packedGroup 6 0x2a4c1828347854a42520f8c7690b3507b60a880f90bda0cec02f417f8aae134c18c85a302a2161c0bf80a4812f1b0404b81f1046e09dc0ae81ed139908762d9858f141506fe3a18757236214e493584611b5a0c1c08185db1ddd04ce40490e6826316f4220412f8d82026e04b809b0859024e1a3933706860d0434e81fb055a1db2032c151000f0554003401d855a0d02003c0070266047400e80650fee480c26f889480cb0074098800700ca0444036c55700b9019600e84e90f1652a400e878b10120eb4097811d026604c402c800724a6137c44a85832546026475e8f291e363b746f58d191d421bbc387401d800e13a42ad9189081e4ebc02c93510c5201943129347003a5aec6c280b0800f04c4274805907360e4c099811d000e024c921951b037e155c02f866f00d908265ad8b610b1e1452036cb39068a1a5c9a0400787260e6c02c800706fa01b410482c90e35082600f87a7023a04cc09780f500b213a410484371e96118c691875f2296137c4e4847b1b2a00643ef8d79167e0d6a104c01f24a63c04568406d800e0e6c09987e6800f04740998f17000e0e2411e811d025e0e4c1cd80592546172c00580191d8637bc68e820900da1c4a0dfc5cb254604cc09784e90ab64ebc8c48f4b2212342477f8be12ace3b0a003c11d026604bc07a83930736016427482c51bda0a5c0df855b2212001c16541bfa5460b1407a84e90eea155c02f81af037e001e003800a837f340c6ef8edd1d523a3c7658da9017e111c9e980fb128a20ca003d2a30b96001c7618def1b9e3c1c7958d1d037e03ec05f8209088e5abc7fa883307ea226c10e855a87931cec3c283c88cc3035420c805c8cab107402f463f8f2e17dc3c9458780b2161a171c6bd05c50b2e35e82ca85cf1af417340c98d7a0322086c6bd0219057e35e815e81fb1af407e45178d7a145a1adc6bd06b518f635e8b288c731af460246378d7a20a22bfc6bd0afd184635e92088c031af44fb45ff8d7a3bd20b4c6bd02d112be35e84ae8bf71af4a7145f98d7a1a7a2fac6bd172901fe35e807e8be71af45b440dd8d7a03722f8c6bd2e7d026635e80988bdf1af4b5845df8d7a2daa2eec6bd2b69175e35e8a208bab1af488745d18d7a26b22e7c6bd1355171635e880e8b771af45d645a58d7a2ee22cec6bd16f1166e35e8ae28b2f1af454445958d7a2aca2c6c6bd1891162635e8aee8b031af4587457d8d7a2e1a2bac6bd158915a635e8b008ac31af45df45478d7a2ec22a1c6bd160d150635e8bc28a7f1af454f45278d7a2cca291c6bd1735148635e8ad48a3b1af458e45198d7a29c228ac6bd16cd13fe1d084fe8a231d5c93b4507a0062a8a27fc3ad0f1e202c3fb831901e6038427f41658d7a0592281c6bd14f22a2c53b8a7527362a22280c6bd0c7913fe2cf8070851711d407a41a7a89e05dc0d3828a89fb0a9c3ce896112be24dc40d8c8e89f3154c0ae44f795420d4453944f58d7a386222fc6bd08bd138e3fe8c3e89871af45778af11576096c55444c188423ed2259c5370e9e238c4a38ceb0a0d0d9e359836684a3062c55f40e18b8649b205cc6d303c608f4190879d155e30b44d189a515360aac0c5875b0e8e0d3491388911b7635ac45488a701f606fc43e891923e2094482d856901c202e427f83fd22a112ae35785931b8112a61be83190eca12a2122c59d048912a690987952c8a46aa21ac59f2c3a0abc21a427f9ea6435c13f85a11d2510f60ee8879087a3062253c36d28aa3d34487449f8c2e1b4450243b58d560ed2249c79f1e76474441544758ee22392221cec11d6e110c67f44618d9a249c378442f92062234aec947903250bce4b186ad259909f613487430d5209f457882f30f6e255c40e842f15ae3d5c044849b1f7a2c0c5c88ae5042e5702217c2690e861aa417987b712a6240c59b84d30b3a22d2179c04508c22b5a13ec2f308ea09a455480e515762cdc3a1827d06b257cc54a835114ce124c1b48ed3266e0494217449395522a541528269060a1b343a18fd724d62584324888d1371123633a8a6688eb1c3423080451b3d11862c984599eae02221dfc5af06d2136a179c2690e861aa43db894d1e76556c2d7827d22b62aecafb8aa884fb253479d88dd06d2556c2d7895312061d0c1ac84db1da62aa499b91a32ada2a54089873b15d257643718649040f081c31f42698d7a2c2c354880304fa2c341df87b7129a3cec1348ac305e62bb482c951d2a990bce1348ac30d7a2c2c40186a9077e1edc4a6901304fa2c341798af70b663f9c50581052a362cda134c6bd1616200c35483bf0f6e253479d82f315ee09f458689e115c257dc55882692c2a414c37c8aff07ef4044543426984fa2c3437586bd1616200c1df82f315ee27845708a9d069a0b2c1b0950104d10efe13e86bd16160bcc57b86eb0b1e164c2308aed15a62b0c26991b9153a04141a6826906c20b2a13ec6bd16160bcc57b827d0b1e116213ec47509de1af458588030d521edc4a68f7512aa246443e83f715861e745a586e50b924f4454387e9229201cc1b481e315fe2ac448f8bc90ad2416c489824b04a20ff41df827d0a4111d657082f315ee1af458588030d521edc4a690132bfa2bb48a08ad308db1b94234c7a707e51166afe8aec87ef1af458588030d520bcc57b835906f211843db894d08b2) (ReplayFast.packedGroup 6 0x165c36781610fc2002c28b80730ad2117c3ad955f0c6611743248d91047101ce00381910fc2058400585170fca0de405a808906c20c4c00c80070322002c28b854321f6166c0398521250e3fcc22e40738f4e10a4238945308e601ca00ac015011202d600383650a8501ce2d491a10afd00560038543002a1b9424d84690a4100564a38191002a16bc0398153016a16520b9c1831ff6117a05ac00706f24c1436180b508b901ce00a85af128e22a400380730b1216c42cd876920ba51fc2ca87f708ba1fa405ac5f92bb214fa039c5af273a15d42d781910b2e165491d8912802b01cc2ba867b00e615d42e68015016a026200ac58900e615d447b80070a8606442cb86cf0b9e174411f8521222643c426784cd020a00540b983791ece145a11fc0730aea02d633a837906b24d0c5da4073abfa1624039859b0992001c2a1801f090e1e8c19088a90322165c36785a90a7e0a9c05a823f020a10dc28c857f0d5a27d437a859512562f9c22e874524460c6a11fc8a90322165c15384c90f4623dc00385430d9e244c99a85950cfa1a1c5f386f508ba24ac3a29074816b064400382770a2e0d8405a40738b92121c4a380730b161da482e853f09a21fdc22e83b9273a1652039c4d10ed224342f185350a52179c0808487128e06442cb80070a86173c2e885a90a7e3cac78d8477081a358c3fb80b708ba051429d83b910c240f42ca82490ca601cc7508f290dbe08fa243d5fd0b1206442cb81e30b9a243447b80070a861b3c29080990d56234c87881730bc6179c05e82792ce20404856431b896615a2189c5c70b1106465a581910a42001c2a1859b06fe580c0448f8508ba4a1cafe858884c352ec2b441918dce11a2003c6eb0bba0c4c003859703221b643d386b50ff6432c148837f04c255aa189c007090e165a003c7fb0d6a001c1899528800f1fec22d85750b2a0dac11e80072bfa0c6c2cd8589011215a422f86d30a2605847c38e708a27420c86785210c9245044a8964e863717240c8c007011240ac22e831b0a6e064218dc6eb0bba40acafe8589000e2fe429f845d0b2a318c49f83050e8a1e84044859b0b62132428993151b9233120c8cbf90b35001e3fe85bf0b4e170425a80070321048e3b1964b0b7a152429684d10ec655f41f281230a9e03cc18d8578824712dc09180f28d27202c96a46738a92461cac583c715e2508c7f296048c7f2a44a01867b156d18ee35480890b262b5c33d8a4515220d342f74625950a2b04aa98a9a883b2f3420e8b388c2709647d892b5071118265a185311539176e2cf8f168b47182431f459991f625643d7458d8b3202222c3c4331e3d14e609e8e2e887b1b3c21e44618bbe03940af42cd859a2ad42da8aa6856b09ec92341b38c7644da063c6a90f3a1d3432586cb0e8a2374b0081371b5a1184935853912c206cc2ed80c7061a0ad42788d008b07246448e94ad290a060c13b8f7a8a632ef44af834d24ca418c7a745158e5e1cac7e045058dca04d429844df872a0e44005438f871a0e3c005446b8b7a02021a5c46b06962a72235c46b0b1909962e3826488b704d47e24447826a4842207cff110361eba0d8c1b123790f2e5648aa518ce2a421dcc7450ea222d21cdc5a9086d0e0e40d8f5114d90d6e0c083b885f32bac2c88ad083e30d7497e418baa86054e0c5835902a5062e1c18b8e82a704d4156838326860a4c17c413586f201ea003c153000e184a03dd603011201ec3b5835b14be04d40c587670ebe1da439d83cb0a6e30941bc83590cf6468c19f9343184238440fd81f107350f2e3b58a5f03161dac3af87490e760de41ac8341022e16545588aa90d621d0c2d883ca86b71cec1ad41358ed21dac09a875f06f237240d0424184f63d4209ac769003e01ec3b587fb155d01ee207818b0ed61d9c3af87690e760de41ad835923460cfc9a1834101ee06b40fd8117088e1f640688dc9025201ea050c3b72676353a03dc023026a41ccad18e0b0e22028403d82411af224d2223c73b06f20d641a0833f03f61a8c3b593430ece468c0d6876901ee0d6c3af8739190a1fac09483592686008c2238dc9075a389421c81352b461312223c359268604741d8803318a659a409a44418a6e09a470b440f881e1f643f1818b0ed61d9c3af87690e760d648d180f70222475c22e85371b923bcc6e382d11cf1103e99987670ebe1cec1ac835b2346150c22e85690a322fec2cb439b826a304a0f8c6b30a09062e3b4873b031607c4b048b4f06b70de48dd41f18e760e6c0c581f1233a4cca0f8c1f10ece1d7c3b48a7d15ba2b845fd8ade83e31dac3b48aa6831707c43b587670ebe1da43a4873b06f246ec1ad840f14be2d545a88b530e861aa4325818b162e53641a48b271b161ee20c5c64b0d52557c5ea818b12324c244a385db0d11103e3af835b081e10b61348b04881f07c41ad83790ece1da439d8743081e314400f835923460cfc9a183411742076c0fd8105022e1b3c2168c4c881f07c43a1835b06f21dac3b4873b081e11045bf8c1d06b21b3c13c864b068249cc08b858f182d11060f8835b081e0de43b4873b06b20cfc9a1834103b607ec082811715be1d0c3b4801f0d962fec5cf842d8b1e3b2409a8ac8881f1cec1cdc35929b10d6e39d837923761da4532875f0ff607c43b5876915c20d6c22d8bc486b7)) (q (ReplayFast.packedGroup 6 0x3cc1348df905a22e245b68b81170615f43a58745043902860e481cf073e1c740a18d4f01424dac8f78f5527a2074c6bc8501095e18f42ef8b25041203a20d3c1a7036305442a581fc834f05441d68f83073e051c02c871d072606440e781c9063a361479082cb034341bc2bf41918aa20c7a0a3c1d702a21952074c5b306bd03860038580816b04040a382d910c1026e14381eb06c21b04837823702fa169c04d406d869e474a02bc45d0b02146429f874b0ded006e003858100da0da405a801b0a32015c2a186cd0d5a00642bf86fb06ee16542cb85170eae4cb40ee800b1b5a258c1c880590c9221f40d390cc80af01e433386b5219d006e00d854d00ae01e435d81330ad2424428f8191011201b42cd80e118aa1482070c0070b020da42da94a512be3fc48a085890866402c7ae4057816a0644044806d06d2006c29a80070b02150c36680e901c2166c3aa85b526e6258c4af891d1fe2015c290849b0b724504b6a940b04ee16242c581430f52134c21993c7022e1dca02bc01b016a155c02b40e980360644003854303fe14fc044806d06d214d42c0823d06f60a1c2ca800b054a4cb44b18961123a224c8f4852125c2126c0e080cf819e15342cd40cf8eae16d4a058d452cca03a416a40b58a7e0644036801b0a9a0d842cd80b516de147c0039120816b14640448369000e16042a19373071e257c28b88a506ee02d2036c01b019e01b43c881a082a70224003858104ee01e42a186cd05e64dca036c0070b0201b42cb86d502a6033c37d80e10b3616543ab8191011216d43eb8963123a06f413b80790a863be42dc85cb036214820dec0cf00da054c00d81bd0a862c9400581a10a2e19840f841bda2121c740d084b900b901b603680ce82a7033c37d8595000e16041b8859700db006c0a9806d0341054e14780ad03f103862a6801a819f006c2a681910112054c2cb801b01c21e441808575019e165415580070b020db43ab859b0b6a16ac4b088932bb6069e0c18bd108bd06462aa801a82a715d40678595032214642bf81528323064400d80e10f2215d40038581019e16541b681a7050e0ebc2a1866116490646070801b0f2215d40038581019e16541b68349073a054c28c81770a862c9420c805d015a486a0a9c0070b02569c5b7854281c315d40038581019e16541b6801b02220d242a6859b01c202242da81bd0a325154ad390690a86259ca52865f0ad103862ba80cf0b2a04441a4801b01c2165c2ac815506b5038615580070a221602067c01b000e160418c8111069215342cd8755019e0a8c20e8b3901ea192417a81cb01c249dc2cb40e18306006c18c854d0b36147c2a180070b02068c2b4894b122e25849b980890af20d6a067c01b0632153407a9328805b16bc18482e28037033c3b18797063200b400385810b2a0db42ba80f306e2165c0678369003603849a5812786b24d0a070d5410ec61cfc3c9852f0822060479040cf805a006c00385810b36033c04485b5024e0c6407b859506da0dc42ba859701c2468c8108ce72dca172c2bd83e081c300b40038581024e0c640704127a42600b41b48111000e03842c040cf805a0da40038581019e04443cb876501c316541b683590ae9033e18e81550aee595a016c02d019e12c403940cf819e006c2b480891e2a001c2c092d50b3616d4a52895f1fe200042c49141047100062cf9379024e0002067c02d000e160400d85690ea6192433884110836150c909807301123f64b00896308be2474970852122de10a41ea92de80e70554b2b402d805a484c2ca402d8a7e006c2b48073220e166c00385810ea61e6c32486d1283a0384a528963123218c41ee82c5019e19bc0a980f70059054e00385cb0b4e15e42bb8614819f01cc883859b000e160400d85690f36507407094a50f2e1cdc324896312320b14368964f08be1ba43a9863107ba060c4af88a5123a3d5c04480cf02a631142a192e1048a14820a9cf570dd2001c23d80e7208211540fc95ab02a5039e08e8396819f3d5c21986e9058a3b6489f8f7701ee4ae45a28705019d03862cd80070b0216d42c682e280e70b140038581003615a4180805d0a7e0a94039864920ca165c0c880e112c2224c07340e1800e160400d85690da21d4c7ec87d70a860b7c07980e10ba906460c08649000e160400d85690ea6166c0c88fd90a861b6c1374191800e1604368896312be2464452964f030602b4144819080e714fc152805d06020b140038581003615a43a980730a863f644b0895f11262294aed818308be0a240c080ad032307e40a9c519016b4b742ba407380ba12e417f401b8ec219643c9401789da04f436087c8802b1994331815100bd001e00b845d000e150c05a8089002a0df43b595030b124f442cd928708da148200bc0150fee485a00ac0151232001c2a181910b2e165403980170ad2557c8ff845c802f01cc05a8089002a247400385430322165c36787670dbe469436187f706d2006c28c80170b1244fc29086ab09361bc43248c0f291d005e3f4801680e702d403981530dbe365c2e385c90b12005e2cd80070a86022422e92870a421b7c3b38015123a06442cb87a7047e192466c80170a3108fe003854301124a1c11cd0d70a41054e0398595002a246400385430322165c2b4955f2dbe1172039c595002a246400385430322) (q (ReplayFast.packedGroup 6 0x3c4038400982c20a1c00480e5858a0e22004c28702c200241778388801302441cc8cd5013a0a64143829503fe0e3400c816100be0fd40048c9d071203d41758474801303fc01382b9061e2264433817124b600249bf80b7017a35040238cf6813b07fc048838d0732006402c8c991be60ae40dd80e501f60b1417582ef05e237f4b4e925b1c62219c081809c81f70a1c0b0838881cb024402c83991be606ec1c680190572009c14d8299050e0a540ff816107220da413b8d7d005e03ec0ca82c51d0e0b3c129959d02b2246c0b8886710d22264458831506aa0d4c0728c0116f62f9436786a900be3f441fa881f104624c420f419581220e6402c8d7d01f637cc0dd838d00320ae40ff830f112e2264423886702e2004cb24414f9a7a59bc67a414d861e225c44c884710ce05c492d80132c923632085ccf504323932080cd8126ae3752075cdf31b0234f477e8dd481230e441cc80591c1204040488cff008e352405b814510b6429c72a81251bb902461c8839900b2382408080bd071a00647d6885d213605340ff815b07220e6404880f31b4902461c8839900b238240808fad10b6214c0b08091058a03ac6a480cd2cda097424080b11bba0c84034810a81d70e641c880591c120404692409187320e441c6801900b2382405e81011f5a217484d814d0416390c0e6885b108e053c2e6808d02c203ac7cc8c29001a13bc6ee8091072e04a423c844282b70dd42bf414f87220e6402c8e09017a04040a7885b214e02341c680890b4e0504b36815a820332b40808e071cca3aea0add3c11a9105369b1808f1bba01acb368d48827b073422240e9844a1242068c6eb0b8901ee03d91ca8187030c0a6403980d202c2008cac7154229cc3a3806c8007004409e835901d200e41488079000616bc1a480d10ac2128454e40d185220a6c03c85af01a22c6c1b7860881a301e414885af074a0d24b0384a7170a2a747a8894d1e76414c0688bb6802303a43a5813d06b200e4148829b0022000c2d783a5069201fc1e1859714b6140c29886b127d21b440688ebe827b0d64074803900060d242d7807905360a4453c86d514c22b0ca97857481d30d640088ac700720a6c03c80e1002218e414f827714e6083c0b685ed27f1034632b86d70ede294497540398022000c2d783a506920224074842d003604f40ad803901a224a440d840f05062bc42c982450c7d03460088c23074a006c3548089073a0e3413b86f30b72192456b879b0a9a52f486480f51f1a034455a4039874a03a4216801b0692000c2d78011011204f40ad86a9073a09dc0ca8955129a247479d89cd0072414c3248add0a9a1e6a0cac3a5003602241a487db2ca206460228a9082b72bf4584905312be206c2078aeb048a5944568413d874a03a4216839d06c503f64a68f3b12aa24744e693730c924a5c53e40ed833e4dcc55340e9802202243ba836106b203a46d88d9d166e13d413e8743043a2ad45508e9d068d03a6001877506b20d8400885af04ee03a407085190aea150c35680572ab6165c4b1891d290a09844e640e980060d641b08011011216bc13b83490e8603a40768b0914e62b1c35495f303be25544a988791206084c07e86cf15164a5c808864921aa2b9207ec7432be6255448e887d1fc216e432493c3252e40e401b8a8a81db0d2413b80030b5e00441b080e90e861d2c4e5800306b202241d2805906921894146828f1e664fb4239853881d31d0c0748afd161229b43a686d1264903a661186a916c64fa45814011874a43ec1a48277074a0e3483880e90f960384001839d01120d84076813d0022485c07e413d95362d8c54c40fd8e9e022429b87cb01c21d0c1a480fd0efa3aec4a08dd9070503f63ba8dff060a2d8c55640ed8f960384838805921a61ffc9fe950f1f0e171c076852501a103b65538aa914be2a342c7824081d303a41488f85085903a61d2838d20e209dc1a480e900f2543c22d8a8715622bfc6b58ac281d310b41d2838d20e2000c1ce805919e2376407488731f0e10aa074c4a92d65016e22b948880070e941c687ed0005004656f8b6315b9000e02c838d073a0e94008808900060a4414d80e91df203f407a805a81d3456c6054003802203d40448011074a0e741c6805904ee0d24074813d02b603b42ca8aaf156a2a9c0a386a90eaa3624001415b98160b942ec85d302b603842da859a82b7157413b834904fa333c1b18c22828f165455a9255154d04f670f8d7d1c120b3471b40e9871a0e741d280590112016e17a81c7027a016a06cce091c620f5c71c405b9aee11e472940118112161c1d2839d071a016402d8011024202a477c854b06b60d640ca4011874a0164008405b874a016402d80108153086c58440a182aa028406c8419075a01742ad90fb01420eb42fe80d908323e241c985f700be0e7c074853500ba07f42ad8019015211dc6a7849712b654f45418a770eb60224545859714fe1b442c785b3005503a600c81cf0bfa361479081a0815317dca1f83ad00160e7c0e781af01b203a428080f323de353c5418dd119e6081453b82d101523502074c39f075a073c2fb80d91df63b9c7c78e470c5e08140ad88711aaa4dac8f781d30afd028603281b1034e0e7c0a383ad00b20e4c29a81510322072418e8019014243ec005871d150a2c9488e85010cf6) (ReplayFast.packedGroup 6 0x1646f487c3066210ec05a403d98f23bf4641402780b20e640488e1b00120e446be8013007e04f4023803d1a7604946e980df01225924426800907320e4402c8027278a4584310942b1c4255dc715403f871a0e6400c837706f6057a01ec009027a011c14e4027838606d471c8dfd0cae0712009c2c52e123a1a004c399071a002400c815b00b2004c1cc8391071a05840488009009a014402a803d19da034c1fa8027018a01640098399071a024400c8df305722a32013c05900260e641c8838d02c20244004804d00a2015401e8ced01a6010c1fa80191be60ae401380f700be075471c80d907fa146c711403d9be606ec00c82b9041600f444c830f062a0b1401f832108c101361cc838d003200240ad8091071a0e6400c8059002637cc15c800902c20e441b48277013a149c59a8b21007e1d5c1908461009a01e459786a91b5a19243cd816107320e4402c8389051e0a3412c855101ee3a1a04ec09100b20e640098df3071a006415c853f013a0e341cc801900b2004c6f9820b19da024415c8c9900120e440238d3b017638ac2bf837701e603ec7438a8c813b0e341cc801900b2004c0048161072202c40af838904b20272058c05900260e646f9838d0032082c67680d301220ae4004816107220da413b8377008e137409d8e350466020c0588bcb17ee2ff42c88be508ce112403180f7018b5a5c74340b1803237cc15c82010376082c676813b1c6a1ecc1068027192e325405880c50eae29d48018f4112c2158c2af8937058e3f32062d37f01e6386a058cbc716e61b54801896310fa092c0c1809d81e63a1a041c58f1529004e0418091002606ec1c6839900320ae401380ff013a25d481e409d87ea02441c683990032004c15c808301d606ec07f8009028a217442f8867115e226c1878315012a1d443ba83f501220e341cc8019057205841b48277030202c4190835302ea0272058c5df08c22c8c5e9820d0189020e0758091071a0e6400c8013057200240b08391016602f4078966d04ba120402380b10c260c843d5962d01061c0423d942b08ee11f41a2824d1a3a347c8bf864316720bb44228eac81f74e140e3825326725b22078c009071a0e6400c857f00b20e6441880092e3e4e1405b80b301d602441c6801900260ae40b0839106ee03cc69580f10c2634b46a08c312526213a078cc79067a4ce40318a8d2d2e032a075c09100260e341cc8019057200240b0837b06ea01fa01ec86721360ae41058f9d011d004e004838d073200640ad8399007a38f40488013071a00640798d81059e16541a88a8c807b0e6404880ff00120e340e382592e0a00f495a966d1a7a03acb648d2519e903ae1cc838d04b2060c0098091003205841b4807901d62a741a8845c81d709dc04ece9d013a0c14072c3510b29027653a8c070daa027201ec38d04b2060c009809101fe00241cc801902c20da413b85df02be1d5c01e80790696118453c86d529da02760ee8fb8807b071c0c18277007a5b241508d3d19ea036c03582031c9a597c8f68fcc809b17cc54e401380260c84004838d073215fc00c4013801202441cc80131c7a013452f82cf01e63602026c39900120e340ad8018802700241c683990032056c1c881c7071a09641cc8c9d012203fc004805914be5c140d581670026027495a966d01f6013204ed6631645004e1cc83910ec25a743cb400981220e341cc81610722016413b81ff053600241908375002600fc02680ff013a039407d861281cb02dc07f84dd06d2335471e80f31b020b3c0b18595155e2ad44bc903d0e961aa4062c6511b59027600c82b903760d4c458886902f1013600c8d3d05720d4c45888690292496c0ac959d1a8100fe00c8df305720d4c45888690292496c0ac959d1bf9004e00481ef07220dd43d5832105320a1c0ff8091071a0e6400c816100b259b40588047068a184c034873f19aa004c026809d05720d4c458803f113621a4187925b1d0e02f467b409d9be602f467a4013802602746f980ff2771027615c8353116222cc434883524b6023c67b4013a13622bc0478353057233d2004c013008e0394048838d07320584143809d0012004c06280ff03fe0e4402c81450376006415c885d10be426c433889b02923e7492d830f02b2023c67b82c52b3903960098009013a0a540b0839900b202f4072962d08ee59b423d8479052e34747a1852b254503960238012818b327407280c5017a042a072d66d01ca0402009c0090122027407f8299052a07fc1c683990032016407882c5002634f407580fb816e04940a28faf029d004e26e80ff004e0ae40dd830f112e226444f884710ce017c0a483f50026209405b96491a5503c61cc84dd0012024404e80ff03fe0e3400c839101e2335407d80270572053406580b7207a0fd40ae40fb81fe360471e8d3d059e2522078c2870012027414a81ff01220e341cc801900b25c140d5815901f6216c42e885f214e426c43390ab029234f405b814f01e204940754149857206ec0b840f18012024404e80ff05320a540ff838d073200640b0839100b2049409d805f01e22e8c0a4819506060c1c54e4195ad4a34f46ea94571c99052600c841b08f2104c6b780710b9a5a941ec8e4f216e392207dc09101fe0a6c14c829502c20e341cc8059028a0524a46971f0b9a027c09d84c508f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac560804d0aaa05540398359096e12c402e804280d7013480d806b06422c24026804b0aba150c56880771b3a2abc0bd81230eae3f7c8ea4077809615742a182f9009a535c58291b515be1524098406b86422c24026804b0aba150c4058b051b3a1d0c3a5806b15a20be4357913525f225544a68adf12323cec26885490b7a44143b895210a522bf454283dd07ca127c86f86e906f606040ed90e480d7406c0264069809a2a1489d8b0880a316cc8f5840f129a257c80980770f9d0136026804b0aba014405493d106fa0134025855d00a202a49e885af097e2bf43b4854323860de454280b9158101462a1804b01120144207895f0b1e013403487bb129a404c0358b09014e414c7f3836915fa041403c817b20223c7203cc04d06b2024a035c06b2b7e2b02035c5430096166483493d106fa0dfc55789f515090146044804d00d201444a6806b1612150cadf8ac1069a2a6a028c543226e0142035c3490a86012c2c790131e763f9c0539053020a0c8c1b48afd01262b02034c0790a850136025854315be02240478adf011201345608543009601ac5828069153501ae044804d1582150c025858f2dbe3e141b48a8527422a6a026c08915be01342a1804b00d6023e584919900f31d1c54d404d8a861abc026867515a101ae2a1804b0b1e42e45828803153609ec3db404d809a150a034c58f069a0ad202dc7430b1e13243a7822f0a6e49a430f850b0bca178c1fe80ff2a7d012e02595fd15d5012e025867b15d5012e5608b090a86012c9cd8a9a80ab400c8fb89610c92224c72886931609012e025961115d5012e0258aea80a30114568404f820a10d2025caaf1eae012a026c0451691012e3f9854315be2a6c58487470eaa54742ed8ac1020a0a9c1a68cdf00da2a140188a6c808f0414036404387760024088404192a647aa01fc37508d500c61bd8361050e00c41d7403dabc6176a01cc26b075d00c608f8168805f04d41bc91de805304142ed4027a2b2046a012c6a9011255e43dc858f0c6d004e04a829f01f100363fd90d28013003407a802506ea00241c683990032004c110857e8027009400682f105d60dd41bd8009002602441c68399003205841b4805904ee15fc0b2829b02ba0fd4013802f0052487c216402f92ea0d344c040298e9600a454d8973151e29d435481871b5a2a6432483e90c8900a61a6897f1582031c55f83e90cb61912013c5cf0a7e174400d857508ba165c2a1830d06161d2c36a8fd912c621f412780a310620a2c81e8c98804b03cc006401384b20bbc952400d804e00240128221050e07fc02c83990122386c1c88013106200346768e6f1a75003611081ff186e216c0068cd728360b1416792a519ed003642e909b10b6211c047800d00d6592416292a50195004e0048025044608841cc8013005202f4b168c71009500a61cc8009004a088402c80132e5a08541118c99272e38aa009d66d004e0024012822105320a1c0ff809107320e4402c8029002633b46e980df26c6422cb2440298052338cb6993572b5e33da014cc3710ba426c01c808e804f0024012822103fe01641cc80911c3635f467080bd028a217484d808f26ca01ac6b6966d1a5500960488399005200bc6c681b5006201646be802719c2009470d8009039a2f641fa90971a4a34aa017d347001100a60049347012200bc0da81c3009e00f4014802700120e647408cf7285639dc01f8d41186e01ac42e909b27ae1884739403f8732024401781b50052070c7408ca30012073406682a10e0e06e2017c03d0052009c02c83990122386c00481cd071a006401780630542425c059803f186e217c44d8041061d00fe70d82c5059e4a9467b8d251a8100be01e802f0052009c02c83990122386c00481cd053e00fc16282cf254a33dc0128bd907ea017a01fc03d0052009c02c83990122386c01f883100862f5c1874043871a0e6400c804180820dd406e404181ca297a01fc29f00124dd4461403d8052009c02c83990122386c00481cd07223264009803d019a0a8435a81b8807b01641cc8009012200f40da93471bf900f602c839919da0094418803d1c5634ec035802f001200fc71c8041080a0ffc71884e91c410106012882321364f5c3108e20807f01641cc8e2b19da34ec418802501220e44324840729823ecc419916127e6139ca5b403d805e00240e6809107320e4402c80db28560a8471c81c3053a38c48b084091f6500a6013805907320244004838d00320e4411e837704b20dec12e803d0052004c0af40299c3600a4065815e807b386c6be8d2b19c201acb2f402982be597c167806b19ed009e02c83990122386c1c88027005208f412f825504b2097401f80cb007a0104167965b024a375a020c4dd00b2386c6c68dc3036a31fc05b81452cbe218403493ef00b636e201ece1b008231fc01e4041859e328c01ed65f00d24a0a014c027001202441cc8391027a011c01e82c5254a032c01490bf080500a605b807900b201041678e77186e217c14e96571cf217840148af7060e1052020c4dd00b2386c6c681b50082370c35a92af1b721884807403d801204f4023839909ba009c02c80911c3600f463f84031b864bac0e28d8d036a010c9578db907b60cc2021c05900830a74020403d8012009c1cc8125027a00f4201829d2e3e4d5c6f3813d0dd6) (ReplayFast.packedGroup 6 0x1df4052830109f21fba05bc7450e861672052c77d0ef20c0432483b111865be2050c359268620f4011807100ea018c22d8013076e0ec440680a114320cfc079873b014a02dc07340a59b9213a49a1883d08a502861ac934303de20f411d4071823a3d9c1ac806302aa008441e93430475018e1ac883d268601c4031811d00ef3d9c1a0834300661a5caee40638cf60d6403b880b00c64d0c41e83410f5601d43a081290791018e1ac83b100ee202c03e90b9107a4d0c39d873f055a00cc05088c300c603cc05285cb2bba1a4434a80e92df102962a680b681430d6441e8033055a1cfc39d83b100ee202c85c8f6705320a54050855101e602da050c0a501cd01c603b880b21720d6441e934306321e1c3c7878d07560eb407980a10e7e00cc05b8071017a1c44b7c40b787d614ba050c7ab067e066c99f407786b201dc8dd80b7003101de1ac81110e761cfc05083b7003201dc14c80b78b2e29d41a88a5a80ef0c7403e8061009642e415090570cea2a2c03b8596814305440508793095a519203ec359107a004c40483b70222054427280a10dfe079409c95a51e2a0cfc21c803280f7163c053407794fe1cb453d40618096018403b807d00f602dc2d78572816f01ac5d3407d8096018403b807b0b5e15cc4ee89db0b7644145d48b730e8e055401f87b517023b4c5d580c7280101ee2d9883712de165c277901b220a29ec0918a830b223ae41344077805e2a2a030c02f151600bc0308a8b0b6e29f2030ca7f14fa01662da94a101110086025802f00b216bc03081ef20ae3d9c8dd835d25de19d408281130e7600cc01085f500ee5bfc4af8ff1103601ec401957880f7151c2dd94b50a4501de2a08bc117662eec5ce86a90e861b2c32581b280c3012c13480590b5e00bc2e280610d9a556c4b0890306b2044418080770b3a1d1433d8f6d294e172c324895b0b4901de2d7804b04d2556c4af881b12c2240c3a586cd005e1d0cabc8f6d294e162c32482330b9602244ad821d17510186017807680b3136c0178059055a46ec030807786b203241654061809600bc26d8059055a46ec134808900d6556c4af881b00c22c642dd8f5116e501ae2d98a7e80c300bc2e2804b199a1b3426d8059055a46ec04480610ac2167428e874b2ab61d141ac811114321ab44b18961268620f4180871103b6240c3bd8a050046192429183cf0c5101862c7872d1e5631842d48b9880b302242e2804b1516165c02c8ef92c2e3b4c2c78c6080b316cc13e402f80960de49e881352396540c02c90b92c1200bc3e5818b06b220f49a1806100f601ac0708269006a2a0c5f68a7c80d7008c2c585f50b5a0f3c239812508c501861ac8379107a0d0401983430d2e3d9c9a195dc80b30d64a6c8379107a00cc39f844700b2120c24283c5107a0f4c019405986b20de441e940d29b21b9c0fa837904ea01dc0d480330e7e4d0c045858507da02cc30e83c480670ac4011402f80c200bc1d28379268600cc09484eb1ece0d0c46186970c5500ce025802f00fa0de403083a5268601640198f67068605040fd85e9291100ce0178505009601841d283ab031603cc1bc9343047a5c1402c87fd0226008c03a808b00d60224019803480d7036c239843900d501861bc813523960de4030802f074e08f40c59343026a04741a181fb004602dc01081ac816f012c017806103160de41d3823d02a247bc85c80b904d101ee9a18113004604d4010406186f201840c580f280c3049c09a807b239608f40258061217209a43e580e10e864dac13c818b06b20ec401a8485060207c4a29948714d501ee09a804b217209a405b8d2700f602e6017804b00c209e43fe87cb011203849e887430b8e00d405c8d3f2af2254c4ab8903103a02ec91c8a65017b0d5c7b3812b25f902ee3e580e10e862b6462f8a948173171c3e580e1011202642c7848c816f062c1ac827103920ec2035c06b098901860c5802f0ffa001c044804b0d521b3c11e813506f242e41ac826926861d0c28287dd27a203dca818035122201842c792410f6e19244aa8953123a238448185b907963f7405b8add04f62a6205bd4530c820f740d2926903922a4c5328351045901860258269006a1d4400f8a9515d22b64182802128a6110474292f100c20f9c32491d8816b1d1c27e40b38e76081a058c6c1032d02a63558850814718142d1409d897610b204ac5a904fd024e355841e81231844070408f8bfe038200ec01d2bcd01e6009813280ef0e1420b4073848a462a035c4d5031901a621186d50faa257c7f8856f0e5e1cac1934055820a0e6a026c5910d5e13243ce82a7069a1efc4a984cb126e186c648814b031d012e026804b0a861e7403580550f961ff4b018b112c125a6c87f8dc50fea0da456f8ac1155e1d2457e8b0509920aac30b874300d2525441681e30da6229c4a9868f066a159c3db406b809a150c357901b15a101560358ac11612012c2a18055282229b454d8f51129a01cc56f88572b7101ce0358ac12c660156026806b15822c24557807315be16f48828afd153601543238a8480e7150c026807310162c14584804b0aba46d480d82f880e7013480d806b15822c24025855d0a860be403986fb160a46d4b198ade80e7012c2ae854305f22b440358ac1161201345578073160a1d0c8da91b315be2a142de864680e7)) (q (ReplayFast.packedGroup 6 0xa9c0ef80910b364dcc4af88a5009e0cca000c53f01c201bc049808f00d20c843008369003a001c054859b017e0ec403284d3000102fe070801b03561b340348089145a258c48e876504ee0a1c2dc8519087e1484a5f8152815303840378093011e01a400d81ab0eca0da41908601076600740038f550b8654eca9e86e9022a08ac0a6866908620a3c0a240938632006a047c08f0123584400e408f811e1cfc034808901c2006c0d586cd012201bc00e80070b3628b44af88a525ba14642cf817f0001024600d808f05d60abc00e837b0b2e02442cd87650b3e10d42a6918704560f04b5e409180d2022400d806f054e007407087550b6a013c5a6408f803a587400d406f803a006ca8e8574805702ec425401d8056038403485d50112006c0d585890be2108c15994250b360074b198574803b038448e92e10d9a16e40e086ab09362354828842300361e7c00e859706f608a42b486172baa01ba00ec4230f3e0dbc0f180a8803703843cf8595003a15d4047836d012201a436680890126148435580cf03c6006c2c485d5084602a628a940e8037001c00e808f003601a404980e10b2a1d5c048857506da3f644b1891d011214849708649019e257408280a9047a0e244af88a50a7e4b7428c83610d9a16e413b84ff0762050c67c80be815302a404c40cf81c216543ab801d011e02442ba836d1fb2258c48e80690112024c29092e10d9a16e40e0849b0d56257c452853f25ba258444988d50556042c19a80f70d1a07a497a844f089a162c1e391970a6a033a085c0e10b2a1d5c00e808f012215d41b68fd912c6247403480890126148497086cd0b720704324849b0d56257c452853f25ba235400d8007020a59848288589015313fc05440bf9eaa166a054cb5d0bb5024e07085950eae007404780910aea0db47ec895f114a14fc96e85190b5247a421b95970b2d01a6405801a803b0074015c0450a41007633d80690d560384366843b0b2a1d5c2e885cf0b12108c00e80890132175424d82b3076a02a4804802b11aa24744b2840120a24b8440e80bf10d500762c48423021603840348007022e166c17194250b160d640aa853f256a0504097806901c255644b085950eae108ca12858b02161b341ac8155028202344b1891d20aa165c049837111c221f443c85cd0d5617442e785190bf607747a08367124a336460c86f5042215a40db84990572007443284df1911045e085905501c216542cb83710eae53b44b1887d021601a42de8173124a14641ab81ef256a0d14a7f82a30e761cfc16b8568821701a407085950eae041408b8589043e166c07b810b0b2e0dc4a7689631232048c22e955f220a15a2085c59500d2041408b80f702260d640708589043e166c8d1873f006615242d383d309d903de2c480e10112175466994b480d303842ca810b014204942cb837101ee146433d843b01c2162404c85d500d103de0708595024a165c1b887570216028421d87ab06ae07bc07b8179029e162404c85d50981049609281332cfd04961bb8359107a4d0c0c5410b8122117400980e10b2a1d5c05c810b033615a42cb837129da258429f88931ca10246066801a807303841ca83a100721464048845d09fe0c6440585d5094e1652048c395074200e41d5853f054e038419083010122554c3a283170b2e04944a0888b057d049629f874501c21d2c3bd8649252e04940dc807dadda4d1c0c340398a7e0a9c00380e100fa117427f878d0072165c4e9927705c61d4c06bc95b0ad100e603e845d01c20c041d58319007216540c180d6807307ac01c407d8a7e0a9c07083210122554c2cb81eb0a7e1d1407083010756438c1d7856904d61b440c182db22fa01f405080bd12c20224af58c090b1101f63a280e10e96223448182bd0ef651a40b68649024a06e2025c07d009500c6375803081db1bac076400d801a012a009c013009506e69fc804a836b07b4025407980f2012a0d8d0cf009506b637582ca8357147c02541a98592012a0d3d44d009504fe09f804a81631bac05841a1aad2012a0cfc2fb0095066e15b804a832f4fc40254195a152012a0c7cb6f00950636968804a831708ec0254187a04a012a0bdcf9b009505e6303804a82ef54cc02541758dd6098a0b8c729009505a625e804a82cf539c025416399d2012a071c0e3009505862f6804a82bf102c025415b8dfa012a0acd0290095053e800804a829b1bac0b4414b9996012a0a4c6eb0bf1051637595fe827b2fbc02541398976012a09acf3f009504ce252804a826305dc025412ba8da012a094d17b0095049ea7b804a824b1bac2eb411f8582012a08ecbf30095046eade804a8223543c025410baa52012a080d4cd009503fe232804a81f74a3c02540f9a8ba012a07bd00b009503cea1a804a81e34b6402540eba67a012a074d1110095039e863804a81cb24ec02540dba092012a06cc6570095034e335804a819b202402540cb8e06012a064c6dd0095031e36d804a818b1b5c02540bd8d76012a05dc6b9009502e635a804a816f1fec02540a5896a012a050c80d009501de38c804a80eb1c5c02540718e3a012a030c02307da16b2017c45b005d00861ac883d268601dc0388359268620f403a867b00c6008c050804b005e018401085a707a613b4092854906720b9c13485350e96556c4b08903016e) (q (ReplayFast.packedGroup 6 0xac0168fd706d21f3c2d7801b003a1dc42ea87a909ae14fc7aa8b9108661d140828569009215d430086e9000e03e400985190afe077c02c88a9114e246448193110c9202e403a81670072541ca9e80ea800f0384000845d0e9600ac0168fd70092180400e87cf0baa10cc7aa801b09ae16bc00380310afe541c0d6404981c200ac000845d0e9600b43e785d5077e3f5a016c02d0aea006c01ed633003900b64af88a501c20c84016803d0b2e1804781853e807b015c016895f114a258c48e80610112012429f803d22710126070804900c217544af8ff10b1200b404494b50a42015c4b0890312c6247400e800108ba1d2c1b48069029214fc3a287790a6a42ba034c02b003a006c87182290d5a1462030c95f005a015c0348369114a25844818963123a00ac00e800108ba006c0aa853f0e8a0a9c03083330cfe077c1148519200e15a2030c53f06420182034c321114a14fc8b180618136037202bc02d0642257c45280e100d2015c30091390a7d015e034802d0642257c452806100360dec0248589005a257c7f889631232015c070406980921624016895f1fe2258c48c80e10036078c0ef85970a320dec02bd0e3023615a40c1894b0c9204c405080890baa52d411c4049805a0c844af88a501c214fc1538b470b2e0124027851903be0162027c1eb02b101264af88a501c200b400d801d0a7e0a9c5a3859700020c844b1891d2b16022401e805923d2438c290856902922f6a01ec01b06f600ac00e800101c219fc0ef82290a3205248f492e10a4100b6070879f000211743a58961007a00b4324853f084a1d140828965103a240c4b188d5003a17442e78f5512b616242b481490aca15ac327864d018e435c0bb80b90a420f1c009813900ee022424b844b0bce5adc5ec403d805a192400e861701ad00b64b0890312c62474070800108ba1d2c01687230ef21dec18081030a7e0c2c29a86170ad219e400e84d100361dc427785d10b9e03848578521007a1d0402480c5002603640ca81b523ea0ba43f74049a5c2574c5bb403d8c2e15a400e8001000e31ac63680d9220a0342016c53f020a258c48c80e1005a15a44a581830092165c0278589020e0424190893d12c2240c446802b003600743b884ef000211743a582c50f3e17442e78745054e10943bd84cd0ada0c04677837b05ee0ecc39e86e9011600f40f3868f0d4e1a9416181eb0afd013e7aa801c809303844b18919005a15a449e894b12c2062400e810509de0384000845d0e961e7c2e885cf1eaa162408481070a7e00f64818745084a1de426683fb2a3d00b64b1891d10fa00ac00e80e1005a08f41b791051ff602240c18fd1007a4b842fd82bb0a4100f6093801c805b007400d90110b2d00ae00e801b01c21b543688597202215a200ec0e10036007436a86cd0da2165c0808568803b00f4290802b020a166c070800108ba1d2c00d8007005a1f3c4af8ff1003a031c97185892282022405280490b2e013ca8d8574809f022400080070256015a024c0b902e10076015810525c600f429086ab01c2000422e874b000e00ac082802d0f9e257c4b0890311c2258c48e859b00360b143cf85d10b9e162426484230a7e1d14a8d85750212041c3458425054e0cac30c861b003a15a440983490afe232c42480b1009e025c3248c32807b10ec01581050b360384000845d0e96006c162800700e600b480d90d707b616243e780890b9619244b0853711c2240c45185090efe0f7406f9649026a212406888bf00923c1a015c59b000e00f44b1895f123a3fc4015858905c630ec99a858b0cfa1a0c211852100cb313c1ed813c809f1dec3bc96490a1d00ae01e802b12be22942ba804f0a32077c030c53f00b30a9c06e8332809f03843d4853f054e2d1c50f85968057006ca8e859b007a013c02c806901c215a4368895f1fe2001c2c4892f266a162c211802b0a4101664b1805900c21462015c02b0176065c07d80c70b9611fc9b5960a80c3504400d40598ad22474000845d003605243568cd90b2e0e043748582809f166c0708007009e006c1ba801b007a257c7f8859b2a3a0d642c4883d26864cd421180610a4100f6070800108ba1d2c00d803d0aea016482987cf0ad21b54440859680b303842cd8007009f0164171403d809e00f403480e1000211743a595210b2e0c8400d90530ad2438c2bf404f854e14fa01ec0e1000211743a5803d11f641a4199868500d21f3a01ec59b01c2000422e874b003649dc2cb86e9007a013c1b4806920a615a43b781a31e660fb403240698b36001c070806905c5013e070832f009e1624034c5b508b101967be8247010e43ca01ec0e10b36000422e874b000e00b43e990530f9e0da42b48683007a4cd42c4401d800e041400e832d20d2259c016804f81c2000491f845c805b16bc14b82e2803b0414190859b01c2000422e874b0036001c1b48601003a4a5c0d186491cce14fc0168745007a16242648493127e1dec18080f503b100f600d81a31cce001c01e401d820a166c070800108ba1d2c3cf80070ad21b440278783003a1624263802d0f9e25844b2890309e2207432481490192004c05c8075014202249bc85370b16058a027c00108ba1d1429f401d8b36001c0708783182a1624269802c8003006c070801d00de00041a481ab00d20d84044853f0a32) (ReplayFast.packedGroup 6 0x124374803d05022afc56e8a6b2736042408383290d625664556877100a6192402f861d0c4205ac030874b225e1f3457f8acf03560c641e88cdd05fa09dc01180af079901864ce80010e8e08744e881ab099a2bfc3448e7d0a7614f4185882302de204a02fc00123322b743b8805f043a004c05c80d300fa18aa02fc0010e9644bc57f8acf06320ecc94e4053811200040158747233220dc010802d0afe103c4af90530b1e01ec024803d15ba2afc9cd8aad0f761ba44aa88d500a62bfc18c8b5c80a7000431180130172052c03b8acf00a305dc025c4971e1d00f6000804b273600f494b95c2807b000401e80d88093000475f804b249e55c40248a7c8097012c55c402d811200ac01080010e8e466441b858f005a1edc4a68f3b00f6414c028805315863a345708aff249e0fda029c0530c920224000858f106e00ac01080510072004c3a3802d0f6e253479d807b06d2254c4818e7d06021fbc0a8816080a7022401580210002163c41b80510072031c00980530e8e00b43db894d1e7601ec1b49053233203cc02f95352ae2036c0bd847b06c232f202fc00115863a345708aff249e438cac9403980720002028c0530002163c3a3802d0f6e253479d807b06d2414c8cc8051249e4e6c1b08019019a1b343968057002a55c44ad929701d9005600c80cd0c921e3466e8277002a0ec202bcebf23d22b3a028c0010b1e1d1c01687b7129a3cec829919900a1014e000858f0e8e00b43db894d1e76414c8cc834d00a32ae455f804bab2201260008127007b196401ccc6104d100b6000858f0cee19f435786a900a2004c1a4834d156e027c0a580e50c4203fa010c02d0cf600ac044800106b200f40108aa914ce0dd4a0686b106a23d4453f8019129a1b5479d8a2d15b202042d79535007202ac5764021805619ec016803d06b2022400087cb0b1e20dc010837720aa503408291f919b6012c59b402180021d1c8cc858f00422a9c53e86d500910086000858f06b2008436a804914be1ac41a888f11f8e04143a994fd0f8d0126000951b020a47e466d88f10e9606ac3588a6e804329dc1ba8020807b0d64000874701120b143ab803d0b1e20dc8cc8f45020a415495a8053009229f2029c0010b1e1d1c3ab8f4513a215b410e86d5236601441a8812914c501260008a5b2b2a0d443688fba807b0d6400087470f96299c35883511ea2428400c894d14fe3cec01e85af0c8e302a01ec35920a640240248ae88073414c54187c72ac100b6044802d282219ec5548837000219d401c912f154900b63ab802d007307bc33d87ab000200ac3a386750132282c00980bd034e05f408f402d8cf60004015874701121f2c2d788371816191c035900312be206c89b8675159500ae01c802b0cf62a52015c039005a29d436a802b0692022400087cb0b1e20dc01e846f2822491452e81052c1900f6000858f0f9641b40538a9111e604149228a8d21ae1d5c32483a90cb20364401821c807300b453a802b011200043e58a8f00fe043c01c86370b1e20dc836857100aa2a4201cc001005600b43e5810f011201fc5478a75007a00e42c985a1152100f60f186d500021e7439087230e4e1ec4a76896312be1a3c45284210622431201cc001069200e401e81ab00262a74603895f103644dc1338a90807b00044f0813715262e4454c4039800204343c091b323622a7454880cd023900b601587cb011200040168a99007215fc87191e9021a2a44060906d152a07ac3608df0807300ac1a4808900020ddca069021151a041482c8757152a163c41b8cdb1e8a012c401402d8da200ac0448001005a257c7f8881b007215fc0f591e9152244dc39295b30d8257ac54a403980560d2404480012042161408286a70cf62a542c7883711e100b6368802b069202243e590531ffa28b42d7883715262a547aa802d23463dac7b88032805b15fc06081eb02b200c4086402b811200ac54e802d0002063c3668039282e2a643a9803d151e504408c8a5d1f762a5201ec02b153a0224000803d0b26064201ec02d0072505c54c87530002063c366803d14ba3eec54a81df0d5249543de8fc7129a2a4c2d78f7509ae1514a4d8308807b00e418c802d06f61d9426c86c10f320a1c1b087ef046a487201cc02d031e1b340008a8d007a2a3c12d88830b2600e201eca8d0eae00b40c786cd000200f452e8fbb20b22a5201ec3570d821612016c00114ea00b435487d1151e00f454896510936164c4a68cd11e7629748019411151900f60008a75005a1aa43e88a8f007a5044a698932807b1f2c8d390d70c920ea2016c00103562a34801895f103659440788a9080570224000802b002600f453a86d5005a1abc3588a9114ba405c1b08a8f04ce020c029403d8056004c3a580010e8600f43dc802d12a61b444818a9900ae1e041ac80490031015e1bd86ec809303241bb8585234620f406580b2807b000435786b100732a448f48a5c805b1d2c0008743264616bc41b915b152900ae3a580010e861dd404487cb0d5206b4366821d1396291454a85af0b0e2a4a00ec001152200ec564401b80022b5c2558a8a800f040453f4001803600f400380e1000211743a5802b005a3f5c1b4801b003a18042a484d10dd21dc4abe83e507d6060401c802303ee593201cc18128e63dcc056805e800f0384000845d0e96)))) (q (q (ReplayFast.packedGroup 6 0x1afc2c24027a2ca30bc66c4023800e2a84000808915e2163c0134021800e2bc45508ab5000202240108b0d003213dc0b2867515ae47744aa895311aa240caec86490046126ca1183c726a1008e00980bd036100860008007004213dc00c4021811200040038af10b1e2a840118ac70042009e3548dbd12aa247433a8ad70936009c13b8009050e1bd43678062804f001c578808900022a842c78dbd12aa2354354867515ae126c828808d25f900860038023158e2a8455a82a5002602f40cd807915162c0c1d1804302d20c041b490650042057c06a805d0826039a011c0071542074400040218c9201c2003c0010f9600ac010802d004618b4013803d0c6e2aec261924f07c629fc94b80070cb200e201ec02700460084000802b0e8e022402787bb129a3cec023803d00a6015c3b7819480af1f2c0008503249e141a029c089005600840118027009e011c01e80010e8e1eec4a9890300a604045518b911572317c0c78ac280a700ac0008089273600840118027009e011c01e87470f7625347ba8f3b08662e440298a2d0d0a0c4402c405382022a9a01ec0010e8e1eec4a68f7512aa24743d4862d0f961aa4366925517222ae4532939b054e493c96e806d028e29f41b481050ede03f437181a325b6418413b8d85010a1a8c03385af0079011e0118b9100460004013802b008e493c9cd805314fa438c553405381120004013802b008e0a9c3a3804f0f7625347ba8f3b145a1a1421983110665011e000802b0e8e0224011802100a6011c55b4053804200040158747004e022402787bb129a3cec011881914f21b545168b911571013e0118021000200ac3a3808901ba0d3402780478f52000489b894d1e7610cc5c88ab926e628b407c86d514f1009e010802b0002009c02380dd069a0122023c027000202242c98023004200ac02380492736014c55290e314f6554c63e8ad30d5206aa029c0270b42011a024c5a10bdd011e0138021008e02542f74047804e0224000859300ae00aa013c001004618b4016802100561f2c31b8abb01324e6c1538aa90ede0f8c29889d306d229fc0298a670d623d444aa8007123a2ed436692da804700b4000802b008e1b4402480230b16009c53380990d623d444aa891d00c9009e0448001005601240118593004e015e153874725c60414036809514c5009e0008023004201242bf80470ea61b44016802b0e8e298455d85ef0d62579489f4023804201242bf80470ea61b44000802b0e8e02243dd8955129a246448e8f3b20a63ff451685af00461ea4219805700be135c7aa810500c2298453c806b00d2021c013406b92aa247443c8691018e3364a3c916480d329e4352806907ba18d412180b90d7e16e455b4069892a49f4245406180021d1c153927700da296a02fcab919be29f202bc089008e00040158747004201242bf87bb129a3cec829802308661ea42d786d1145a1d4c30b86e900be1a943538057157229941538b5f00da131c1924057811200040158021008e01242bf86d10e8e1eec4a68f3b145a414c011805f08661ea47fe83690b5e255448c8753005a1f2c26b8f551eb2015c0348ed900c21d8c13e815b025a0062034c6e90ea61b441ee83e50c6a060c0c0826c80bf10cc00087470f76253479d90530b5e3dd40ed81f303ee019c082805915721c5400087470f76253479d90530b5e10cc0f981f700ce1a5c3748ffd06d2254ca188257015a017c55180610ec610bc561406189ae4c3202fc4d708661dc498185332a0a3ffc0fe95070761008e0448047000200ac3a38021009215fc3dd894d1e76414c7fe83690b5e255448c89530ea61b4430b802d0f961e7455d8a670986302c15392770d62077c49b8a7f0d1e131c374842100ae07cc0fb802300be122a011c3eb0045017e24b86d10ea6015c0fb81f30dd21dc4000802b0e8e022429494310a6a541412b80ad129e07f401181430762048407140578dd21dc402b8529092a122ca82963d03320fe202bc6e907ba0f9431a818307f1012602387530da2185c0168021000200ac3a380890f961e74024863715764e6c1539277232a2aa453f8369050e07ac02987bb12aa254c4a68919126e3cec26390530b5e302c374921b0ee209b405781830332067431a83dd0a5258f43344053a3d20262024c0470ea60084000802b011201242c58593009e0d34153927700a61ea421981a101f229ea029c001069a1d4c30b87470d52272c5af85af2aa1013e2d08ab68093011c3a98021000200ac3a38089042e414c505895f0026206c89b91eb06920d341338ab6808f00b4010800100561d1c04487cb15d22afc3d4939b054e2ab402385b515ba10cc7aa8f59020a162c036924f14d62a0c01880f8808f00ac0108abf054e00b457480010e8e022429880490b262b3c26980572372011c5354049804200ac0008abf0a623afc9cd8aad005a2ba43a387cb009229ac0f580530eaa013c56e80311ea9014e0008a0b02b10126000802b0e8e008455f834d01121eec4ab881d12a6240c9cd8aad054e26744cf802d15d201b40828049141606ac7aa8aff15ba187c29b90d5061a0c2c2f191e30bc901260008747054e01b408287551eaa2b72016c021000200ac3a380890f96163c41b9199005a15fc3dd840f0b32253448489151282257c43d888f202601ec8298fe706d2) (q (ReplayFast.packedGroup 6 0x2384481881d235a4f442d78973152a016c549400b869a0012004c0090002000c088837d2dbe09a43a180890d5200bc3d386e5235a4f442e385af004a25544a98957123a2384481881d001a002c8718017131629f455c898d15b2078c340858f03c2015400e401780060024044800102220df4b6f82690e8600bc8d685c7004a254c470890312ae20749e885af0f4e255448e86e5001a002c8718361003e1aa4162874f0a6e187c86a830d0c9253241ee848508e649a42868a7f157618dc3408d4d05ba3d92004c001000604441be96df04d21d0c04486a9005e1e9c2bf87b912aa254c4ab887910fa24744708903103a002437291ad27a2171c2d7800d0016005c00c90d50c92532481c83dd030649a453f8a6703ba1b3c13c8c190b7258e200cc00301120004088837d2dbe09a43a186a90f72255448e800912a623844818957103a4f448d685c70b5e1e9c372800d0016005c43e88791316299453e898d15b233640ee86cf04f230642c781e10c924f0c01b9038802f0df49e891ad0dca1dac3d38f332b8a068c24283ed07560e1c73382f7206207dc5cb400d80021d0c3258bdb21aa0fcc564400b80022b744ce805b15d1002690b80038112000c0058021000200643a3802f00125b7c5618269156229bc153806d001a3d440828ae104ca0fbc5764009803200bc000836906fe00245378a5b14c257b40d4400986fe00241b4802f00023d444a68f75002e4b740d487f7094629e200cc02f0afe2a7452e81a91f0a1fdcb6f8a75003209e41c74021800600bc005857f011200043a18021151a2a3c52e82ab209a077c036894d020a3dd419689f506d229d45a5826515260fbc54a402180021d0c044800b000600bc01080231546297c1538f5100da04149e88aa70e9e0f7c1328aa88047000c0058089004200bc2bf802d00464f440144023804600041b58a5b0d620cdc29b93d114f900b60008089001600b47a891dd008a298a016c089000600bc0058b4b00520a9400080210e8615fc4aa895311aa223448181932bb2317c0b6864914ca01b408282650372435c3148ad907960f1cb8c402980021d0c016402380021d0c0178023169600a4016ca6115723d448b68c5e805300043a18bbd1282317caf78a6480470c1415280010e86008c18282a50ea200bc0008a7914c23d444a98893180609441694021805e15fc000836906fe00841528305005242545304029860a0a94000874300473cb492688a6804300045518a5f2a2a29da00bc001153a2b0c9138a868017002c001802f011200041b08017002602dc09f864900460634afe80190c6e00842d8822f00762a72010c00115720d34549401786c200040058803000600844a98017006a240c134802f00020c14aec94a70c921b043138273085e4a941a696fa802f02240058269002e14dc29a80031526134400090af1522164c24d8fbd26022a6200bc0030002002c401802112a6240c1348361002e2a343a886890c92192c36092b306762a6413981a5291d0086000802f2bfa009200bc00b04d200044018003005e005c5518c631282206c6de80490049005e00086a900060cdc01a400b800606a43fb90b500061fdc3af87930006002c1b0802f0fee022400081a9003218dc01096df0726163c004875f03fe1e9c011802902760d84118862109c2005a014c0891aee089c23d81751aca39bc68d40238d8e027c2d489d5102900863af87f70f2d002e3d280038002001c550800b00062ad4152802106b200440828f55000e2ad400180011542002c0108359054a00a40084021800e000c0058a73000213dc5508f5112aa003c4a9888d120600640118021156a0a949988010804300043ce905925822a2c56b82790879002e001867b000e2a8455a836100160004563802115ae47a404f8a8b018657b407240218002001c04486af0b262f3c54586c120dd002e0038ab50006002c55080890cf6168456380c30035002e0b6800715420a940008747011241648f4816515ae532c89b400380420d84003800101122ad45508747054a2bc42c78a7323e60fbc5728953120622344aa88d50042000c1a4802d001600cc58681932bb205b432480010c5206e47a983c70dde508c56b40338042000c00580070002022455a8aa10e8e0a94578858f23e60fbc57287630a9a03a43c9910704f21964336838b00ba2a2c05686e92ad500b60008089000e2bc42c78aa114e647cc010834912a62234481802301a20e84358874707e22d746118649005706cc0154023800e2ad455080cd161a064caec816d0c9206e2010c0890002001c578858f15422ad40108023019a2c340168a7309ee47cc4a980b9085d00b60448001000e2bc42c78aa10e8e00b456b80c71fba2b1c0b2848923d22a2a016c0bd011200040038af123ba25544a988d512065764013c64900260004063805100ed008e01080890002001c578858f156a2a846de80d112aa253446a8f7500462b1c0b289f5001e2a2c013828723d22b5c24d94b3011a08c40b69080804f001c53980270057011456b402783be001c55080010112163c6de89550d5240bc5028ae507e2308a011c007154200040448af10b1e36f44aa88d5004629cc27b802715ae40bc24d8ae5284633441e38a8b086240848d181130065009e0038aa1000202242c78dbd12aa247443c80271516) (ReplayFast.packedGroup 6 0x2d47a88ab714c61eaca0881ef0d822a9492595d9159e19249598184800f00144c389850006000400886a90b7a44140918acf013a192c0038aa51b3e06fc3239702800f000c8828acf0c9616f43668001152205543e0803f092e002c55b400580063d5c00886cd0002004c405809d000e09f400285bd220a2ba454a864b02aa1f0401f84970c6e361a002c0110002000c009880b000e09f404e87431eae1b343548ad9001a005caf98f37000a25544a68ae90c92247479d92970dea29fc13c95550011005e00b8011000209f4001809d0d9a1aa41a4801912aa253448e8f3b0de219243258ae9252e0a4c53f955515750066008801b0001005e008800104fa000c04e86cd0d52556c9f4896306922474378864b15d20a4c31b400d80063d5c0008013101602743a1874b000e004413e801d058a26444c986cd0d52125c24e8499002e1a2473e800d2ab64fa44b1895f123a206c07780192895003629a80030b5e003200ec0110002250449f881b1e7657cc816801b908a00661a894030011005e008800104fa000c04e8f570d9a1aa4324864b0dde2ba494b903914fe060c00b874b00024fa4ab9834905262aea00bc0031eae004400086a9108a31f455d83590525001e0018013101602743a580010e863d5c00886cd0d5217343ce859125f21cb421196050b5e25544a988d5123a240c2288eb9000e531c32486530ca2005c4c68add0032183429a85530efa006c24e86ef003a3244700868f0302057453e81dd05090076000874300061734778401b9c4e373437a40198002000c405809d0e8658144aa88d5092e180ca1183c716fa316200bc549230e012c306401380063d5c008800100260274a6b8555024603d400a8ad9154e16443968dcb0b5e1ed430581570962028c02e8b7d228e3b042799490802b000c008800102aa1b3435487b5091e16bc24b84b1096e109c02e8963241e451a009c74b00021d0c0018f5700221b3435485cd02aa004c2d790350c1e0ef442285350aa612dc2bb81af002a164497c96051c6a40544c5898d12aa254c328891d12065adc3644015800605543ba8011000209f40fe80430cba0d241ac8a7f2aa62aea009c011000605543a580010e861dd436686a92ab6272c3968c41069218dc13e864b05262ba2008c139000500360aa860c80132aeca088a66800f0554001c00700120034581800300221cd4578800115421d1c009801515ca44c48d38ad6802b02240008003002606ac004800700222bc42c7800d1606134400b96330a9a40444ad8ffb02ca369c54582ef0d9e0d8400a4013800e00240068b030006004439a8af100022a843a38089161a004c572822f2262192486b8ad680270024003800d1606004c0b2801706c206b40934017800e00240068b030006004439a808915e200044ad864900260594207892920222a2c3b78a7319b20652009d633000500460038009001a2c0c5c88009000e000c008951d158d004600080130d5200440828016802300240038aa1054e0c840068b0300060004008868121c62a2a009c009000e2a841538321001a2c0c00180010026005c082801121c62a2c34086af15ae03640a540178012176a006c0010012001c5508747136226cc044801902ca006c586801f23d625544a9895711aa240c40e8017001a2b94009853721aa187c324864d0c9e0c3486b80b902ee2b5c1e380c700ee125c2f58bd90895005e0048007154200640b28001003e47ac4a68f75158e0a9c00b801d1eaa0414008833303b6056200fc009000e2a8400c8ac7054e005c04480010b262b5c82081050b42004200ec0070012006c58680172a4e003200dc009000e00640b28ac7002e00045508747000606acaf9894d1eea006c00e8f55020a54640188a8a803b00240038aa1002e00640b2801b00022b1c15395010021006e000800303561d1caf98957103a255448e891912a600240038ac7054e1e745729495048a00240038ae50eb2000c0d586cb0112000418c874715ae006c31d8bdb09361924aa5853501ea178c17a84fb2961006600b951d0005005e004800700062bc400c84c915ca58cc00f801d002e067a00fc017003a0224000800700122bc42c78aa1000606ac0b291eb12a6240c4aa88d5158e2c343a6801b0012001c56b80bd15e2009c0038009000606ac586800115421d1c3bd8301002606d43f7401b8012000c003808906d20dec00d401d81120004003800915e2163c5508003002e06ac0b291eb12ae20744a68f7512a6240c4aa887911aa2b1c00c87330c2e2c343a68747136226cc162879d14e6004435892dd03be15ac2b69599017201143478ad70da6009c1b990150ef622dc29d853d0616209a00cc0070012000c00b81ab161a1d34044800115e2163c30b8aa10f3a00645638165084a010200cc009000e2bc40018aa101120004a088a731ea225348099633008a2b948a08ad6802f0224000800700122bc42c7861715421d1c4d889b30d5236f44a69013002e13243ac83df125a4d3c5af82a8802f000c003800901120004578858f001a2c3418c8ae5002e19242a6954a802f0024003808900022a8436586a90e8e00aa006c089000200240038aa10d961aa43a394e50c9614d429b81b315ca42bc56b400980121fcc001400980120004001811106fa5b7c1348743011200bc012895312ae))) (q (ReplayFast.packedGroup 2 0x58140269321129a2b1c0828359248a4ad40a08ab5025e4b9427b800e801313bc0028ad71362000c2e680011eae441457888011605001e405848e800b000c80d80030b4e000c00280071592002404e880b002900260008005000e2b2400880031eae0b84213895f103625844818acb09921d543ce87431522) (q (ReplayFast.packedGroup 1 0x243a38b0d0f6a001c2d784970ce63d5c572913115e100260028ad700222a8400080030b4e05544d889b30b9a1e743a180091eae2b94578874f0992) (ReplayFast.packedGroup 0 0xc0aa80110002138c00140018006406c00185a702aa00140008ad71542)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35683 : (runProg 6 (evenMask 217) (s35683,get4 s35683 0) p35683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h74 h78 h79 h96 h103 h106 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s35683 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u96 Z3303 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1081,Z4364,Z1081,Z1081⟩,⟨(R u4 Z1833 4),(R Z5414 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2495,Z7430,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z212 65),Z3545,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1203 u32 32),(R (R Z4930 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2016 103),Z6253,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2726 53),(R Z7632 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3746,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,(R (R Z5049 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2207,Z6839,Z2207,Z2207⟩,⟨Z2895,(R Z7807 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R (R Z4067 u15 15) u79 79),(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨Z1590,Z5214,Z1590,Z1590⟩,⟨Z2342,(R Z7214 u64 64),Z2342,Z2342⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3341,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,Z4507,Z1114,Z1114⟩,⟨Z1871,Z5485,Z1871,Z1871⟩,⟨(R u114 Z2602 114),(R Z7467 u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R Z277 u66 66),Z3587,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1231,(R (R (R Z4951 u15 15) u79 79) u90 90),Z1231,Z1231⟩,⟨(R Z2052 u39 39),(R Z6445 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2750 117),Z7682,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z681 78),Z3803,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1447,(R Z5073 u90 90),Z1447,Z1447⟩,⟨Z2230,Z6905,Z2230,Z2230⟩,⟨(R u57 Z2914 57),Z7843,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z958,(R (R Z4104 u15 15) u79 79),Z958,Z958⟩,⟨(R u96 Z1645 96),Z5280,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u78 Z2383 78),Z7245,(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3386,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1132,Z4644,Z1132,Z1132⟩,⟨Z1937,Z5568,Z1937,Z1937⟩,⟨(R Z2661 u113 113),Z7518,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u4 Z347 4),Z3635,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1312 u10 10),(R (R Z4975 u15 15) u79 79),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2073,(R Z6565 u64 64),Z2073,Z2073⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7729 u64 64),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u78 Z702 78),Z3859,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1496,Z5111,Z1496,Z1496⟩,⟨(R Z2264 u42 42),(R Z6970 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u4 Z989 4),Z4156,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1689 65),Z5311,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u103 Z2435 103),Z7280,(R u103 Z2435 103),(R u103 Z2435 103)⟩,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3472,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1165,(R (R Z4907 u15 15) u79 79),Z1165,Z1165⟩,⟨Z1971,Z5837,Z1971,Z1971⟩,⟨Z2698,Z7582,Z2698,Z2698⟩⟩,⟨⟨(R u1 Z402 1),Z3719,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1374,(R (R Z5026 u15 15) u79 79),Z1374,Z1374⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z6763 u64 64),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7767 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u65 Z843 65),Z3883,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5174,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2299,(R Z7030 u64 64),Z2299,Z2299⟩,(R u121 Z3027 121)⟩,⟨⟨(R u53 Z1036 53),Z4239,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1788 u39 39),(R Z5359 u90 90),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2472,(R Z7361 u64 64),Z2472,Z2472⟩,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u96 Z3308 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1090,Z4396,Z1090,Z1090⟩,⟨(R u4 Z1838 4),Z5422,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2500,(R Z7443 u64 64),Z2500,Z2500⟩⟩,⟨⟨(R u65 Z219 65),Z3550,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1211,(R (R Z4935 u15 15) u79 79),Z1211,Z1211⟩,⟨(R u103 Z2023 103),Z6305,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2732 53),Z7641,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z619,Z3759,Z619,Z619⟩,⟨Z1404,(R (R Z5053 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2212,Z6860,Z2212,Z2212⟩,⟨Z2899,(R Z7817 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z930,(R (R Z4076 u15 15) u79 79),Z930,Z930⟩,⟨(R Z1605 u79 79),Z5221,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2347,Z7223,Z2347,Z2347⟩,Z3088⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3355,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1119,Z4596,Z1119,Z1119⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5504,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7476,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3594,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u57 Z1244 57),(R (R Z4958 u15 15) u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u103 Z2057 103),Z6493,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u53 Z2755 53),Z7694,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 (R u74 Z685 74) 78),Z3827,(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨Z1461,(R Z5080 u90 90),Z1461,Z1461⟩,⟨Z2236,Z6915,Z2236,Z2236⟩,⟨(R u57 Z2920 57),Z7849,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z967,(R (R Z4112 u15 15) u79 79),Z967,Z967⟩,⟨(R u96 Z1649 96),Z5287,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z7254,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3424,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1146,Z4668,Z1146,Z1146⟩,⟨Z1945,Z5584,Z1945,Z1945⟩,⟨Z2666,(R Z7545 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z361 68),Z3642,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1344,(R (R Z4993 u15 15) u79 79),Z1344,Z1344⟩,⟨(R u57 Z2095 57),(R Z6688 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2806,Z7739,Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z3866,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1500,Z5134,Z1500,Z1500⟩,⟨(R u106 Z2269 106),(R Z6991 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z2999⟩,⟨⟨(R u68 Z1004 68),Z4171,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1734 u42 42),(R Z5320 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u103 Z2444 103),Z7287,(R u103 Z2444 103),(R u103 Z2444 103)⟩,(R Z3209 u122 122)⟩⟩,⟨⟨⟨Z175,Z3491,Z175,Z175⟩,⟨Z1172,(R (R Z4914 u15 15) u79 79),Z1172,Z1172⟩,⟨Z1975,Z5914,Z1975,Z1975⟩,⟨(R u114 Z2704 114),(R Z7596 u64 64),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z503,Z3726,Z503,Z503⟩,⟨Z1378,(R (R Z5031 u15 15) u79 79),Z1378,Z1378⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6789,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7782,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u65 Z854 65),(R Z3910 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1553,Z5190,Z1553,Z1553⟩,⟨Z2306,(R Z7036 u64 64),Z2306,Z2306⟩,(R u121 Z3037 121)⟩,⟨⟨(R u53 Z1043 53),(R Z4265 u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1799,(R Z5383 u90 90),Z1799,Z1799⟩,⟨(R Z2479 u64 64),(R Z7391 u64 64),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3317,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1099,Z4484,Z1099,Z1099⟩,⟨(R u68 Z1854 68),Z5429,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2504,Z7449,Z2504,Z2504⟩⟩,⟨⟨(R Z250 u14 14),Z3574,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1217 96),(R (R (R Z4940 u15 15) u79 79) u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2027 103),Z6333,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2737 117),(R Z7651 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3763,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1418,(R Z5057 u90 90),Z1418,Z1418⟩,⟨Z2216,(R Z6873 u64 64),Z2216,Z2216⟩,⟨Z2904,(R Z7829 u64 64),Z2904,Z2904⟩⟩,⟨⟨Z941,(R (R Z4089 u15 15) u79 79),Z941,Z941⟩,⟨(R u96 Z1637 96),Z5232,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2356,Z7228,Z2356,Z2356⟩,Z3098⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3373,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1123,Z4612,Z1123,Z1123⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5551,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2634,(R Z7482 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R Z328 u79 79),Z3601,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1279 121),(R (R Z4963 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u103 Z2061 103),Z6537,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u53 Z2762 53),Z7702,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),Z3832,(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1471,(R Z5085 u90 90),Z1471,Z1471⟩,⟨Z2240,Z6935,Z2240,Z2240⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z973 4),(R (R Z4117 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u96 Z1653 96),Z5296,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2402,Z7262,Z2402,Z2402⟩,Z3176⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3430,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1155,Z4719,Z1155,Z1155⟩,⟨Z1949,Z5807,Z1949,Z1949⟩,⟨Z2683,Z7561,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z371 68),Z3651,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1358,(R (R Z4998 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6712 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2817 53),Z7754,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z3875,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1518,Z5160,Z1518,Z1518⟩,⟨Z2276,(R Z7000 u64 64),Z2276,Z2276⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z1012 68),Z4181,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u114 Z1744 114),(R Z5333 u90 90),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2456,(R Z7292 u64 64),Z2456,Z2456⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3501,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1179,(R (R Z4919 u15 15) u79 79),Z1179,Z1179⟩,⟨(R u103 Z2007 103),(R Z6028 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2709,(R Z7604 u64 64),Z2709,Z2709⟩⟩,⟨⟨(R Z518 u15 15),Z3733,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1386,(R (R Z5035 u15 15) u79 79),Z1386,Z1386⟩,⟨Z2191,Z6799,Z2191,Z2191⟩,⟨(R Z2880 u64 64),Z7788,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z885,(R (R Z4056 u15 15) u79 79),Z885,Z885⟩,⟨Z1571,(R Z5196 u90 90),Z1571,Z1571⟩,⟨Z2318,Z7191,Z2318,Z2318⟩,(R u121 Z3041 121)⟩,⟨⟨(R u117 Z1059 117),(R Z4285 u90 90),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z1808 103),(R Z5390 u90 90),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2483,(R Z7397 u64 64),Z2483,Z2483⟩,(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,Z4499,Z1105,Z1105⟩,⟨(R u68 Z1862 68),Z5474,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7456,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z263 78),Z3582,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1222 96),(R (R (R Z4947 u15 15) u79 79) u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2042,(R Z6348 u64 64),Z2042,Z2042⟩,⟨(R u117 Z2743 117),(R Z7672 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z645,Z3789,Z645,Z645⟩,⟨(R u96 Z1427 96),Z5065,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2222,Z6878,Z2222,Z2222⟩,⟨Z2908,(R Z7836 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z948,(R (R Z4095 u15 15) u79 79),Z948,Z948⟩,⟨(R u96 Z1641 96),Z5255,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u106 Z2375 106),(R Z7237 u64 64),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3380,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1127,Z4624,Z1127,Z1127⟩,⟨(R u117 Z1917 117),Z5557,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2649,(R Z7488 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z340 4),Z3613,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1299,(R (R Z4970 u15 15) u79 79),Z1299,Z1299⟩,⟨(R u103 Z2066 103),Z6553,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u117 Z2782 117),Z7723,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z3839,(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1484,Z5101,Z1484,Z1484⟩,⟨Z2250,Z6944,Z2250,Z2250⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z982 4),(R Z4128 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u96 Z1657 96),Z5305,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2428,(R Z7271 u64 64),Z2428,Z2428⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3446,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1160,Z4732,Z1160,Z1160⟩,⟨Z1961,Z5814,Z1961,Z1961⟩,⟨(R u114 Z2694 114),Z7567,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u68 Z378 68),Z3690,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1368,(R (R Z5021 u15 15) u79 79),Z1368,Z1368⟩,⟨(R u121 Z2123 121),Z6750,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2834 117),Z7760,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z811,Z3879,Z811,Z811⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5165,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2285,(R Z7021 u64 64),Z2285,Z2285⟩,(R u57 Z3013 57)⟩,⟨⟨Z1018,Z4220,Z1018,Z1018⟩,⟨(R u114 (R u106 Z1752 106) 114),(R Z5354 u90 90),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨Z2463,Z7339,Z2463,Z2463⟩,Z3243⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3531,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1186,(R (R Z4923 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u103 Z2011 103),(R Z6100 u64 64),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2722 53),(R Z7626 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3739,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1390,(R (R Z5040 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2198,Z6823,Z2198,Z2198⟩,⟨(R Z2885 u64 64),(R Z7795 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z890 u50 50),(R (R Z4061 u15 15) u79 79),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u96 Z1583 96),(R Z5206 u90 90),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2322,Z7199,Z2322,Z2322⟩,(R Z3073 u64 64)⟩,⟨⟨(R u117 Z1067 117),(R Z4308 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1825 4),(R Z5399 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2487,Z7419,Z2487,Z2487⟩,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u96 Z3305 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1084,Z4376,Z1084,Z1084⟩,⟨(R u4 Z1834 4),(R Z5415 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2497,(R Z7433 u64 64),Z2497,Z2497⟩⟩,⟨⟨(R u65 Z213 65),Z3546,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1205,(R (R Z4932 u15 15) u79 79),Z1205,Z1205⟩,⟨(R u103 Z2018 103),(R Z6292 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2728 53),Z7633,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3749,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1396,(R (R Z5050 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2208,Z6845,Z2208,Z2208⟩,⟨Z2896,Z7812,Z2896,Z2896⟩⟩,⟨⟨Z917,(R (R Z4068 u15 15) u79 79),Z917,Z917⟩,⟨Z1592,Z5215,Z1592,Z1592⟩,⟨Z2344,Z7216,Z2344,Z2344⟩,Z3083⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3351,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1115,Z4508,Z1115,Z1115⟩,⟨(R u53 Z1879 53),Z5493,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u114 Z2605 114),(R Z7473 u64 64),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z281,Z3589,Z281,Z281⟩,⟨Z1235,(R (R Z4952 u15 15) u79 79),Z1235,Z1235⟩,⟨(R Z2053 u39 39),(R Z6448 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2751 117),(R Z7684 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z682 78),Z3806,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1450,(R Z5074 u90 90),Z1450,Z1450⟩,⟨Z2233,Z6910,Z2233,Z2233⟩,⟨(R u57 Z2916 57),(R Z7845 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z961,(R (R Z4105 u15 15) u79 79),Z961,Z961⟩,⟨(R u96 Z1646 96),Z5283,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u78 Z2384 78),Z7246,(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3388,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1134,Z4648,Z1134,Z1134⟩,⟨Z1939,Z5570,Z1939,Z1939⟩,⟨(R Z2662 u113 113),(R Z7521 u64 64),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u4 Z351 4),Z3637,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1313 u10 10),(R (R Z4976 u15 15) u79 79),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2076,(R Z6568 u64 64),Z2076,Z2076⟩,⟨(R u117 Z2787 117),(R Z7731 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z758,Z3860,Z758,Z758⟩,⟨Z1497,Z5112,Z1497,Z1497⟩,⟨(R Z2265 u42 42),Z6978,(R Z2265 u42 42),(R Z2265 u42 42)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z990 4),Z4160,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1700 65),Z5312,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u103 Z2438 103),(R Z7282 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3475,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1166,(R (R Z4909 u15 15) u79 79),Z1166,Z1166⟩,⟨Z1972,Z5852,Z1972,Z1972⟩,⟨Z2700,Z7584,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z404 1),Z3721,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1375,(R (R Z5027 u15 15) u79 79),Z1375,Z1375⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6778 u64 64),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u117 Z2845 117),(R Z7768 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z845 65),Z3884,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1541 96),Z5176,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2300,Z7031,Z2300,Z2300⟩,(R u121 Z3028 121)⟩,⟨⟨(R u53 Z1038 53),Z4244,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1789,(R Z5361 u90 90),Z1789,Z1789⟩,⟨(R Z2475 u64 64),(R Z7369 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u96 Z3309 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1093,Z4407,Z1093,Z1093⟩,⟨(R u68 Z1848 68),Z5424,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2501,Z7444,Z2501,Z2501⟩⟩,⟨⟨Z225,Z3564,Z225,Z225⟩,⟨Z1212,(R (R Z4936 u15 15) u79 79),Z1212,Z1212⟩,⟨(R u103 Z2024 103),Z6309,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2734 53),(R Z7642 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3760,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1409,(R (R Z5054 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2213,(R Z6862 u64 64),Z2213,Z2213⟩,⟨Z2900,(R Z7822 u64 64),Z2900,Z2900⟩⟩,⟨⟨Z935,(R (R Z4085 u15 15) u79 79),Z935,Z935⟩,⟨(R u96 Z1633 96),Z5226,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2348,Z7224,Z2348,Z2348⟩,Z3095⟩⟩,⟨⟨⟨Z88,Z3357,Z88,Z88⟩,⟨Z1120,Z4604,Z1120,Z1120⟩,⟨(R u117 Z1903 117),Z5506,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),(R Z7478 u64 64),(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u103 Z311 103),Z3595,(R u103 Z311 103),(R u103 Z311 103)⟩,⟨(R u57 Z1248 57),(R (R Z4959 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u103 Z2058 103),Z6521,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u53 Z2756 53),(R Z7696 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z687 78),Z3828,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1464,(R Z5081 u90 90),Z1464,Z1464⟩,⟨Z2237,(R Z6916 u64 64),Z2237,Z2237⟩,⟨(R u57 Z2921 57),(R Z7850 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z968,(R (R Z4113 u15 15) u79 79),Z968,Z968⟩,⟨(R u96 Z1650 96),Z5289,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7256 u64 64),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3425,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1151,Z4700,Z1151,Z1151⟩,⟨Z1946,Z5586,Z1946,Z1946⟩,⟨Z2671,(R Z7551 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z365 68),Z3644,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1346,(R (R Z4994 u15 15) u79 79),Z1346,Z1346⟩,⟨(R u57 Z2097 57),(R Z6700 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2807 53),Z7745,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z3868,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1505,Z5136,Z1505,Z1505⟩,⟨(R u106 Z2270 106),Z6992,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z1006 68),Z4175,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z5326 u90 90),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R Z2450 u79 79),(R Z7289 u64 64),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3495,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1176,(R (R Z4916 u15 15) u79 79),Z1176,Z1176⟩,⟨Z1976,Z5946,Z1976,Z1976⟩,⟨(R u114 Z2705 114),Z7599,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R Z514 u15 15),Z3727,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1379,(R (R Z5032 u15 15) u79 79),Z1379,Z1379⟩,⟨(R u106 (R u74 Z2180 74) 106),Z6790,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨Z2859,Z7783,Z2859,Z2859⟩⟩,⟨⟨(R Z859 u113 113),Z3938,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1564,Z5192,Z1564,Z1564⟩,⟨Z2308,Z7185,Z2308,Z2308⟩,(R u121 Z3038 121)⟩,⟨⟨(R u117 Z1053 117),(R Z4268 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z1802 103),(R Z5386 u90 90),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R Z2480 u64 64),Z7392,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3319,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1100,Z4485,Z1100,Z1100⟩,⟨(R u68 Z1857 68),Z5451,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2505,Z7450,Z2505,Z2505⟩⟩,⟨⟨(R Z253 u14 14),Z3575,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1218,(R (R (R Z4943 u15 15) u79 79) u90 90),Z1218,Z1218⟩,⟨(R u103 Z2028 103),Z6340,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2739 117),Z7656,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z633 78),Z3784,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1419 u32 32),Z5058,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2219,Z6874,Z2219,Z2219⟩,⟨Z2905,(R Z7831 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z943,(R (R Z4091 u15 15) u79 79),Z943,Z943⟩,⟨(R u96 Z1638 96),Z5233,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2362,Z7230,Z2362,Z2362⟩,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3375,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1124,Z4616,Z1124,Z1124⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5552,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2635,Z7483,Z2635,Z2635⟩⟩,⟨⟨Z334,Z3602,Z334,Z334⟩,⟨(R (R Z1282 u73 73) u90 90),(R (R Z4964 u15 15) u79 79),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R u103 Z2062 103),Z6541,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u53 Z2763 53),(R Z7704 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 (R u74 Z691 74) 78),Z3833,(R u78 (R u74 Z691 74) 78),(R u78 (R u74 Z691 74) 78)⟩,⟨Z1472,(R Z5086 u90 90),Z1472,Z1472⟩,⟨Z2241,Z6940,Z2241,Z2241⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z976 4),(R (R Z4119 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u96 Z1654 96),Z5297,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2404,(R Z7264 u64 64),Z2404,Z2404⟩,Z3177⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3441,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1156,Z4720,Z1156,Z1156⟩,⟨Z1950,Z5809,Z1950,Z1950⟩,⟨Z2684,Z7562,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z372 68),Z3671,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1363,(R (R Z4999 u15 15) u79 79),Z1363,Z1363⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6716,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2819 53),Z7755,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z799 78),Z3876,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5161,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u106 Z2279 106),Z7005,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z1013 68),Z4183,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u114 (R u106 Z1746 106) 114),(R Z5336 u90 90),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨Z2458,(R Z7306 u64 64),Z2458,Z2458⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3503,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1180,(R (R Z4920 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u103 Z2008 103),Z6061,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2710,(R Z7611 u64 64),Z2710,Z2710⟩⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u79 79),Z3735,(R (R (R Z540 u73 73) u76 76) u79 79),(R (R (R Z540 u73 73) u76 76) u79 79)⟩,⟨Z1387,(R (R Z5037 u15 15) u79 79),Z1387,Z1387⟩,⟨Z2193,Z6801,Z2193,Z2193⟩,⟨(R Z2881 u64 64),(R Z7790 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z887 u50 50),(R (R (R Z4057 u15 15) u79 79) u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5200 u90 90),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2319,Z7193,Z2319,Z2319⟩,Z3050⟩,⟨⟨(R u117 Z1062 117),(R Z4288 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1815,(R Z5393 u90 90),Z1815,Z1815⟩,⟨Z2484,(R Z7410 u64 64),Z2484,Z2484⟩,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3331,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,Z4500,Z1107,Z1107⟩,⟨(R u68 Z1863 68),Z5476,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7457,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z268 78),Z3583,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1223 96),(R (R (R Z4948 u15 15) u79 79) u90 90),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2044,Z6361,Z2044,Z2044⟩,⟨(R u117 Z2744 117),(R Z7677 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),Z3797,(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨Z1429,Z5070,Z1429,Z1429⟩,⟨Z2224,(R Z6880 u64 64),Z2224,Z2224⟩,⟨Z2909,Z7837,Z2909,Z2909⟩⟩,⟨⟨Z952,(R (R Z4096 u15 15) u79 79),Z952,Z952⟩,⟨(R u96 Z1642 96),Z5256,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u78 Z2378 78),Z7242,(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3382,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1128,Z4632,Z1128,Z1128⟩,⟨Z1924,Z5559,Z1924,Z1924⟩,⟨Z2658,Z7499,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z341 4),Z3620,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1303,(R (R Z4971 u15 15) u79 79),Z1303,Z1303⟩,⟨Z2067,Z6557,Z2067,Z2067⟩,⟨(R u117 Z2783 117),(R Z7726 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 (R u74 Z696 74) 78),Z3841,(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨Z1485,Z5103,Z1485,Z1485⟩,⟨Z2259,(R Z6945 u64 64),Z2259,Z2259⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z984 4),Z4143,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u96 Z1658 96),Z5306,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u103 Z2429 103),Z7274,(R u103 Z2429 103),(R u103 Z2429 103)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3469,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1161,(R (R Z4904 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1963,Z5819,Z1963,Z1963⟩,⟨(R u114 Z2695 114),Z7574,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u68 Z379 68),Z3691,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1369,(R (R Z5022 u15 15) u79 79),Z1369,Z1369⟩,⟨(R u121 Z2126 121),Z6752,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7762 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u1 Z814 1),Z3880,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1530 96),Z5168,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2293 u76 76),(R Z7026 u64 64),(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u57 Z3014 57)⟩,⟨⟨Z1023,Z4221,Z1023,Z1023⟩,⟨(R u114 (R u106 Z1755 106) 114),(R Z5355 u90 90),(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨Z2465,(R Z7342 u64 64),Z2465,Z2465⟩,Z3244⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3534,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1189,(R (R Z4925 u15 15) u79 79),Z1189,Z1189⟩,⟨(R u103 Z2012 103),Z6193,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2723 53),Z7627,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3741,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1391,(R (R Z5041 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2200,Z6825,Z2200,Z2200⟩,⟨Z2891,(R Z7796 u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u114 Z894 114),(R (R Z4063 u15 15) u79 79),(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u96 Z1584 96),(R Z5207 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2325,Z7200,Z2325,Z2325⟩,(R Z3074 u64 64)⟩,⟨⟨(R u117 Z1069 117),Z4324,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1827 4),(R Z5401 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2489,Z7421,Z2489,Z2489⟩,(R u96 Z3299 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u96 Z3306 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1087,Z4385,Z1087,Z1087⟩,⟨(R u4 Z1836 4),(R Z5416 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2498,Z7435,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z214 65),Z3547,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1208 u32 32),(R (R Z4933 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u103 Z2021 103),Z6293,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2729 53),Z7638,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z599,Z3756,Z599,Z599⟩,⟨Z1398,(R (R Z5051 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2209,(R Z6847 u64 64),Z2209,Z2209⟩,⟨Z2897,(R Z7814 u64 64),Z2897,Z2897⟩⟩,⟨⟨Z922,(R (R Z4073 u15 15) u79 79),Z922,Z922⟩,⟨Z1594,Z5219,Z1594,Z1594⟩,⟨Z2345,Z7220,Z2345,Z2345⟩,Z3084⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3352,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1117,Z4512,Z1117,Z1117⟩,⟨(R u53 Z1888 53),Z5500,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z7474,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3591,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 Z1239 57),(R (R Z4954 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2055 u39 39),Z6453,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7686 u64 64),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z3823,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1455,(R Z5076 u90 90),Z1455,Z1455⟩,⟨Z2234,Z6913,Z2234,Z2234⟩,⟨(R u57 Z2917 57),(R Z7847 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z964,(R (R Z4107 u15 15) u79 79),Z964,Z964⟩,⟨(R u96 Z1647 96),Z5284,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u106 Z2385 106),(R Z7247 u64 64),(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3390,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1135,Z4659,Z1135,Z1135⟩,⟨Z1941,Z5571,Z1941,Z1941⟩,⟨(R Z2663 u113 113),(R Z7530 u64 64),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u4 Z352 4),Z3639,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1341,(R (R Z4977 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2082,Z6677,Z2082,Z2082⟩,⟨(R u117 Z2788 117),Z7734,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z3861,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1498,Z5114,Z1498,Z1498⟩,⟨(R Z2266 u42 42),Z6979,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z999 68),Z4161,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1706 u113 113),(R Z5318 u90 90),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2439,Z7284,Z2439,Z2439⟩,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3488,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1167,(R (R Z4912 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1973,Z5866,Z1973,Z1973⟩,⟨Z2701,Z7586,Z2701,Z2701⟩⟩,⟨⟨(R u1 Z405 1),Z3722,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1376,(R (R Z5028 u15 15) u79 79),Z1376,Z1376⟩,⟨(R u106 Z2173 106),Z6781,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7775 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u65 Z849 65),Z3885,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5177,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2302,(R Z7033 u64 64),Z2302,Z2302⟩,(R u121 Z3029 121)⟩,⟨⟨(R u53 Z1039 53),Z4248,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z1796 103),(R Z5362 u90 90),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2477 u64 64),(R Z7376 u64 64),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u96 Z3310 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1094,Z4416,Z1094,Z1094⟩,⟨(R u68 Z1851 68),Z5427,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2502,Z7447,Z2502,Z2502⟩⟩,⟨⟨Z228,Z3566,Z228,Z228⟩,⟨(R u96 Z1213 96),(R (R (R Z4937 u15 15) u79 79) u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2025 103),Z6313,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2735 53),Z7643,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3761,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1410,(R (R Z5055 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2214,(R Z6868 u64 64),Z2214,Z2214⟩,⟨Z2901,(R Z7826 u64 64),Z2901,Z2901⟩⟩,⟨⟨Z938,(R (R Z4087 u15 15) u79 79),Z938,Z938⟩,⟨(R u96 Z1634 96),Z5228,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2350,(R Z7226 u64 64),Z2350,Z2350⟩,Z3096⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3359,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1121,Z4607,Z1121,Z1121⟩,⟨(R u117 Z1905 117),Z5508,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2613,Z7479,Z2613,Z2613⟩⟩,⟨⟨(R u103 Z317 103),Z3596,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u121 Z1274 121),(R (R Z4961 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u103 Z2059 103),(R Z6532 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u53 Z2757 53),Z7699,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z688 78),Z3829,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1469,(R Z5083 u90 90),Z1469,Z1469⟩,⟨Z2238,(R Z6931 u64 64),Z2238,Z2238⟩,⟨(R u57 Z2922 57),(R Z7851 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z969,(R (R Z4115 u15 15) u79 79),Z969,Z969⟩,⟨(R u96 Z1651 96),Z5290,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u78 Z2394 78),Z7259,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3158⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3427,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1152,Z4704,Z1152,Z1152⟩,⟨Z1947,Z5791,Z1947,Z1947⟩,⟨Z2674,(R Z7556 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z366 68),Z3647,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1347,(R (R Z4995 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u57 Z2100 57),(R Z6705 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2808 53),(R Z7747 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z3873,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1507,Z5157,Z1507,Z1507⟩,⟨(R u106 Z2271 106),Z6996,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z1008 68),Z4179,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z1737 u42 42) u50 50),(R Z5328 u90 90),(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,⟨Z2454,Z7290,Z2454,Z2454⟩,Z3229⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3498,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1177,(R (R Z4917 u15 15) u79 79),Z1177,Z1177⟩,⟨(R u103 Z2004 103),(R Z5950 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u114 Z2706 114),Z7601,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R Z515 u15 15),Z3729,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1381,(R (R Z5033 u15 15) u79 79),Z1381,Z1381⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6792 u64 64),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z2875,(R Z7786 u64 64),Z2875,Z2875⟩⟩,⟨⟨Z864,(R (R Z4052 u15 15) u79 79),Z864,Z864⟩,⟨Z1566,(R Z5193 u90 90),Z1566,Z1566⟩,⟨Z2313,(R Z7187 u64 64),Z2313,Z2313⟩,(R u121 Z3039 121)⟩,⟨⟨(R u117 Z1056 117),(R Z4277 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z1803 103),(R Z5388 u90 90),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2481,(R Z7394 u64 64),Z2481,Z2481⟩,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,Z4488,Z1103,Z1103⟩,⟨(R u68 Z1859 68),Z5453,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2506,(R Z7452 u64 64),Z2506,Z2506⟩⟩,⟨⟨(R Z254 u14 14),Z3577,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1219 96),(R (R (R Z4944 u15 15) u79 79) u90 90),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2029 103),(R Z6345 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2740 117),(R Z7659 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z634 78),Z3786,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1420 u32 32),Z5059,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2220,Z6875,Z2220,Z2220⟩,⟨Z2906,Z7833,Z2906,Z2906⟩⟩,⟨⟨Z944,(R (R Z4092 u15 15) u79 79),Z944,Z944⟩,⟨(R u96 Z1639 96),Z5250,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R (R Z2370 u14 14) u42 42),Z7234,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3376,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1125,Z4620,Z1125,Z1125⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5555,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2639,(R Z7485 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z335 4),Z3603,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1289,(R (R Z4965 u15 15) u79 79),Z1289,Z1289⟩,⟨(R u103 Z2064 103),Z6545,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7717 u64 64),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u78 Z692 78),Z3835,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1473,(R Z5087 u90 90),Z1473,Z1473⟩,⟨Z2242,Z6942,Z2242,Z2242⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z978 4),(R (R Z4120 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u96 Z1655 96),Z5303,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2407,Z7268,Z2407,Z2407⟩,Z3178⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3443,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1157,Z4724,Z1157,Z1157⟩,⟨Z1954,Z5810,Z1954,Z1954⟩,⟨(R Z2690 u50 50),(R Z7563 u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u68 Z373 68),Z3675,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1364,(R (R Z5000 u15 15) u79 79),Z1364,Z1364⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6719,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2821 53),(R Z7758 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z3877,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R (R Z1526 u14 14) u32 32),Z5162,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u106 Z2280 106),(R Z7008 u64 64),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z1015 68),Z4187,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z1749 106),(R Z5338 u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2459,(R Z7319 u64 64),Z2459,Z2459⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z188 1),Z3505,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1181,(R (R (R Z4921 u15 15) u79 79) u90 90),Z1181,Z1181⟩,⟨(R u103 Z2009 103),(R Z6097 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2717,(R Z7617 u64 64),Z2717,Z2717⟩⟩,⟨⟨(R (R (R Z541 u73 73) u76 76) u79 79),Z3737,(R (R (R Z541 u73 73) u76 76) u79 79),(R (R (R Z541 u73 73) u76 76) u79 79)⟩,⟨Z1388,(R (R Z5038 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2194,(R Z6805 u64 64),Z2194,Z2194⟩,⟨(R Z2883 u64 64),Z7791,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z888 u50 50),(R (R (R Z4059 u15 15) u79 79) u90 90),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u96 Z1580 96),(R Z5201 u90 90),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2320,Z7197,Z2320,Z2320⟩,Z3052⟩,⟨⟨(R u117 Z1064 117),(R Z4303 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1818,(R Z5395 u90 90),Z1818,Z1818⟩,⟨Z2485,Z7412,Z2485,Z2485⟩,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3337,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z4504,Z1108,Z1108⟩,⟨(R u68 Z1864 68),Z5477,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u114 Z2598 114),Z7458,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u78 Z269 78),Z3585,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u96 Z1226 96),(R (R (R Z4949 u15 15) u79 79) u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2046,(R Z6400 u64 64),Z2046,Z2046⟩,⟨(R u117 Z2745 117),Z7678,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z3800,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u96 Z1438 96),Z5071,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2225,(R Z6882 u64 64),Z2225,Z2225⟩,⟨Z2910,(R Z7839 u64 64),Z2910,Z2910⟩⟩,⟨⟨Z954,(R (R Z4101 u15 15) u79 79),Z954,Z954⟩,⟨(R u96 Z1643 96),Z5257,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u106 Z2379 106),Z7243,(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3384,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1129,Z4636,Z1129,Z1129⟩,⟨Z1928,Z5562,Z1928,Z1928⟩,⟨Z2659,(R Z7500 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R u4 Z345 4),Z3632,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1310,(R (R Z4972 u15 15) u79 79),Z1310,Z1310⟩,⟨Z2070,Z6560,Z2070,Z2070⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7727,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u78 (R u74 Z697 74) 78),Z3854,(R u78 (R u74 Z697 74) 78),(R u78 (R u74 Z697 74) 78)⟩,⟨Z1487,Z5107,Z1487,Z1487⟩,⟨Z2261,(R Z6958 u64 64),Z2261,Z2261⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z986 4),Z4144,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u1 Z1663 1),Z5308,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u103 Z2432 103),Z7275,(R u103 Z2432 103),(R u103 Z2432 103)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3470,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1163,(R (R (R Z4905 u15 15) u79 79) u90 90),Z1163,Z1163⟩,⟨Z1966,Z5821,Z1966,Z1966⟩,⟨(R u114 Z2696 114),Z7576,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨Z384,Z3692,Z384,Z384⟩,⟨Z1370,(R (R Z5024 u15 15) u79 79),Z1370,Z1370⟩,⟨(R u106 Z2164 106),Z6760,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u117 Z2836 117),Z7763,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u1 Z823 1),Z3881,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u78 Z1534 78),Z5170,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2295,Z7028,Z2295,Z2295⟩,(R u57 Z3015 57)⟩,⟨⟨(R u53 Z1027 53),Z4223,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1765,(R Z5356 u90 90),Z1765,Z1765⟩,⟨Z2467,(R Z7352 u64 64),Z2467,Z2467⟩,Z3245⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3540,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1192,(R (R Z4928 u15 15) u79 79),Z1192,Z1192⟩,⟨(R u103 Z2013 103),Z6224,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2724 53),(R Z7629 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3743,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1392,(R (R Z5047 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2202,(R Z6828 u64 64),Z2202,Z2202⟩,⟨Z2893,(R Z7802 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u114 Z897 114),(R (R Z4064 u15 15) u79 79),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u96 Z1586 96),Z5208,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2334,(R Z7201 u64 64),Z2334,Z2334⟩,(R Z3075 u64 64)⟩,⟨⟨Z1070,Z4340,Z1070,Z1070⟩,⟨(R u4 Z1828 4),(R Z5402 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2490,(R Z7422 u64 64),Z2490,Z2490⟩,(R u96 Z3300 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3307,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1088,Z4393,Z1088,Z1088⟩,⟨(R u4 Z1837 4),(R Z5417 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2499,Z7440,Z2499,Z2499⟩⟩,⟨⟨(R u65 Z218 65),Z3548,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1210 96),(R (R Z4934 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2022 103),Z6301,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2731 53),Z7639,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z618,Z3758,Z618,Z618⟩,⟨Z1403,(R (R Z5052 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2210,(R Z6855 u64 64),Z2210,Z2210⟩,⟨Z2898,(R Z7816 u64 64),Z2898,Z2898⟩⟩,⟨⟨Z924,(R (R Z4075 u15 15) u79 79),Z924,Z924⟩,⟨Z1597,Z5220,Z1597,Z1597⟩,⟨Z2346,Z7221,Z2346,Z2346⟩,Z3085⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3353,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1118,Z4592,Z1118,Z1118⟩,⟨(R u53 Z1891 53),Z5502,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z7475,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩⟩,⟨⟨(R Z304 u39 39),Z3593,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u57 Z1242 57),(R (R Z4957 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2056,(R Z6492 u64 64),Z2056,Z2056⟩,⟨Z2753,(R Z7687 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z3826,(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1459,(R Z5079 u90 90),Z1459,Z1459⟩,⟨Z2235,Z6914,Z2235,Z2235⟩,⟨(R u57 Z2918 57),(R Z7848 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z966,(R (R Z4108 u15 15) u79 79),Z966,Z966⟩,⟨(R u96 Z1648 96),Z5285,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u106 (R u78 Z2387 78) 106),Z7248,(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3422,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1137,Z4665,Z1137,Z1137⟩,⟨Z1942,Z5582,Z1942,Z1942⟩,⟨(R Z2665 u113 113),(R Z7538 u64 64),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u4 Z353 4),Z3641,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1343,(R (R Z4978 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2083,Z6680,Z2083,Z2083⟩,⟨(R u117 Z2789 117),Z7736,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z3862,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1499,Z5130,Z1499,Z1499⟩,⟨(R Z2268 u42 42),(R Z6981 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z1002 68),Z4164,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1712,(R Z5319 u90 90),Z1712,Z1712⟩,⟨(R u103 Z2441 103),(R Z7286 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3208⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),Z3489,(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1169,(R (R Z4913 u15 15) u79 79),Z1169,Z1169⟩,⟨Z1974,Z5872,Z1974,Z1974⟩,⟨(R u114 Z2703 114),(R Z7587 u64 64),(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z493,Z3725,Z493,Z493⟩,⟨Z1377,(R (R Z5029 u15 15) u79 79),Z1377,Z1377⟩,⟨(R u106 (R u74 Z2175 74) 106),Z6787,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u117 Z2847 117),(R Z7781 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z851 65),Z3886,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u78 Z1546 78),Z5188,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2304,(R Z7035 u64 64),Z2304,Z2304⟩,(R u121 Z3036 121)⟩,⟨⟨(R u53 Z1041 53),(R Z4256 u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z1797 103),(R Z5382 u90 90),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2478 u64 64),(R Z7387 u64 64),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3311,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1098,Z4480,Z1098,Z1098⟩,⟨(R u68 Z1853 68),Z5428,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2503,Z7448,Z2503,Z2503⟩⟩,⟨⟨(R Z249 u14 14),Z3570,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1216 96),(R (R (R Z4938 u15 15) u79 79) u90 90),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u103 Z2026 103),Z6317,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2736 53),Z7649,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3762,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1415 u32 32),(R (R Z5056 u15 15) u79 79),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2215,Z6871,Z2215,Z2215⟩,⟨Z2902,Z7827,Z2902,Z2902⟩⟩,⟨⟨Z940,(R (R Z4088 u15 15) u79 79),Z940,Z940⟩,⟨(R u96 Z1636 96),Z5231,(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨Z2351,Z7227,Z2351,Z2351⟩,Z3097⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3372,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1122,Z4608,Z1122,Z1122⟩,⟨(R u117 Z1907 117),Z5531,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2623,Z7480,Z2623,Z2623⟩⟩,⟨⟨(R u103 Z323 103),Z3599,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u121 Z1276 121),(R (R Z4962 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u103 Z2060 103),Z6533,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2761 53),Z7701,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z3830,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1470,(R Z5084 u90 90),Z1470,Z1470⟩,⟨Z2239,Z6934,Z2239,Z2239⟩,⟨(R u57 Z2926 57),(R Z7852 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z970,(R (R Z4116 u15 15) u79 79),Z970,Z970⟩,⟨(R u96 Z1652 96),Z5291,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2401,Z7261,Z2401,Z2401⟩,Z3175⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3428,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1153,Z4716,Z1153,Z1153⟩,⟨Z1948,Z5800,Z1948,Z1948⟩,⟨Z2675,(R Z7560 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z367 68),Z3649,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1349,(R (R Z4997 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u57 Z2102 57),(R Z6708 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2810 53),(R Z7753 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z3874,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1509,Z5158,Z1509,Z1509⟩,⟨Z2274,Z6998,Z2274,Z2274⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z1010 68),Z4180,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z1743 106),(R Z5332 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2455,(R Z7291 u64 64),Z2455,Z2455⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3500,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1178,(R (R Z4918 u15 15) u79 79),Z1178,Z1178⟩,⟨(R u103 Z2005 103),Z5989,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u114 Z2707 114),Z7602,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨Z517,Z3732,Z517,Z517⟩,⟨Z1384,(R (R Z5034 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2189,Z6796,Z2189,Z2189⟩,⟨Z2878,Z7787,Z2878,Z2878⟩⟩,⟨⟨Z869,(R (R Z4053 u15 15) u79 79),Z869,Z869⟩,⟨Z1568,(R Z5194 u90 90),Z1568,Z1568⟩,⟨Z2316,Z7189,Z2316,Z2316⟩,(R u121 Z3040 121)⟩,⟨⟨(R u117 Z1058 117),(R Z4284 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1805,(R Z5389 u90 90),Z1805,Z1805⟩,⟨Z2482,(R Z7396 u64 64),Z2482,Z2482⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3323,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1104,Z4496,Z1104,Z1104⟩,⟨(R u68 Z1860 68),Z5473,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7455,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z262 78),Z3581,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1221,(R (R (R Z4945 u15 15) u79 79) u90 90),Z1221,Z1221⟩,⟨Z2030,(R Z6347 u64 64),Z2030,Z2030⟩,⟨(R u117 Z2741 117),(R Z7666 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z635 78),Z3787,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1425 96),Z5064,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2221,(R Z6877 u64 64),Z2221,Z2221⟩,⟨Z2907,Z7834,Z2907,Z2907⟩⟩,⟨⟨Z945,(R (R Z4093 u15 15) u79 79),Z945,Z945⟩,⟨(R u96 Z1640 96),Z5251,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2374 u14 14) u42 42),Z7235,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3378,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1126,Z4621,Z1126,Z1126⟩,⟨(R u117 Z1914 117),Z5556,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2648,(R Z7487 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u4 Z339 4),Z3609,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1290,(R (R Z4967 u15 15) u79 79),Z1290,Z1290⟩,⟨(R u103 Z2065 103),Z6549,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u117 Z2781 117),(R Z7722 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z694 78),Z3837,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1474,Z5088,Z1474,Z1474⟩,⟨Z2248,Z6943,Z2248,Z2248⟩,(R u121 Z2935 121)⟩,⟨⟨(R u4 Z980 4),(R Z4125 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u96 Z1656 96),Z5304,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2413,Z7269,Z2413,Z2413⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3445,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1158,Z4728,Z1158,Z1158⟩,⟨Z1957,Z5812,Z1957,Z1957⟩,⟨(R u114 Z2693 114),(R Z7566 u64 64),(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u68 Z377 68),Z3689,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1367,(R (R Z5001 u15 15) u79 79),Z1367,Z1367⟩,⟨(R u121 Z2121 121),(R Z6730 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2833 117),Z7759,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u96 Z804 96),Z3878,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1528 96),Z5164,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u106 Z2282 106),(R Z7015 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z1016 68),(R Z4189 u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u114 Z1750 114),(R Z5339 u90 90),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2461,(R Z7331 u64 64),Z2461,Z2461⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3506,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1182,(R (R Z4922 u15 15) u79 79),Z1182,Z1182⟩,⟨(R u103 Z2010 103),(R Z6099 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2721 53),(R Z7622 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z3738,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1389,(R (R Z5039 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2196,(R Z6817 u64 64),Z2196,Z2196⟩,⟨(R Z2884 u64 64),(R Z7793 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z889 u50 50),(R (R (R Z4060 u15 15) u79 79) u90 90),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R u96 Z1581 96),(R Z5204 u90 90),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2321,Z7198,Z2321,Z2321⟩,Z3072⟩,⟨⟨(R u117 Z1065 117),(R Z4305 u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1822 4),(R Z5396 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2486,Z7414,Z2486,Z2486⟩,(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3339,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,Z4505,Z1113,Z1113⟩,⟨Z1865,Z5479,Z1865,Z1865⟩,⟨(R u114 Z2599 114),(R Z7460 u64 64),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u78 Z274 78),Z3586,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u96 Z1228 96),(R (R (R Z4950 u15 15) u79 79) u90 90),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2047,Z6409,Z2047,Z2047⟩,⟨(R u117 Z2749 117),(R Z7681 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3801,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5072,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2228,(R Z6883 u64 64),Z2228,Z2228⟩,⟨Z2911,(R Z7841 u64 64),Z2911,Z2911⟩⟩,⟨⟨Z956,(R (R Z4103 u15 15) u79 79),Z956,Z956⟩,⟨(R u96 Z1644 96),Z5277,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z7244,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3385,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1130,Z4640,Z1130,Z1130⟩,⟨Z1935,Z5564,Z1935,Z1935⟩,⟨(R Z2660 u113 113),(R Z7511 u64 64),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u4 Z346 4),Z3633,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1311 u10 10),(R (R Z4974 u15 15) u79 79),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2071,Z6561,Z2071,Z2071⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7728,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u78 Z698 78),Z3858,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1495,Z5108,Z1495,Z1495⟩,⟨(R Z2263 u42 42),Z6967,(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z987 4),Z4153,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u1 Z1672 1),Z5310,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2433,(R Z7277 u64 64),Z2433,Z2433⟩,Z3183⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3471,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1164,(R (R Z4906 u15 15) u79 79),Z1164,Z1164⟩,⟨Z1969,Z5833,Z1969,Z1969⟩,⟨Z2697,(R Z7577 u64 64),Z2697,Z2697⟩⟩,⟨⟨(R u1 Z398 1),Z3696,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R (R Z5025 u15 15) u79 79),Z1373,Z1373⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6761,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u117 Z2843 117),(R Z7765 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z840 65),Z3882,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u78 Z1536 78),Z5171,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2297,Z7029,Z2297,Z2297⟩,(R u121 Z3026 121)⟩,⟨⟨(R u53 Z1032 53),Z4224,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1787 u39 39),(R Z5358 u90 90),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2469,Z7359,Z2469,Z2469⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3543,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1198,(R (R Z4929 u15 15) u79 79),Z1198,Z1198⟩,⟨(R u103 Z2014 103),(R Z6232 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2725 53),(R Z7631 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3745,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1393,(R (R Z5048 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2204,(R Z6838 u64 64),Z2204,Z2204⟩,⟨Z2894,Z7805,Z2894,Z2894⟩⟩,⟨⟨(R u114 Z903 114),(R (R Z4065 u15 15) u79 79),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u96 Z1588 96),Z5213,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2336,Z7212,Z2336,Z2336⟩,(R Z3077 u64 64)⟩,⟨⟨Z1076,Z4344,Z1076,Z1076⟩,⟨(R u4 Z1831 4),(R Z5413 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2491,Z7428,Z2491,Z2491⟩,Z3301⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35683 ok35683)
