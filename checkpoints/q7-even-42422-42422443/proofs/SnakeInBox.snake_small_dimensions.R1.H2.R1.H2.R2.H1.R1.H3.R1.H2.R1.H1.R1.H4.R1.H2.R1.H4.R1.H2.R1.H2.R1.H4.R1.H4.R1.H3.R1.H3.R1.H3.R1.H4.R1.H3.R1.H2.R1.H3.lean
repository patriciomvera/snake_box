import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s22363 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 112158508154908) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 8117396131735627300876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 122609439695047) (lf 8117396142730743578656) (lf 122609439695047) (lf 122609439695047)) (lf 1040497)) (node (node (lf 1812045835) (lf 927836086473228332) (lf 1812045835) (lf 1812045835)) (node (lf 11879702695) (lf 6936768483318561112078) (lf 11879702695) (lf 11879702695)) (node (lf 14564384969) (lf 8191291214212866113584) (lf 14564384969) (lf 14564384969)) (lf 3440943)) (node (node (lf 1812127763) (lf 1080963974449463350) (lf 1812127763) (lf 1812127763)) (node (lf 33539064504349) (lf 8560081965106489327636) (lf 33539064504349) (lf 33539064504349)) (lf 6241853473) (lf 3309929)) (node (node (lf 33537051025421) (lf 139646433460344) (lf 33537051025421) (lf 33537051025421)) (node (lf 14027399367) (lf 8560226081394077073430) (lf 14027399367) (lf 14027399367)) (lf 7584210991) (lf 102263507877946))) (node (node (node (lf 1204363) (lf 126452159528988) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 5534689832924518449166) (lf 11879653541) (lf 11879653541)) (node (lf 101553901283135817486237712) (lf 7969930276531855818784) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293449)) (node (node (lf 81000834017446539126980612) (lf 1144008871808794668) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914660876304) (lf 7969885230639977381902) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 120960977551514) (lf 8191291220809935880252) (lf 120960977551514) (lf 120960977551514)) (lf 3277113)) (node (node (lf 84023517546404981246148614) (lf 102262903865402) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2089135) (lf 8117504222524730900500) (lf 2089135) (lf 2089135)) (lf 108203214782563847118798886) (lf 3506557)) (node (node (lf 18144022454287) (lf 6789068428839538032652) (lf 18144022454287) (lf 18144022454287)) (node (lf 13758980235) (lf 6789140494130157486106) (lf 13758980235) (lf 13758980235)) (lf 1974385) (lf 8053882887))) (node (node (node (lf 122887) (lf 100063611633694) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 7305586271203111387150) (lf 12550758539) (lf 12550758539)) (node (lf 1810649) (lf 6936804524210208047140) (lf 1810649) (lf 1810649)) (lf 3277077)) (node (node (lf 81605370723245044590043142) (lf 1144009971320455214) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 33538930286613) (lf 6789095454835348815892) (lf 33538930286613) (lf 33538930286613)) (node (lf 6376087639) (lf 8560280156475442823248) (lf 6376087639) (lf 6376087639)) (lf 3227975)) (node (node (lf 5972959257) (lf 981897976786665550) (lf 5972959257) (lf 5972959257)) (node (lf 55530505183301) (lf 6789122477532624715798) (lf 55530505183301) (lf 55530505183301)) (lf 131957033582792) (lf 9060679710)) (node (node (lf 2214846489) (lf 6493947545257412608012) (lf 2214846489) (lf 2214846489)) (node (lf 112713566560397) (lf 7969840201240773361690) (lf 112713566560397) (lf 112713566560397)) (lf 1085497268139327664) (lf 102258473943068))) (node (node (node (lf 1187975) (lf 119855089664030) (lf 1187975) (lf 1187975)) (node (lf 130304812884133) (lf 6789122473134578204686) (lf 130304812884133) (lf 130304812884133)) (node (lf 103367511432038939215052822) (lf 8191291208715307974694) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3490079)) (node (node (lf 5436088337) (lf 117655797940276) (lf 5436088337) (lf 5436088337)) (node (lf 11511308765289616048152) (lf 8117288049742616723476) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 140202699612367) (lf 3277145)) (node (node (lf 50031738724379) (lf 1144031961552978006) (lf 50031738724379) (lf 50031738724379)) (node (lf 7896134315035445444742) (lf 8191147084731138834454) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1941675) (lf 95666438111278)) (node (node (lf 92370051022980) (lf 8191075021639542636556) (lf 92370051022980) (lf 92370051022980)) (node (lf 8707854109071898083468) (lf 8117306070738196004896) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8121032761) (lf 102258474123292)))) (node (node (node (node (lf 155659) (lf 113258019799068) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 8117414146134136815628) (lf 3825541159) (lf 3825541159)) (node (lf 8781587041621250719886) (lf 7969840204539308245024) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 991345)) (node (node (lf 11476770955) (lf 94566321913900) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 8191147080333092323342) (lf 96218744414351) (lf 96218744414351)) (node (lf 52233044189211) (lf 7231970454783723536440) (lf 52233044189211) (lf 52233044189211)) (lf 3178801)) (node (node (lf 84672462880915) (lf 927843785873408058) (lf 84672462880915) (lf 84672462880915)) (node (lf 68723570860061) (lf 8191183112428646236180) (lf 68723570860061) (lf 68723570860061)) (lf 729169) (lf 3482023)) (node (node (lf 33537319477269) (lf 5903597691702104670220) (lf 33537319477269) (lf 33537319477269)) (node (lf 14564270277) (lf 8560289131788860375062) (lf 14564270277) (lf 14564270277)) (lf 8523735087) (lf 1080976069681348684))) (node (node (node (lf 1597587) (lf 139646433427484) (lf 1597587) (lf 1597587)) (node (lf 15637815465) (lf 6936642382528994508814) (lf 15637815465) (lf 15637815465)) (node (lf 132505178579145) (lf 8117540257918819696672) (lf 132505178579145) (lf 132505178579145)) (lf 3244301)) (node (node (lf 774698310208405636) (lf 95665833541678) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174686383) (lf 8560289127390813863950) (lf 16174686383) (lf 16174686383)) (node (lf 8389369947) (lf 8560262131081817030716) (lf 8389369947) (lf 8389369947)) (lf 3440955)) (node (node (lf 963853893275631750) (lf 963882478497087564) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548449) (lf 8560280123490093989908) (lf 1548449) (lf 1548449)) (lf 130857454854342) (lf 3539327)) (node (node (lf 52229017165839) (lf 7674512144379207122956) (lf 52229017165839) (lf 52229017165839)) (node (lf 14698504387) (lf 8117315074638915878938) (lf 14698504387) (lf 14698504387)) (lf 132507192074449) (lf 126452763689062))) (node (node (node (lf 1171591) (lf 102262903357470) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 8191029986742780477454) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777813) (lf 8117414159328276348964) (lf 1777813) (lf 1777813)) (lf 3211543)) (node (node (lf 7600842263877932630150) (lf 981886979388424244) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 8117261028144852451348) (lf 1499191) (lf 1499191)) (node (lf 6376054863) (lf 8560289170271767347292) (lf 6376054863) (lf 6376054863)) (lf 3375437)) (node (node (lf 12416393367) (lf 1080977168320561230) (lf 12416393367) (lf 12416393367)) (node (lf 13758931139) (lf 7969714098252183502870) (lf 13758931139) (lf 13758931139)) (lf 1080992019110232232) (lf 837764097616855084)) (node (node (lf 2617548835) (lf 7969687071156861091852) (lf 2617548835) (lf 2617548835)) (node (lf 114912724033677) (lf 8560181047596826542106) (lf 114912724033677) (lf 114912724033677)) (lf 13651140118577370775602) (lf 8053309468))) (node (node (node (lf 1253509) (lf 126452159528990) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488486564) (lf 7674566188674247294990) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311441649815) (lf 8560118009296671146032) (lf 119311441649815) (lf 119311441649815)) (lf 3178789)) (node (node (lf 11879456911) (lf 126451891093556) (lf 11879456911) (lf 11879456911)) (node (lf 1531963) (lf 6936714443421567451156) (lf 1531963) (lf 1531963)) (lf 139652943790286) (lf 3391835)) (node (node (lf 102264984453258) (lf 1080983765390327898) (lf 102264984453258) (lf 102264984453258)) (node (lf 1646665) (lf 8191183113528157863958) (lf 1646665) (lf 1646665)) (lf 130857723052202) (lf 8926494772)) (node (node (lf 30239724199971) (lf 7674584201973245181964) (lf 30239724199971) (lf 30239724199971)) (node (lf 52232104501263) (lf 8117315077937450762272) (lf 52232104501263) (lf 52232104501263)) (lf 1024123) (lf 8321925148)))) (node (node (node (node (lf 548899) (lf 1080983764853276700) (lf 548899) (lf 548899)) (node (lf 7046766629) (lf 8117459182130410602508) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 7305793446681575456800) (lf 1712209) (lf 1712209)) (lf 3416479)) (node (node (lf 13624270987) (lf 8855274919476792344620) (lf 13624270987) (lf 13624270987)) (node (lf 16040452239) (lf 7674674275065304383502) (lf 16040452239) (lf 16040452239)) (node (lf 104576584816600607743361050) (lf 8560136028093227171896) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3424565)) (node (node (lf 10182836929063844724740) (lf 981886981401952314) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570745373) (lf 8117414150532183326740) (lf 68723570745373) (lf 68723570745373)) (lf 12986931216839938277408) (lf 3449251)) (node (node (lf 51131384602653) (lf 8117206980551277395980) (lf 51131384602653) (lf 51131384602653)) (node (lf 15638143177) (lf 6789122479731647971354) (lf 15638143177) (lf 15638143177)) (lf 16175194319) (lf 117656066375685))) (node (node (node (lf 106501) (lf 94566321848350) (lf 106501) (lf 106501)) (node (lf 3154485291) (lf 8191020979543525720078) (lf 3154485291) (lf 3154485291)) (node (lf 8855378520966094717072) (lf 8560289137286418513952) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3162383)) (node (node (lf 918828891648401540) (lf 963865985822670894) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16174686377) (lf 6789077440436839301140) (lf 16174686377) (lf 16174686377)) (node (lf 68725718605853) (lf 8191291225207982391364) (lf 68725718605853) (lf 68725718605853)) (lf 3350935)) (node (node (lf 1677910037) (lf 112158508515404) (lf 1677910037) (lf 1677910037)) (node (lf 12685090977) (lf 6936669408524805292054) (lf 12685090977) (lf 12685090977)) (lf 62129454243941) (lf 8321728519)) (node (node (lf 52228882882575) (lf 8559955859918876213260) (lf 52228882882575) (lf 52228882882575)) (node (lf 51132727140421) (lf 7674638252865355120666) (lf 51132727140421) (lf 51132727140421)) (lf 132507057856689) (lf 9060712568))) (node (node (node (lf 598023) (lf 113257751363614) (lf 598023) (lf 598023)) (node (lf 97318390292621) (lf 6789095451536813932558) (lf 97318390292621) (lf 97318390292621)) (node (lf 1613973) (lf 6789194543922755797030) (lf 1613973) (lf 1613973)) (lf 3326231)) (node (node (lf 1140973581) (lf 1144016568389681204) (lf 1140973581) (lf 1140973581)) (node (lf 11437512780695877238806) (lf 6125039689778361270292) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6375989279) (lf 3457359)) (node (node (lf 14563877013) (lf 1144027563506499662) (lf 14563877013) (lf 14563877013)) (node (lf 56630687948871) (lf 6936714444521079078934) (lf 56630687948871) (lf 56630687948871)) (lf 909387) (lf 94567060701228)) (node (node (lf 29140078338083) (lf 6125039685380314759180) (lf 29140078338083) (lf 29140078338083)) (node (lf 121509793800333) (lf 8560226083593100328986) (lf 121509793800333) (lf 121509793800333)) (lf 8523800679) (lf 837764092583575580))) (node (node (node (lf 1384593) (lf 139646433427486) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 8560009904213916385294) (lf 1433647) (lf 1433647)) (node (lf 118761685827734) (lf 7969840213335401267248) (lf 118761685827734) (lf 118761685827734)) (lf 3309861)) (node (node (lf 14026940557) (lf 139646433460276) (lf 14026940557) (lf 14026940557)) (node (lf 94905178115550791936065562) (lf 6936723450620822208532) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6376071249) (lf 3539291)) (node (node (lf 981886983751221386) (lf 131949717749860) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 7047028807) (lf 7969840199041750106134) (lf 7047028807) (lf 7047028807)) (lf 7315693645) (lf 100064484589622)) (node (node (lf 88859811120682653817520134) (lf 6789194529629104635916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912858300615) (lf 6936768493214165762080) (lf 114912858300615) (lf 114912858300615)) (lf 14020088513050138345532) (lf 1144014369366392860)))) (node (node (node (node (lf 1335429) (lf 126450683117596) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 8560226075896518934540) (lf 11342766245) (lf 11342766245)) (node (lf 7583965263) (lf 7674737335355692335136) (lf 7583965263) (lf 7583965263)) (lf 3178761)) (node (node (lf 24740957921293) (lf 9371873825534146887724) (lf 24740957921293) (lf 24740957921293)) (node (lf 62125695688749) (lf 8117414147233648443406) (lf 62125695688749) (lf 62125695688749)) (node (lf 121510733373595) (lf 8117450201319434911804) (lf 121510733373595) (lf 121510733373595)) (lf 3473719)) (node (node (lf 1237015) (lf 1035930176930496570) (lf 1237015) (lf 1237015)) (node (lf 1532079) (lf 8560172037099036901396) (lf 1532079) (lf 1532079)) (lf 13134568226422340206628) (lf 3391869)) (node (node (lf 51131384569869) (lf 5903624713299868942348) (lf 51131384569869) (lf 51131384569869)) (node (lf 6107521035) (lf 7969714100451206758426) (lf 6107521035) (lf 6107521035)) (lf 16040911023) (lf 1080983766262743130))) (node (node (node (lf 1155205) (lf 119852807651358) (lf 1155205) (lf 1155205)) (node (lf 11611234467) (lf 6493929531958414721038) (lf 11611234467) (lf 11611234467)) (node (lf 6107619411) (lf 7674638258362913259556) (lf 6107619411) (lf 6107619411)) (lf 3326223)) (node (node (lf 43433863667727) (lf 1080959576134516782) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959857203) (lf 8559964871516177481748) (lf 3959857203) (lf 3959857203)) (node (lf 68725718491165) (lf 8117540284307098763344) (lf 68725718491165) (lf 68725718491165)) (lf 3260741)) (node (node (lf 2214797333) (lf 963883578008715342) (lf 2214797333) (lf 2214797333)) (node (lf 5570601027) (lf 8191048005539336503318) (lf 5570601027) (lf 5570601027)) (lf 66528037642341) (lf 102263507337246)) (node (node (lf 10551960965571011592206) (lf 8117243009348296425484) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 100344827939109294114947084) (lf 8560081968405024210970) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1085498367919587504) (lf 139647037456508))) (node (node (node (lf 335897) (lf 1080981565829988382) (lf 335897) (lf 335897)) (node (lf 130304007577765) (lf 8117261024846317568014) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775720983) (lf 8560118003799113007142) (lf 52232775720983) (lf 52232775720983)) (lf 3522845)) (node (node (lf 2214731789) (lf 1080977167783411764) (lf 2214731789) (lf 2214731789)) (node (lf 101167352037526) (lf 7231844334202947633172) (lf 101167352037526) (lf 101167352037526)) (lf 52232641437727) (lf 3424599)) (node (node (lf 7969822190145161576596) (lf 117656066490454) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 98531217821735768226848774) (lf 8560036930209727168534) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 614443) (lf 95666437914670)) (node (node (lf 88255274378863047984037892) (lf 7305631306099873546252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8117504253868195217548) (lf 6493992592248802672672) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986798647) (lf 94566321848348))) (node (node (node (lf 1646761) (lf 783720901215895596) (lf 1646761) (lf 1646761)) (node (lf 11142328842871013457934) (lf 7674584203072756809742) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8120901719) (lf 7305793455477668479024) (lf 8120901719) (lf 8120901719)) (lf 3260711)) (node (node (lf 7674638256168252850316) (lf 927841587118587958) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550758555) (lf 7674638249566820237332) (lf 12550758555) (lf 12550758555)) (lf 6376005665) (lf 3457381)) (node (node (lf 51129505521691) (lf 1144040757646032998) (lf 51129505521691) (lf 51129505521691)) (node (lf 5973352521) (lf 7305793441184017317910) (lf 5973352521) (lf 5973352521)) (lf 16175177933) (lf 927843786745823290)) (node (node (lf 6715398561535624495238) (lf 8117360102938608271372) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405666967751) (lf 8191147090228696973344) (lf 131405666967751) (lf 131405666967751)) (lf 17114710238) (lf 102262903357468))))) (node (node (node (node (node (lf 90119) (lf 963883575726948380) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 8191183108030599725068) (lf 1384489) (lf 1384489)) (node (lf 122609439662223) (lf 8191183119025716002848) (lf 122609439662223) (lf 122609439662223)) (lf 8389599345)) (node (node (lf 1812062219) (lf 963864884029063212) (lf 1812062219) (lf 1812062219)) (node (lf 11879702671) (lf 7674638246268285353998) (lf 11879702671) (lf 11879702671)) (node (lf 14564384921) (lf 8191345257408394657840) (lf 14564384921) (lf 14564384921)) (lf 3457327)) (node (node (lf 10134659219) (lf 100063880609846) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860085) (lf 6936804515414115024916) (lf 68723570860085) (lf 68723570860085)) (lf 761937) (lf 3391851)) (node (node (lf 51129237069837) (lf 882783598934523918) (lf 51129237069837) (lf 51129237069837)) (node (lf 14564270279) (lf 8191327228716233981974) (lf 14564270279) (lf 14564270279)) (lf 8523735143) (lf 102263642095674))) (node (node (node (lf 1335435) (lf 131949449314332) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 5682263785514463297550) (lf 12416524453) (lf 12416524453)) (node (lf 132505178595533) (lf 8117504229121800667168) (lf 132505178595533) (lf 132505178595533)) (lf 3326217)) (node (node (lf 81000834017453136398098436) (lf 1144008871808827436) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879702701) (lf 8560181040999756775438) (lf 11879702701) (lf 11879702701)) (node (lf 122060489179290) (lf 8560226102284798001212) (lf 122060489179290) (lf 122060489179290)) (lf 3309881)) (node (node (lf 118207768879251) (lf 1144016568390189114) (lf 118207768879251) (lf 118207768879251)) (node (lf 139650460467374) (lf 8560226080294565445652) (lf 139650460467374) (lf 139650460467374)) (lf 131407277777095) (lf 3539325)) (node (node (lf 52229017165851) (lf 6936642381429482881036) (lf 52229017165851) (lf 52229017165851)) (node (lf 13893198019) (lf 6936714446720102334490) (lf 13893198019) (lf 13893198019)) (lf 7584161873) (lf 8926494820))) (node (node (node (lf 188423) (lf 981886979388424222) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 7674521152677973508110) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832836757) (lf 8560118002699601379364) (lf 14832836757) (lf 14832836757)) (lf 3293461)) (node (node (lf 113811198713999) (lf 100063611633716) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339638464533) (lf 6936669407425293664276) (lf 31339638464533) (lf 31339638464533)) (node (lf 6376087631) (lf 8560289163674697580624) (lf 6376087631) (lf 6376087631)) (lf 3260743)) (node (node (lf 5973155865) (lf 9371927887421373104206) (lf 5973155865) (lf 5973155865)) (node (lf 11953832472922519257092) (lf 6936696430122569564182) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 131957033582760) (lf 8926494750)) (node (node (lf 2214830097) (lf 6789095450437302304780) (lf 2214830097) (lf 2214830097)) (node (lf 121509793849485) (lf 8117414153830718210074) (lf 121509793849485) (lf 121509793849485)) (lf 974931) (lf 112155286552604))) (node (node (node (lf 1253511) (lf 1144034160575987742) (lf 1253511) (lf 1253511)) (node (lf 130303739076749) (lf 6936696425724523053070) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038389123694614) (lf 6936804530807277813808) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3522847)) (node (node (lf 5436219409) (lf 1080983764853276724) (lf 5436219409) (lf 5436219409)) (node (lf 12416639145) (lf 8191075026037589147668) (lf 12416639145) (lf 12416639145)) (lf 140202699579599) (lf 3293529)) (node (node (lf 50031738740763) (lf 1144031961553010774) (lf 50031738740763) (lf 50031738740763)) (node (lf 8486430125394151096454) (lf 8560081966206000955414) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1958091) (lf 95666572329006)) (node (node (lf 94569275629700) (lf 8560009903114404757516) (lf 94569275629700) (lf 94569275629700)) (node (lf 1695823) (lf 6494001599448057430048) (lf 1695823) (lf 1695823)) (lf 8120901689) (lf 6711312412)))) (node (node (node (node (lf 286731) (lf 117655797940252) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 8191201122429109239820) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092566125297806) (lf 8117414157129253093408) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3162371)) (node (node (lf 13624254603) (lf 1144008871808237612) (lf 13624254603) (lf 13624254603)) (node (lf 11745452175) (lf 8560081961807954444302) (lf 11745452175) (lf 11745452175)) (node (lf 104576584825608357357961290) (lf 7969840217733447778360) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244337)) (node (node (lf 1220629) (lf 927843786141843514) (lf 1220629) (lf 1220629)) (node (lf 33538661785629) (lf 8560117993903508357140) (lf 33538661785629) (lf 33538661785629)) (lf 5973352481) (lf 3424627)) (node (node (lf 51129505521685) (lf 6051171644292049518604) (lf 51129505521685) (lf 51129505521685)) (node (lf 15638012101) (lf 6051252716781923729434) (lf 15638012101) (lf 15638012101)) (lf 7449731119) (lf 1144026464464650316))) (node (node (node (lf 1597603) (lf 139646433460252) (lf 1597603) (lf 1597603)) (node (lf 15637881001) (lf 7305577264003856629774) (lf 15637881001) (lf 15637881001)) (node (lf 132505178579089) (lf 8191327234213792120864) (lf 132505178579089) (lf 132505178579089)) (lf 3260685)) (node (node (lf 918813498284261508) (lf 819750797746552878) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132503030833321) (lf 5682272796012252938260) (lf 132503030833321) (lf 132503030833321)) (node (lf 6241869853) (lf 8191345264005464424508) (lf 6241869853) (lf 6241869853)) (lf 3473723)) (node (node (lf 963870386017198214) (lf 963882478765523020) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1515697) (lf 5903651740395191353366) (lf 1515697) (lf 1515697)) (lf 130857454854310) (lf 8926298140)) (node (node (lf 17044242358287) (lf 7969660049559096819724) (lf 17044242358287) (lf 17044242358287)) (node (lf 14698504331) (lf 8191102050933888303130) (lf 14698504331) (lf 14698504331)) (lf 132507192074417) (lf 126452897906790))) (node (node (node (lf 1237127) (lf 1144016568389681182) (lf 1237127) (lf 1237127)) (node (lf 33538393350157) (lf 8559964868217642598414) (lf 33538393350157) (lf 33538393350157)) (node (lf 1810629) (lf 8191201135623248773156) (lf 1810629) (lf 1810629)) (lf 3227927)) (node (node (lf 927837190414786694) (lf 1080966172666970164) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 31339772698647) (lf 8191048004439824875540) (lf 31339772698647) (lf 31339772698647)) (lf 8523604055) (lf 3539277)) (node (node (lf 14563877015) (lf 1080977168588996686) (lf 14563877015) (lf 14563877015)) (node (lf 918844288368394372) (lf 8117288050842128351254) (lf 918844288368394372) (lf 918844288368394372)) (lf 131957033337000) (lf 1035922481221517356)) (node (node (lf 11208532131) (lf 8117261023746805940236) (lf 11208532131) (lf 11208532131)) (node (lf 130306960662733) (lf 7969930273233320935450) (lf 130306960662733) (lf 130306960662733)) (lf 8121147495) (lf 8321744924))) (node (node (node (lf 1384581) (lf 131949449314334) (lf 1384581) (lf 1384581)) (node (lf 8707655931444491223180) (lf 7969714093854136991758) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609976533143) (lf 7231970450385677025328) (lf 122609976533143) (lf 122609976533143)) (lf 3195173)) (node (node (lf 14026940559) (lf 131949717749812) (lf 14026940559) (lf 14026940559)) (node (lf 11585104750433446281258) (lf 7231862348601457147924) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 139652943757518) (lf 3440987)) (node (node (lf 119857170497674) (lf 1080983765658763354) (lf 119857170497674) (lf 119857170497674)) (node (lf 4899528773) (lf 7231970436092025864214) (lf 4899528773) (lf 4899528773)) (lf 7584194661) (lf 837769595174993974)) (node (node (lf 56628540203047) (lf 7969732107153134878732) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929465358) (lf 8191102054232423186464) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1040507) (lf 139646432870428)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119854821228572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 7969930265536739541004) (lf 3825606697) (lf 3825606697)) (node (lf 5436465229) (lf 7674728328156437577760) (lf 5436465229) (lf 5436465229)) (lf 3514795)) (node (node (lf 11476885643) (lf 837764096744439852) (lf 11476885643) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 8191183109130111352846) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 104576584825607806998102042) (lf 8191291218610912624696) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3473717)) (node (node (lf 10182836931263069331460) (lf 981886981670387770) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12685107373) (lf 8191201126827155750932) (lf 12685107373) (lf 12685107373)) (lf 827491) (lf 3187075)) (node (node (lf 33537050976269) (lf 8190993956846249820172) (lf 33537050976269) (lf 33537050976269)) (node (lf 5302231115) (lf 6936696432321592819738) (lf 5302231115) (lf 5302231115)) (lf 16175194287) (lf 117656670666838))) (node (node (node (lf 172037) (lf 95665565057054) (lf 172037) (lf 172037)) (node (lf 3959791659) (lf 5682272792713718054926) (lf 3959791659) (lf 3959791659)) (node (lf 1080978823360118928) (lf 6936723459416915230756) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3211535)) (node (node (lf 1171471) (lf 963865986091106350) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 6936651393026784149524) (lf 16174686353) (lf 16174686353)) (node (lf 8389369933) (lf 8560226106682844512324) (lf 8389369933) (lf 8389369933)) (lf 3547567)) (node (node (lf 2214797335) (lf 1144026463994839116) (lf 2214797335) (lf 2214797335)) (node (lf 103366442483872) (lf 7231817313704694988822) (lf 103366442483872) (lf 103366442483872)) (lf 66527500755045) (lf 9060712476)) (node (node (lf 10551960966121102983190) (lf 5682272791614206427148) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 44535388872717) (lf 7969786158045244817434) (lf 44535388872717) (lf 44535388872717)) (lf 132507057660081) (lf 139646903238776))) (node (node (node (lf 598021) (lf 113258019799070) (lf 598021) (lf 598021)) (node (lf 103915460059301) (lf 6936669404126758780942) (lf 103915460059301) (lf 103915460059301)) (node (lf 120960776175764) (lf 6936768496512700645414) (lf 120960776175764) (lf 120960776175764)) (lf 3244315)) (node (node (lf 2214731791) (lf 927853678659469364) (lf 2214731791) (lf 2214731791)) (node (lf 12416639127) (lf 6493974571253223391252) (lf 12416639127) (lf 12416639127)) (lf 8523603999) (lf 3490127)) (node (node (lf 12416458905) (lf 981902374564741206) (lf 12416458905) (lf 12416458905)) (node (lf 98530627489893313900199942) (lf 6789149499130388987926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 909355) (lf 1144008872278605868)) (node (node (lf 55528894308389) (lf 6493974566855176880140) (lf 55528894308389) (lf 55528894308389)) (node (lf 130305886822541) (lf 8191345245313766752282) (lf 130305886822541) (lf 130305886822541)) (lf 8523800663) (lf 981879282806915100))) (node (node (node (lf 1646737) (lf 139646433460254) (lf 1646737) (lf 1646737)) (node (lf 26941189316623) (lf 6493992582353198022670) (lf 26941189316623) (lf 26941189316623)) (node (lf 122060220711062) (lf 8117414165925346115632) (lf 122060220711062) (lf 122060220711062)) (lf 3162407)) (node (node (lf 11879587985) (lf 837769594302578742) (lf 11879587985) (lf 11879587985)) (node (lf 11585104749883086422042) (lf 7674593213570546450452) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 778329) (lf 3318163)) (node (node (lf 18143888236565) (lf 8322482276) (lf 18143888236565) (lf 18143888236565)) (node (lf 5436416069) (lf 8117414151631694954518) (lf 5436416069) (lf 5436416069)) (lf 7315693613) (lf 100064484622390)) (node (node (lf 88859811120685952419553286) (lf 6936768482219049484300) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 122609573945547) (lf 7674638256163890004000) (lf 122609573945547) (lf 122609573945547)) (lf 2089087) (lf 102261292744732)))) (node (node (node (node (lf 1597573) (lf 8053882908) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 8117540246923703418892) (lf 11879653543) (lf 11879653543)) (node (lf 5436448841) (lf 7969885240535582031904) (lf 5436448841) (lf 5436448841)) (lf 3211529)) (node (node (lf 42334217805837) (lf 8855419034664868462636) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695688721) (lf 8191201123528620867598) (lf 62125695688721) (lf 62125695688721)) (node (lf 122610245001371) (lf 8117459208518689669180) (lf 122610245001371) (lf 122610245001371)) (lf 3522871)) (node (node (lf 47832447049751) (lf 1035930177198932026) (lf 47832447049751) (lf 47832447049751)) (node (lf 2089147) (lf 7674737328758622568468) (lf 2089147) (lf 2089147)) (lf 1892455) (lf 3416479)) (node (node (lf 85837127663781805736280084) (lf 6051198665889813790732) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13893214411) (lf 8117288053041151606810) (lf 13893214411) (lf 13893214411)) (lf 17114718415) (lf 119855693922394))) (node (node (node (lf 1220741) (lf 131948911951902) (lf 1220741) (lf 1220741)) (node (lf 12550774955) (lf 6789077437138304417806) (lf 12550774955) (lf 12550774955)) (node (lf 6107586627) (lf 7969786163542802956324) (lf 6107586627) (lf 6107586627)) (lf 3178773)) (node (node (lf 81604190059559036492267526) (lf 1080959576402952238) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3959873587) (lf 5903651739295679725588) (lf 3959873587) (lf 3959873587)) (node (lf 14832853197) (lf 8191327260602071187536) (lf 14832853197) (lf 14832853197)) (lf 3342661)) (node (node (lf 3825410069) (lf 963883578277150798) (lf 3825410069) (lf 3825410069)) (node (lf 13356277955) (lf 6051252714582900473878) (lf 13356277955) (lf 13356277955)) (lf 108807751488355205487591464) (lf 8926298142)) (node (node (lf 1318945) (lf 5903651734897633214476) (lf 1318945) (lf 1318945)) (node (lf 114912724082885) (lf 6936804518712649908250) (lf 114912724082885) (lf 114912724082885)) (lf 8892402629997261095088) (lf 94560953024540))) (node (node (node (lf 598041) (lf 1144031961552699422) (lf 598041) (lf 598041)) (node (lf 103915728511117) (lf 8191048001141289992206) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106488855) (lf 7969840207837843128358) (lf 48934106488855) (lf 48934106488855)) (lf 3408159)) (node (node (lf 3288473613) (lf 113257751363636) (lf 3288473613) (lf 3288473613)) (node (lf 66524279136309) (lf 7305631310497920057364) (lf 66524279136309) (lf 66524279136309)) (lf 69825364353055) (lf 3539287)) (node (node (lf 1269787) (lf 1035945570361720918) (lf 1269787) (lf 1269787)) (node (lf 118211393167559) (lf 6936768487716607623190) (lf 118211393167559) (lf 118211393167559)) (lf 109412288176133264657432618) (lf 1035923580733145134)) (node (node (lf 88255274414891845003001860) (lf 7674566187574735667212) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8707800064226900869260) (lf 6789140497428692369440) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986667575) (lf 1144008871808172060))) (node (node (node (lf 7379454317793767374980) (lf 783720901484331052) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11142328842871013425166) (lf 6789149494732342476814) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8120901705) (lf 8560172052492199690288) (lf 8120901705) (lf 8120901705)) (lf 3309863)) (node (node (lf 1204243) (lf 981884782378696758) (lf 1204243) (lf 1204243)) (node (lf 103366643761306) (lf 7969786154746709934100) (lf 103366643761306) (lf 103366643761306)) (lf 778273) (lf 3424615)) (node (node (lf 15944730714125) (lf 131949717815408) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047094345) (lf 8191237156723686408214) (lf 7047094345) (lf 7047094345)) (lf 16175177901) (lf 981886982274367546)) (node (node (lf 8486285992611741450374) (lf 8191147079233580695564) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858267791) (lf 8560081971703559094304) (lf 114912858267791) (lf 114912858267791)) (lf 8523849849) (lf 1144016568389681180))))) (node (node (node (node (node (lf 286727) (lf 1035941170838618140) (lf 286727) (lf 286727)) (node (lf 2751782949) (lf 7674692288364302270476) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125297862) (lf 7305757417884556427296) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1024121)) (node (node (lf 9597722763) (lf 1080958476085526572) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221903) (lf 7969786151448175050766) (lf 131403519221903) (lf 131403519221903)) (node (lf 119311374549144) (lf 8560280138883256778800) (lf 119311374549144) (lf 119311374549144)) (lf 3506479)) (node (node (lf 10403094675) (lf 1144014369366933558) (lf 10403094675) (lf 10403094675)) (node (lf 33539064438813) (lf 7969822183543728963604) (lf 33539064438813) (lf 33539064438813)) (lf 6241787937) (lf 3457387)) (node (node (lf 51131384569883) (lf 846777891659677752) (lf 51131384569883) (lf 51131384569883)) (node (lf 15638012103) (lf 8191345243114743496726) (lf 15638012103) (lf 15638012103)) (lf 7449927727) (lf 1144016568860000314))) (node (node (node (lf 1597579) (lf 131949717749788) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 5903624714399380570126) (lf 15637749925) (lf 15637749925)) (node (lf 132505178595529) (lf 8191291205416773091360) (lf 132505178595529) (lf 132505178595529)) (lf 3178765)) (node (node (lf 112711552835723) (lf 837765192095268910) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524526737) (lf 8191327224318187470862) (lf 97318524526737) (lf 97318524526737)) (node (lf 1810525) (lf 8117540273311982485564) (lf 1810525) (lf 1810525)) (lf 3359035)) (node (node (lf 118209782145171) (lf 1144016568390221882) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548473) (lf 8117540251321749930004) (lf 1548473) (lf 1548473)) (lf 131407277777063) (lf 3383707)) (node (node (lf 18144022421519) (lf 7231790286609372577804) (lf 18144022421519) (lf 18144022421519)) (node (lf 14698537163) (lf 6789149501329412243482) (lf 14698537163) (lf 14698537163)) (lf 7584161841) (lf 139646903238756))) (node (node (node (lf 319495) (lf 1080966172666970142) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 7969669057857863204878) (lf 1417261) (lf 1417261)) (node (lf 1777861) (lf 7674692301558441803812) (lf 1777861) (lf 1777861)) (lf 3326229)) (node (node (lf 783705509597364358) (lf 100063880069172) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 33538661720085) (lf 7674539170375017906196) (lf 33538661720085) (lf 33538661720085)) (node (lf 8523604059) (lf 8191345279398627213400) (lf 8523604059) (lf 8523604059)) (lf 3293511)) (node (node (lf 10268893333) (lf 113257751543886) (lf 10268893333) (lf 10268893333)) (node (lf 11953940559313576148996) (lf 7231844335302459260950) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1080992019110232232) (lf 9060712478)) (node (node (lf 10625473221738958618640) (lf 6936669403027247153164) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 121510062301381) (lf 8191201130125690634266) (lf 121510062301381) (lf 121510062301381)) (lf 974899) (lf 6711132188))) (node (node (node (lf 1646727) (lf 8053882910) (lf 1646727) (lf 1646727)) (node (lf 130304812884109) (lf 7231844330904412749838) (lf 130304812884109) (lf 130304812884109)) (node (lf 122610110881991) (lf 7674674293757002055728) (lf 122610110881991) (lf 122610110881991)) (lf 3211553)) (node (node (lf 9731956877) (lf 119854821228596) (lf 9731956877) (lf 9731956877)) (node (lf 12416639129) (lf 8560009907512451268628) (lf 12416639129) (lf 12416639129)) (lf 122610177982670) (lf 3342681)) (node (node (lf 85232590831888008332066826) (lf 1035947769116541018) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8486466154191170060422) (lf 6936804516513626652694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1958059) (lf 1144009971790233646)) (node (node (lf 1368103) (lf 6936714439023520940044) (lf 1368103) (lf 1368103)) (node (lf 44535523106831) (lf 6789149504627947126816) (lf 44535523106831) (lf 44535523106831)) (lf 66527500640313) (lf 131948911951900)))) (node (node (node (node (lf 548875) (lf 117656066375708) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 8560136003903971360780) (lf 3288670245) (lf 3288670245)) (node (lf 8781650092566125265038) (lf 8191201133424225517600) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3195139)) (node (node (lf 10403045515) (lf 6863008545114027376684) (lf 10403045515) (lf 10403045515)) (node (lf 11745419407) (lf 6936804512115580141582) (lf 11745419407) (lf 11745419407)) (node (lf 104576584825608357357961242) (lf 8117414170323392626744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260721)) (node (node (lf 83417800140907063963435012) (lf 9371873833230728282170) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570810925) (lf 7674692292762348781588) (lf 68723570810925) (lf 68723570810925)) (lf 729121) (lf 3252619)) (node (node (lf 33537319477261) (lf 6493893502061884063756) (lf 33537319477261) (lf 33537319477261)) (node (lf 14564335817) (lf 6125039693076896153626) (lf 14564335817) (lf 14564335817)) (lf 16175194343) (lf 1080977169192976462))) (node (node (node (lf 7158066364012550996100) (lf 94561490010142) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034123428) (lf 7674512145478718750734) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1080978823360118984) (lf 8191345248612301635616) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3293453)) (node (node (lf 7527046280383705464964) (lf 8855274920576303972398) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686381) (lf 5903633724897170210836) (lf 16174686381) (lf 16174686381)) (node (lf 68725718605901) (lf 7969885260326791331908) (lf 68725718605901) (lf 68725718605901)) (lf 3506491)) (node (node (lf 963870385950048390) (lf 981896877006602316) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515681) (lf 6493947550754970746902) (lf 1515681) (lf 1515681)) (lf 130857387475110) (lf 9060679708)) (node (node (lf 52228882915351) (lf 8117234002149041668108) (lf 52228882915351) (lf 52228882915351)) (node (lf 8043708269824413548682) (lf 6789194537325686030362) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132507191877809) (lf 131950321827952))) (node (node (node (lf 1368199) (lf 112158239719454) (lf 1368199) (lf 1368199)) (node (lf 33538124849165) (lf 5903651735997144842254) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832672917) (lf 8560136017098110894116) (lf 14832672917) (lf 14832672917)) (lf 3277079)) (node (node (lf 927837190347636870) (lf 102262634922036) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11437512781245968695334) (lf 8559982885914686996500) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 6376054815) (lf 3408207)) (node (node (lf 10805780629) (lf 113258020143182) (lf 10805780629) (lf 10805780629)) (node (lf 1630279) (lf 8191075027137100775446) (lf 1630279) (lf 1630279)) (lf 893003) (lf 94566926450732)) (node (node (lf 11476967587) (lf 8191048000041778364428) (lf 11476967587) (lf 11476967587)) (node (lf 121510062301325) (lf 8117504225823265783834) (lf 121510062301325) (lf 121510062301325)) (lf 8121147479) (lf 139646432690204))) (node (node (node (lf 1646725) (lf 131949717749790) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486540) (lf 8117288046444081840142) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122060287959238) (lf 7305757426680649449520) (lf 122060287959238) (lf 122060287959238)) (lf 3227941)) (node (node (lf 10805715085) (lf 8322482228) (lf 10805715085) (lf 10805715085)) (node (lf 11585104750433446281242) (lf 8117306064141126238228) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 778333) (lf 3473755)) (node (node (lf 119859250946194) (lf 119855089909850) (lf 119859250946194) (lf 119859250946194)) (node (lf 5436416071) (lf 7305757412386998288406) (lf 5436416071) (lf 5436416071)) (lf 7584194637) (lf 100064484425782)) (node (node (lf 88858040197222780681601030) (lf 8191093036038052151308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100949364644900102929432590) (lf 8560036935707285307424) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1007707) (lf 100063611633692)))) (node (node (node (node (lf 1138821) (lf 119855089664028) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 8117504218126684389388) (lf 7046832169) (lf 7046832169)) (node (lf 62127843434573) (lf 8191237162221244547104) (lf 62127843434573) (lf 62127843434573)) (lf 3547567)) (node (node (lf 13624369291) (lf 837764097012875308) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 8560117990604973473806) (lf 1450033) (lf 1450033)) (node (lf 122610379350219) (lf 8191345261806441168952) (lf 122610379350219) (lf 122610379350219)) (lf 3408183)) (node (node (lf 10268876947) (lf 9371927876426256826426) (lf 10268876947) (lf 10268876947)) (node (lf 12685099180) (lf 8560136008302017871892) (lf 12685099180) (lf 12685099180)) (lf 843875) (lf 3219847)) (node (node (lf 51129237020685) (lf 5534689831825006821388) (lf 51129237020685) (lf 51129237020685)) (node (lf 6107537483) (lf 7231844337501482516506) (lf 6107537483) (lf 6107537483)) (lf 17114718439) (lf 117656066375687))) (node (node (node (lf 303109) (lf 95665833492510) (lf 303109) (lf 303109)) (node (lf 3959808043) (lf 5903633721598635327502) (lf 3959808043) (lf 3959808043)) (node (lf 1080978823360086160) (lf 6789194542823244169252) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3244303)) (node (node (lf 25840603766799) (lf 981880384332185646) (lf 25840603766799) (lf 25840603766799)) (node (lf 8855234388183685070992) (lf 8117243013746342936596) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6241755165) (lf 8560262135479863541828) (lf 6241755165) (lf 6241755165)) (lf 3178821)) (node (node (lf 3825410071) (lf 1144026463994871884) (lf 3825410071) (lf 3825410071)) (node (lf 1597507) (lf 7674539171474529533974) (lf 1597507) (lf 1597507)) (lf 57731273498697) (lf 139646903238684)) (node (node (lf 10551960966121102983182) (lf 5903633720499123699724) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 51132727140365) (lf 8117360110635189665818) (lf 51132727140365) (lf 51132727140365)) (lf 132506789224625) (lf 139647037456504))) (node (node (node (lf 204817) (lf 1144027563506122782) (lf 204817) (lf 204817)) (node (lf 95119232770189) (lf 7231817309306648477710) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 8560081975002093977638) (lf 1761367) (lf 1761367)) (lf 3375389)) (node (node (lf 3288473615) (lf 1080976068271767604) (lf 3288473615) (lf 3288473615)) (node (lf 101717107859607) (lf 6789122476433113088020) (lf 101717107859607) (lf 101717107859607)) (lf 52232909938719) (lf 3178833)) (node (node (lf 14563942553) (lf 981902374833176662) (lf 14563942553) (lf 14563942553)) (node (lf 98531217785703672605851654) (lf 6936723451720333836310) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 811083) (lf 819750798618968110)) (node (node (lf 55528894341157) (lf 6789122472035066576908) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306960629901) (lf 8560280126788628873242) (lf 130306960629901) (lf 130306960629901)) (lf 8523800631) (lf 1080958476085461020))) (node (node (node (lf 1384601) (lf 783720896652492844) (lf 1384601) (lf 1384601)) (node (lf 11142049619144025096206) (lf 6936714440123032567822) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 1777753) (lf 8191201142220318539824) (lf 1777753) (lf 1777753)) (lf 3211559)) (node (node (lf 14027071633) (lf 837769594571014198) (lf 14027071633) (lf 14027071633)) (node (lf 12685107371) (lf 6789194534027151147028) (lf 12685107371) (lf 12685107371)) (lf 6376071201) (lf 3490145)) (node (node (lf 18143888236557) (lf 1080990362728530022) (lf 18143888236557) (lf 18143888236557)) (node (lf 5973286981) (lf 8191201127926667378710) (lf 5973286981) (lf 5973286981)) (lf 8389501005) (lf 100064618840118)) (node (node (lf 127005875298467) (lf 7674638245168773726220) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912858300559) (lf 7969786161343779700768) (lf 114912858300559) (lf 114912858300559)) (lf 14093884496544902529118) (lf 1080966172666970140)))) (node (node (node (node (lf 1138823) (lf 8322318364) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 8191345237617185357836) (lf 12416524455) (lf 12416524455)) (node (lf 7583965261) (lf 8117459193125526880288) (lf 7583965261) (lf 7583965261)) (lf 3227913)) (node (node (lf 80999653353768227677749252) (lf 1080958476891324460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215841098488869093392) (lf 7305793436785970806798) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122060556427466) (lf 7969930291925018607676) (lf 122060556427466) (lf 122060556427466)) (lf 3211577)) (node (node (lf 84022336846697872777953286) (lf 1080966173204283450) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499311) (lf 8117459186528457113620) (lf 1499311) (lf 1499311)) (lf 57731273252903) (lf 3441021)) (node (node (lf 85837127663781805736280076) (lf 6124985642184786214924) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13758980291) (lf 8191075029336124031002) (lf 13758980291) (lf 13758980291)) (lf 17114718383) (lf 131950321729636))) (node (node (node (lf 1351813) (lf 8053489694) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 6936651389728249266190) (lf 11611234443) (lf 11611234443)) (node (lf 6107586579) (lf 8191147092427720228900) (lf 6107586579) (lf 6107586579)) (lf 3195157)) (node (node (lf 81605370651179753903570950) (lf 95665834098734) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 31339638579221) (lf 6125012668180596998164) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832845004) (lf 8560262142076933308496) (lf 14832845004) (lf 14832845004)) (lf 3162439)) (node (node (lf 5972893717) (lf 9371909873022863589454) (lf 5972893717) (lf 5972893717)) (node (lf 13624729795) (lf 6125039690877872898070) (lf 13624729795) (lf 13624729795)) (lf 132506789404873) (lf 131950321729566)) (node (node (lf 18144022470681) (lf 6051225687487578062860) (lf 18144022470681) (lf 18144022470681)) (node (lf 121510062301387) (lf 8117396139432208695322) (lf 121510062301387) (lf 121510062301387)) (lf 1085498367919390896) (lf 95660598870044))) (node (node (node (lf 598057) (lf 1080983764853276702) (lf 598057) (lf 598057)) (node (lf 130304007577741) (lf 6051252710184853962766) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 8117414160427787976742) (lf 52232641372183) (lf 52232641372183)) (lf 3440927)) (node (node (lf 5435957261) (lf 113258019799092) (lf 5435957261) (lf 5435957261)) (node (lf 11511025036863824265240) (lf 7674566191972782178324) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 122610245099727) (lf 3178841)) (node (node (lf 32437673631771) (lf 1080981566635507798) (lf 32437673631771) (lf 32437673631771)) (node (lf 127008023060679) (lf 7674638250666331865110) (lf 127008023060679) (lf 127008023060679)) (lf 1958125) (lf 1080959577006932014)) (node (node (lf 774711505958748292) (lf 7969714092754625363980) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8707854109071898132620) (lf 6936714450018637217824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8121147449) (lf 95665565057052))) (node (node (node (lf 1138699) (lf 837764092583641132) (lf 1138699) (lf 1138699)) (node (lf 11142328842320922066958) (lf 6936723447322287325198) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8120901657) (lf 8560181059691454447664) (lf 8120901657) (lf 8120901657)) (lf 3326247)) (node (node (lf 1543675923) (lf 100063612010550) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 8117360107336654782484) (lf 1548349) (lf 1548349)) (lf 6241853521) (lf 3457383)) (node (node (lf 33537051025429) (lf 1144046255204139120) (lf 33537051025429) (lf 33537051025429)) (node (lf 7047159881) (lf 8117504223624242528278) (lf 7047159881) (lf 7047159881)) (lf 15906480301) (lf 102263507681338)) (node (node (lf 8486322021408760414342) (lf 8560081960708442816524) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 122609573945487) (lf 6936804522011184791584) (lf 122609573945487) (lf 122609573945487)) (lf 1040509) (lf 981896874993221660))))) (node (node (node (node (node (lf 548871) (lf 1080977167783411740) (lf 548871) (lf 548871)) (node (lf 3288670247) (lf 7969840193544191967244) (lf 3288670247) (lf 3288670247)) (node (lf 8191291231262545068174) (lf 7674692299359418548256) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1024113)) (node (node (lf 10403029131) (lf 94566053478444) (lf 10403029131) (lf 10403029131)) (node (lf 11745452199) (lf 8117360104038119899150) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 8560289146082511536176) (lf 1794139) (lf 1794139)) (lf 3522863)) (node (node (lf 10403111059) (lf 1144014369366966326) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860077) (lf 8117396136133673811988) (lf 68723570860077) (lf 68723570860077)) (lf 761889) (lf 3285391)) (node (node (lf 18143888187405) (lf 5682236762817187397644) (lf 18143888187405) (lf 18143888187405)) (node (lf 14027399365) (lf 8560280124589605617686) (lf 14027399365) (lf 14027399365)) (lf 8523735119) (lf 112159112331340))) (node (node (node (lf 1335443) (lf 8322482204) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 6493920524759159963662) (lf 12416589993) (lf 12416589993)) (node (lf 132505178595473) (lf 8560226086891635212320) (lf 132505178595473) (lf 132505178595473)) (lf 3195149)) (node (node (lf 112711552868493) (lf 95665565106222) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849709) (lf 8191345238716696985614) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241869901) (lf 8191327249606954909756) (lf 6241869901) (lf 6241869901)) (lf 3391803)) (node (node (lf 819738705199775878) (lf 9371873843126332932172) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1548465) (lf 8191345242015231868948) (lf 1548465) (lf 1548465)) (lf 128108608413863) (lf 3506559)) (node (node (lf 52229017165847) (lf 7305577262904345001996) (lf 52229017165847) (lf 52229017165847)) (node (lf 13893197963) (lf 6936723453919357091866) (lf 13893197963) (lf 13893197963)) (lf 7583965233) (lf 139647037456484))) (node (node (node (lf 581639) (lf 102262634922014) (lf 581639) (lf 581639)) (node (lf 33538393350181) (lf 8117243010447808053262) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564237461) (lf 7969840206738331500580) (lf 14564237461) (lf 14564237461)) (lf 3162391)) (node (node (lf 927820697673220230) (lf 927843783054671924) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11363464596172608782372) (lf 7969687075554907602964) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 6376087583) (lf 8560280160873489334360) (lf 6376087583) (lf 6376087583)) (lf 3342663)) (node (node (lf 10805780631) (lf 1035941172315209806) (lf 10805780631) (lf 10805780631)) (node (lf 11953940561512800755716) (lf 7674566193072293806102) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 128108541313192) (lf 783720902088310828)) (node (node (lf 10805772432) (lf 7674539165976971395084) (lf 10805772432) (lf 10805772432)) (node (lf 130306155323589) (lf 8560136011600552755226) (lf 130306155323589) (lf 130306155323589)) (lf 679987) (lf 126450682544156))) (node (node (node (lf 1187973) (lf 126451891093534) (lf 1187973) (lf 1187973)) (node (lf 6936768500368374268044) (lf 7305631307199385174030) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122610110881943) (lf 8117396151526836600880) (lf 122610110881943) (lf 122610110881943)) (lf 3277089)) (node (node (lf 10805715087) (lf 119855089664052) (lf 10805715087) (lf 10805715087)) (node (lf 101717040758936) (lf 6789140490831622602772) (lf 101717040758936) (lf 101717040758936)) (lf 139652943790294) (lf 3359067)) (node (node (lf 120409073868939) (lf 1035947769384976474) (lf 120409073868939) (lf 120409073868939)) (node (lf 8486466157489772093574) (lf 7969822184643240591382) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1663147) (lf 8926462004)) (node (node (lf 30239724216359) (lf 7231862344203410636812) (lf 30239724216359) (lf 30239724216359)) (node (lf 52232238784527) (lf 7969741125347505913888) (lf 52232238784527) (lf 52232238784527)) (lf 13872496543862660726840) (lf 8053489692)))) (node (node (node (node (lf 286739) (lf 1144031961552699420) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 8191237151226128269324) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092016033906830) (lf 8560136014899087638560) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3260675)) (node (node (lf 11476787339) (lf 819749698234925100) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 7305739393590442262542) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357895706) (lf 8191201146618365050936) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3309873)) (node (node (lf 10182728842672787832836) (lf 963872582892437562) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723570810909) (lf 7969840197942238478356) (lf 68723570810909) (lf 68723570810909)) (lf 663585) (lf 3424633)) (node (node (lf 51129505521677) (lf 6936615359831718608908) (lf 51129505521677) (lf 51129505521677)) (node (lf 15638077641) (lf 6493974574551758274586) (lf 15638077641) (lf 15638077641)) (lf 17114734831) (lf 113258624155726))) (node (node (node (lf 1089541) (lf 837764092583575582) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 8117234003248553295886) (lf 1400875) (lf 1400875)) (node (lf 941365585509941392) (lf 8560280130087163756576) (lf 941365585509941392) (lf 941365585509941392)) (lf 3326221)) (node (node (lf 918828891447050372) (lf 837765196524503086) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132503030833297) (lf 6493929535256949604372) (lf 132503030833297) (lf 132503030833297)) (node (lf 51133398229021) (lf 7969930296323065118788) (lf 51133398229021) (lf 51133398229021)) (lf 3522875)) (node (node (lf 1253401) (lf 981896877275037772) (lf 1253401) (lf 1253401)) (node (lf 1450145) (lf 6789095455934860443670) (lf 1450145) (lf 1450145)) (lf 1908841) (lf 8321728517)) (node (node (lf 52228882915343) (lf 8191020978444014092300) (lf 52228882915343) (lf 52228882915343)) (node (lf 1679437) (lf 6936768489915630878746) (lf 1679437) (lf 1679437)) (lf 132507057856721) (lf 8926494840))) (node (node (node (lf 1630343) (lf 981897974504865822) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 6493947546356924235790) (lf 97318390292645) (lf 97318390292645)) (node (lf 1810581) (lf 8191345250811324891172) (lf 1810581) (lf 1810581)) (lf 3293463)) (node (node (lf 1187857) (lf 102262903357492) (lf 1187857) (lf 1187857)) (node (lf 11437512781245968695318) (lf 6051252713483388846100) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 8523604047) (lf 3440975)) (node (node (lf 12416393365) (lf 1144027563506466894) (lf 12416393365) (lf 12416393365)) (node (lf 47834058006599) (lf 8560009908611962896406) (lf 47834058006599) (lf 47834058006599)) (lf 892971) (lf 94566926483500)) (node (node (lf 11476983971) (lf 8559982881516640485388) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323533) (lf 8191291202118238208026) (lf 130306155323533) (lf 130306155323533)) (lf 8121147447) (lf 94561490010140))) (node (node (node (lf 1253521) (lf 8322482206) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488437388) (lf 8191075022739054264334) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122060287959190) (lf 7674692308155511570480) (lf 122060287959190) (lf 122060287959190)) (lf 3260709)) (node (node (lf 11879456909) (lf 139646433427508) (lf 11879456909) (lf 11879456909)) (node (lf 11585104750433446215706) (lf 8560027921910960783380) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 6376103969) (lf 3490139)) (node (node (lf 119859250946186) (lf 126452159529060) (lf 119859250946186) (lf 119859250946186)) (node (lf 5973286983) (lf 7674692293861860409366) (lf 5973286983) (lf 5973286983)) (lf 8389501029) (lf 1080963975053443126)) (node (node (lf 88859811084653856798556166) (lf 6936723446222775697420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644899552838074382) (lf 6789194540624220913696) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1007675) (lf 100063880069148)))) (node (node (node (node (lf 1204357) (lf 1144034160575987740) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 8191291194421656813580) (lf 7046897705) (lf 7046897705)) (node (lf 5436465225) (lf 8560172043696106668064) (lf 5436465225) (lf 5436465225)) (lf 3383707)) (node (node (lf 1155085) (lf 927836089560449068) (lf 1155085) (lf 1155085)) (node (lf 26941189365777) (lf 7674692289463813898254) (lf 26941189365777) (lf 26941189365777)) (node (lf 122610379350171) (lf 7969876248729490063420) (lf 122610379350171) (lf 122610379350171)) (lf 3424567)) (node (node (lf 83572884127876) (lf 102262903701562) (lf 83572884127876) (lf 83572884127876)) (node (lf 1532087) (lf 7674728321559367811092) (lf 1532087) (lf 1532087)) (lf 57731139018789) (lf 3375485)) (node (node (lf 51131384569877) (lf 5682263784414951669772) (lf 51131384569877) (lf 51131384569877)) (node (lf 6107553867) (lf 7674566195271317061658) (lf 6107553867) (lf 6107553867)) (lf 16040911055) (lf 119855693725786))) (node (node (node (lf 565253) (lf 102258474123294) (lf 565253) (lf 565253)) (node (lf 11745468587) (lf 6124994650483552600078) (lf 11745468587) (lf 11745468587)) (node (lf 1080978823225868432) (lf 6936768495413189017636) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3260687)) (node (node (lf 43432789811215) (lf 981880384600621102) (lf 43432789811215) (lf 43432789811215)) (node (lf 3691421747) (lf 8191029990041315360788) (lf 3691421747) (lf 3691421747)) (node (lf 8389369885) (lf 8191345268403510935620) (lf 8389369885) (lf 8389369885)) (lf 3195205)) (node (node (lf 5972893719) (lf 8043744299713359953998) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 8117261029244364079126) (lf 4765294659) (lf 4765294659)) (lf 66528037642343) (lf 94566925828126)) (node (node (lf 10551960966121102950414) (lf 6936651388628737638412) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 51132458639373) (lf 8191147086930162090010) (lf 51132458639373) (lf 51132458639373)) (lf 1085498367919587536) (lf 139646903238780))) (node (node (node (lf 598033) (lf 981902372551442462) (lf 598033) (lf 598033)) (node (lf 103915460059277) (lf 7674539167076483022862) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232775721031) (lf 6936804525309719674918) (lf 52232775721031) (lf 52232775721031)) (lf 3490077)) (node (node (lf 5435957263) (lf 963883575726948404) (lf 5435957263) (lf 5435957263)) (node (lf 12282290327) (lf 6936696429023057936404) (lf 12282290327) (lf 12282290327)) (lf 52232909873183) (lf 3408215)) (node (node (lf 14564139161) (lf 9371927891819419615318) (lf 14564139161) (lf 14564139161)) (node (lf 98531217821732469624815622) (lf 7674593214670058078230) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 811051) (lf 837765197128482862)) (node (node (lf 88253503491431971867082756) (lf 6936696424625011425292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854109071898132676) (lf 6125057710773940551712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986798679) (lf 94566053412892))) (node (node (node (lf 1646745) (lf 8043564137036567134252) (lf 1646745) (lf 1646745)) (node (lf 11142328842871013457958) (lf 7305649321597894688782) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 5973401673) (lf 8560136023695180660784) (lf 5973401673) (lf 5973401673)) (lf 3227943)) (node (node (lf 14027202705) (lf 927841586850152502) (lf 14027202705) (lf 14027202705)) (node (lf 12685107355) (lf 6936768486617095995412) (lf 12685107355) (lf 12685107355)) (lf 778321) (lf 3514795)) (node (node (lf 33537319477275) (lf 126452159676518) (lf 33537319477275) (lf 33537319477275)) (node (lf 7047028805) (lf 8560136009401529499670) (lf 7047028805) (lf 7047028805)) (lf 8389500973) (lf 1144014369836744758)) (node (node (lf 127005875364007) (lf 7969786150348663422988) (lf 127005875364007) (lf 127005875364007)) (node (lf 122609573945543) (lf 8117360113933724549152) (lf 122609573945543) (lf 122609573945543)) (lf 17114718431) (lf 102262634922012)))) (node (node (node (node (lf 1204359) (lf 126451891093532) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 8560280119092047478796) (lf 15637749927) (lf 15637749927)) (node (lf 7583965201) (lf 8560181050895361425440) (lf 7583965201) (lf 7583965201)) (lf 3260681)) (node (node (lf 81000833945388945089052676) (lf 94566322470956) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795094032) (lf 8191237152325639897102) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122060556427418) (lf 8117504244514963456060) (lf 122060556427418) (lf 122060556427418)) (lf 3227961)) (node (node (lf 84023517438318590189256710) (lf 1080966173472718906) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2089143) (lf 8560181044298291658772) (lf 2089143) (lf 2089143)) (lf 108203214782563847118798918) (lf 3473789)) (node (node (lf 18144022454295) (lf 6493920523659648335884) (lf 18144022454295) (lf 18144022454295)) (node (lf 14698520779) (lf 8560009910810986151962) (lf 14698520779) (lf 14698520779)) (lf 16040714415) (lf 8926462052))) (node (node (node (lf 1613957) (lf 8321925150) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 7231799294908138962958) (lf 12550758563) (lf 12550758563)) (node (lf 14832836805) (lf 8560081973902582349860) (lf 14832836805) (lf 14832836805)) (lf 3227925)) (node (node (lf 81605370723237347941498886) (lf 1144009971320422446) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538930286629) (lf 6493947549655459119124) (lf 33538930286629) (lf 33538930286629)) (node (lf 1826911) (lf 8191345275000580702288) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 3825475609) (lf 981897976518230094) (lf 3825475609) (lf 3825475609)) (node (lf 111063963566275) (lf 6493974572352735019030) (lf 111063963566275) (lf 111063963566275)) (lf 132506789404841) (lf 131950455947294)) (node (node (lf 2214846493) (lf 6125012663782550487052) (lf 2214846493) (lf 2214846493)) (node (lf 114912724082829) (lf 7674692296060883664922) (lf 114912724082829) (lf 114912724082829)) (lf 1085498367650955440) (lf 3489906716))) (node (node (node (lf 79791760605869320014184452) (lf 119854821228574) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460010125) (lf 6493974567954688507918) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038939215151126) (lf 8191201136722760400934) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3473695)) (node (node (lf 3288604689) (lf 1144027563506122804) (lf 3288604689) (lf 3288604689)) (node (lf 11511308765289750265880) (lf 7969714097152671875092) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 140202699612375) (lf 3211609)) (node (node (lf 50029859676187) (lf 117656066654294) (lf 50029859676187) (lf 50029859676187)) (node (lf 127008023109831) (lf 8117360108436166410262) (lf 127008023109831) (lf 127008023109831)) (lf 1941707) (lf 95666438078510)) (node (node (lf 774711505958748292) (lf 8117288045344570212364) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8707854107422429315212) (lf 7231862355198526914592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121032793) (lf 95665833492508))) (node (node (node (lf 1006739467) (lf 918828887084269612) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 7305658328797149446158) (lf 97318524510351) (lf 97318524510351)) (node (lf 12691900403601495359512) (lf 8117504237917893689392) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3408175)) (node (node (lf 1812111379) (lf 1080963974181027894) (lf 1812111379) (lf 1812111379)) (node (lf 33539064504365) (lf 8191147083631627206676) (lf 33539064504365) (lf 33539064504365)) (lf 761945) (lf 3539303)) (node (node (lf 51129237069845) (lf 1144046255204171888) (lf 51129237069845) (lf 51129237069845)) (node (lf 13490512069) (lf 8191291199919214952470) (lf 13490512069) (lf 13490512069)) (lf 7584211047) (lf 1080966174076698682)) (node (node (lf 8486322024707362447494) (lf 6936804511016068513804) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 131405666967695) (lf 7969822190140798730272) (lf 131405666967695) (lf 131405666967695)) (lf 1040505) (lf 112158239719452))))))
set_option maxRecDepth 524288 in
private def p22363 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18aa346c7070d1918de38386368d831c1c36146778e1a19da325c70d0c9518fe386863e8d671c34360469b8d661a6a331c6b30cc5196635986588cc31bdc33046578dee195a372c7090e091aee388870e8d231c4434846b18d621aea363c6b10dc91ade35886c68d1f1bcc380467b8de61a3a339c6f30cf519c637986708c1b1c5430646238e2a1ada305c7130c151886389867280bf188c02f461b8c42017a30cc61b00bd183e30c805e8027183c009460d8c1a004a357c6af0d661ca42f542f38bde0bca176c5ef05d90bc62f782f08be317a42f8448f8bda123a249c5ed0925122e2f6848a891b17b424644918bda124228cc5130a3135e60278d7a9aeb15ec6ba4d49809635226b8c4231ae1359e2bc8d669a17013468540a981de02a2684c04f1a11345e0258d168803013c20041df8432077a143c093050d33e601d8cf899e7087c6794ce9807633a2680c0f11a0133b60a78cec99d7021c67541f9809a07e20fdc04d03f507f602681fc840301341004365809e0d921b1c04f06c50d86027836086cf013c1b341ff809a07fa057c039015d02ae01c80aa822f00ec08b40c980920322066c049019904a60258128825b012c096412b809604aa065c0490195031602480c4818f012406340ad807202b2058c0390161049e025812683bb00f40ee41e3807a078a0f0c03d03c10d2e01f834a90f301246bc4703860e21e22adc7030ab521e60b1861710f1361e18d816c8c17182c0094d8591fe18144804091818a023c04885689b07125c0b64d81936a2ab40bd8b2a9aff35fc6038509181135fe287850d193935f66298c6305962d6a6bcc0eb07ea35e2670c23701d603c41498ce104d535ee1f8833d06c535e604880c69aef0e4c20983ea9aeb0abc6b24d43804a0e9c6a14d7382e6061c4e54d718b220e6c2054d6f9ade062c0c789ae9adf2c9c0c38a1c9adb29344c4817b14492e565328b4503562e526b5cb9b169606ac5364d69803a007c0b54d678b22108c2de4d658b22109c2de4d638a2a16142ec81eb0a413586156826e9abf1a0413b4c3398822d441658c329abb16442dc4ccd971e2b4c0bd89d295a308d466649d1971a27440bd8ad09ab70a5413b4d598b1a16e2368c7090da1355e37c89d702f62e4a37cc173030e2712175c5ef046a0baa349c2c70df21c243494d558aca16f266dc6830d55172666d85c88df716142ec81eb0df609ea6a5cd4b00bd354e01c803d0b72159413545f58b1a14aa2f5c5eb0be9354638486f88c3b1c3430e805e9a6f017c69b81d69a9f052403d46478e26191a69fc1531a7d353636f863d8e2a18f26a5c6270c3524f607e811e926f130426184c51279132649b89570992250a49bc4cb099e24da6a4c14b024d351e14f82df1a8b1a7c3454d4386ca103a34bc7110d2d1c2e388870b0b9118c638986309a831bf435546278e2a189a69fc0f300f534f607a807a9a770c0c40e4d398b6a0cca69bc66b0c351e9e66786948cdb1c3433646d98f4a1e9c03d416f81d601ea0b6c16f004205b2367c2b3056201ea32fc5ed0576058c66a848d0cbb1abc35986f0836f197c1f685090a1e11840db86d90e22197232fc6cf0da21c4438486d90cbe118428681b69a43176c690446388c634d638886d88da71bdc3694d3381ee01ea698c6b30d5d34be19088a69a5b1a6437ec7090df934ae18f88c29a5310cc38b4d27857634962f782ea9a4717bc0b184c7091d348608d82d09a3f108c204471b873e12ec25046678cce187e30f805e8d3f1c3434f47038e061c6c36646e38dc61a8e37986a29a3b10e422f4d1b8a4e151a392c5930b791c16382855a8e33163c2fc46e78af60e9468a46118c221c62120c7250dcd059e120816705f534660398077038d07de1af81f68deb23b418d85fd11dd184e30986f49a2f041c0964d158b2215a21d1c3a7074600b2689c59706be14b2377c4b10fcd1ba630986ee87431c6c374439d87420e7401646878afa340a30ac6150d0d1bee29086818d021c4437d4d11846a09da687c231053209da686c23505760bca643c5a70b46321a341c7090d05342e0fc859903f91a8616f805f0d42187e383861e9a130cec1b14c1b807a08640e581e08503013410d828103f102a601c825b0151306660c8c1b06da308260cc36f06f23062683c03b029e01ea679c527070a33ca0efc1cb03bd34160268237047207ea609cd0506da0dac6094d0598320dcc6084c179a0a307c1b58c169a0b0dc41bb8c108803100419e8360850f0a1c17c81cf0485340e11d85689a0300e413183cf015933ce0268cf299ff013410e807a99fb05a40b58cfb85f2126c2b44cf9820a053c08b4cf7846e15f467ac39f0ad133ce0fe802b06c933c61c083f7086933be027838500f5309e2d285a7184d33b601c8ce899d7097c6714ce9820a045a673cce3015615f41344ce585ee05a2671c039015119ae38a866a99c3086402681cb03f9337e140804d043607fa35ec7130d791a9e17981b90d4b1a9c38d865a8c2f17a435286ad0c2e184c38b86ef091e15342f84cdd817206d266dc70b0e221aa2219c7250d4910b6216807308653366325870d0c69335e1cf84a099ab058c1794cd389ba33461d284a2999f1c6c3534ccd85720baa665c2bb05e121e62f6816305dd07de2cc81f70a59150e11a823310f115062a080790a85) (ReplayFast.packedGroup 6 0x23c13f80c89dab00dc1ba861e8df31be44cb817713453b4e16a81fc9da3187c320810e9d9f039404280c49d9b0f340554d37839234da765c01d00c202aa764c0850191066e0cd86570d59206629b853910313b1e0a28103022d3b1601080aa9d8704cc08f4ec181be338275fc0ab1d7b008408b4ebb8ab2124275cc3fd1c5d1236260843909190abe15785bc9d6f0e1c1a54eb5855608ac2dc4eb39036208c298881e9d630e1c07883c9086d3abe078842e9d5b0a9c2dc4eab871e16d4754c0f70869346e1c28d1a8dc70b7c371847e9a37087c68d47a18bca145c3d04ea7874a102a5d1c52d1b3e14a2574cba313ca05ec5744ea582a233a2751ca0b1896092463a4ea18af210ac07683dc9d3f039c6cc4e9d8b6616b42b445c18ace128a2dfc5c10aba16fa74cc35f1bee3a64239852d1a92087c01381f89d37046c5a64e9986be11b274bc4331a493a5611281e29d270e2c1a54e9184663492747c1cb03f13a366b181eb0dfe1a6c1684e8b81ea071a744c183035638c2743c12308dd3a1616181d69d0702140728ce3015638bc062839b0b3e37a231cc6b70c711ace06b809f0c521acc1f283529d0303f408843e18aba158c1ed43d987c2157c1ec4e7f87aa0f0c2b44e7d847e0bea73dc10d05ba1a8c3214e7987c638ba33ec51d03de0d6435b867c9cef00c406e860e9ceb0e2c1fa85691ce70f1c1a54e7181b200c402180fd0c3239be31e8e689cdb0e3c21b8e6b8b5e16a42b44e69830e043a733c0ff02e6043a732c38b0af20d2a206c3370685101e203840c9cc70d0c358862e9cc3152472fc0750909397603784849cb703c421a4e599c9610da72bc11d001e07b26b0c39f1ac139562ae856307b937a62be8de89ca705542424e5180f201c421a4e4f86e21872726c55f0ace09a2725c3bf079e15a2724c22b1be9391e09e80fd08b60482722c13101fa06c408780bd0c7e18d2721c2251c83009c0f04e3f80b6015c02e81d70ce2190c316810d1c7b002404e4dff80b6015c005800f013a37fc0874e3b81fe05ec0874e3980ae0174139807f03de028431386749c6f0fdc23583609c6b021c055448989120592719c09302d519a60f886210cd138c603f80bd013e18ce31386328ca701fc05f41658202059408f864b0ca538be04280e5018d38b60448e2b81e202aa714c1a50266387c08086351c4f192c08f4e25839207c4711c51b0a8d329e57b8ae90492268a64ecca7193a13e46044e2181aa034c5f94e1f810602f270ec0e101ae297a70dc033006e00d45754e19898e1c0a70bc23504f138560e481d69c2700fc01c83da9c2308d466e86a505dd383e03981c69bb717f46ed4e0d81da02c2705c1470255382607380ca9c0f165c0fa852c9c0b18f43244e03810e05aa700c09d1bff18ac3204dfd8c3e1b8423f4dfb820e04a26fcc2b7059d37de2cb835f0a5137d61c8854a9be7075428c4df18ab20bca383c3030e0d37be11a870c9bdb153c2f84deb846e09b26f4c2370ad1236646a841311b1379e1ca8d229bcb07ac6904de3874615a26f0c30902c2370a6d4c5971b5137662bb8dd89bbf02e437d4dc9857637226eec145024d376e2ff897a9a5b34b41664dd9861a17c228ac5150bb21c2a4bec6050bfa25f2389c58b0e25375e32e8d229bab08cc1838d269ba702e42c582788ccf199c0e24dd18c3a18d26e7c2bb1a41373605c858b1aed372e0f2852c9b930adc4654dc78ace09b26e2c11b0bb634721f5c3970172162c1f542ed85760bb26e1c61705d937060a5812a9b7f36fc4758301123d36fe1878309119536f621c82350cbd36ee1cd84e49b7301c403a81c69b6f054c0e3807105cd36d617c85689b670dfc1a54db18696114a6a2cd45054136be037843697070bdc0b64aa597060694552426184c215a26d6c147024d36ae0448ce28e431c8432b819c9b530d7c2024da78b2a17e26d2c6e90919368e19d83609b4316542968529043e152a6cfc21f03f1367618785f09b370d0c358805e9b33023406245e788ea179a6cbc1070292049a6cac02906c5364e2a685f09b2319ec30d4d8f829e045a6c6c08d0199362e30d867b053d362609086470c1d35ee04680c69ae7041c0b44d61897612726a1c59d0bf134fe07580ca9a1f11942424ce7860617c4694870699cb041c0934ce18c3619ec1504cd58ade17c2665c47508c12b4611a82f2927b08a42a447298b3617e238ac0e901951c4e11886e4816b02d438944078ac6101a389c60b0c1d06de26881b68d4f17bc353470384661c0a048c04901210a961528ce08e2300746a1470f8072339a37dc5150df51c362f78cd48e13062c6b946f983121be2383c5ef15a11c16021893c8e0315ec6b04227844e34fa37bc5811a1d1bce0438ce485df17bc177410d8066043228fc5150a3d076601a81d883b700d40ed41d7806a075a1a1c03706850d1601b8344814300c4050409d8062027204fc031013d028e01880a28243010c090411f8086047a08ec0430239044601981108177010405d40bf808202fa05ec0410179030602080c083df01140f741f1808a07c20f6c04503d9044e0198112868f00dc1a341f3808a07ca087c033021d1b0e2f78cca86ab011c1aa4357808e0d5a1a9c04706a50d6602383588a43145429040138e0e004a35cc7070d7119e638386788cdf1c1c337462b8e0e)) (q (ReplayFast.packedGroup 6 0x2bdc04c8d05016e3b1469dc05901f6033c0788d3b18dd1ace1e883c918e613f4637428985860b8205bcaf7013234144f9828918e204f473880fb021e190402c80290d66391c05b8ed11a763b541b78c6f18d631b41b0854b08460d2a05bcf0b18e204f406c80dd01a22fc463780b7150139c602c80fb06d20e3c7a98ed09c8f11544f9809901f62bdc1448c71027a043c31d86470d663c2c0918e8716b6042408f812108e20b240138edd03fa2a046be8f2902a62fc2359c0fb027a043c3208d0500b200a40678d3b1daa31bc635854b08560d2a144cd0500b203ec00f801707221114635828916b604c4087863b0c8e1acc03d8485019e1154768836b06e631b463784651eb631d477f8bf08d6704c402c81551eb22fc4636836b1ce10a261c88d0500b203ec00f8017029601ec06782891da20dac7ae8c6c8513041c5d78081002e0e4400f814b00f6016c09c813b17e2318c7ad8f5501ce3d3c6378a8108aa11a463683370d6502de0a38153016e3d8463640b796b60e3c31d86470066008401380291c8e02dc6be8337018e031429282891cea31aa7b0c0211e3f0fec0634e2b875e0da41a0834b18d534160218f6116b5075e1c88f36838703c41e68e2d0e1d026657b803300b203ec0108f1f1e962d6c098809917e205cc0c3818b175e27cc6398f19088231c40e18c6d03ae34141bc837518de31ac1e28e2a9a0b04c4021803300b203ec014861f0c9a3b0c22a841283af033c0708e35079a31ba0e1c04306de3b9c32681c30c3d026657b8f1f1e962d6c7208c371a0a27cc0ca8c7301323c2c0eb844118e1075e07a8c6f019e04c4021803300b203ec1bc861f0c820444161832d18c5026657b8e411e3e3d2c5ad8d0513e606546398131008630dc019805901f605540a98c7118c60b0c08886410cde02640eb8e150022314c05b8d1b18d902de1b780b68133016401480990c3e3b541bc8c6b18de09be1e2834a84cf099c2b0826e9a0b04c461b805901f6008400f80271dd603b4671815502a61c3c1228c7118c608dc16181110c761904323866f1c2a314c0fc8d050592149c7238c6c9e97007c0838baf02e605ec5f889f3028e3baa78fc07306d20e141c78391071631b46378c7118d604f478f8f6516b53c7e1c88c71071631ac1c28c6d066e0e3c637836900e6008422d8f4b0d7a3c7c7b3c3e307ca3cc27b2c03300b200840838baf02f627cc74180ab15020ebc06b8d9a9ec3009c0148047008a3d846368c53024a0e1429383649ec73c5c4f94f61808e011463681fd18a53d7e2858c709ebb11a42424f5b82aa03d47854f5982aa2fc40ab8cf3870a046407d802919e631d423283651dc2149c5408d7d1e520472679c119034e3bfc08e8455059233cc6be4f578a1631ba7aac06f1dd603d44f983b318dd3d4e06e8c6e816f116c021805901f6008431d86410d7a191c30f83531dce033c1f180b71e613cd61648119003e005c01380cf00f6055c0aa8d7d17e207e40698f349e9704c4021805900420e3c1c58c6f18d639dc77489f299b3336408e4f3782aa3baa02cc02700b2318c1078f37186d3d0612a8e7f0155149629281fb0b26152279bc20303c1388e0f08c3680b3080c02c895918e20b9c0a98f4092b3055c17341fd8a4e07f2209c50b09ea31bc63a838107ee0d820e9c1f918a501667a58c37040a314c1088c771a3631b47a58c37042231dc1648f3716b6017402c820301f6074c1c88f4f08aa048432684450d8231ac19b8e2306ad074e6368f4b186e084463b82c91e6e2d6c02c80fb18e2116c09086490c9a18f431186c108e2104c635845108962bdc6398111021e074c25b895888270174101833706a60d5c1a1851b0826151c1c78c6e9ea305ec7904f4f82ae3d361c884849e97080c7204f498bbe11fa7a3c17b13e603b47a2c3d101553cde1018f451e6e318c16a8c53040a390461b4f4584063cdc631814905cd3d0e00f8017070e34f27a0c50d17e13cfe1a189f31e7b0ebc79dc0ed01553ce622a812a9e6f08241078c53183630da79ac28d15013cce0768ce29e63031c5404f2f875e0ecc796c0ab13e53cae0fe8c529e5306940d08b5b020e2eba793c3c9085d3c962088c770b7e168c6c24f2381ba0ecc04f4f218102027a78fc36d06a53c7621f8c6a9e3721ac302886c9e33069478bce8315013c5604280e501553c4e1e480aa88bb0f8c1fd8c6d066e11741a94f11820604a2787c38d09093c36043870e9c9f011c7274f0b802e007c03d4f09802a007403d4f07876e027a782c043033e199a781c3f31d5d3c061c683f708ca0d826cdc047066e366a0ecc05d049237fc0ec866d0cde18a4320809d0012043a77fc1a71d85399e09c8e669dfb022404585689de3119c7784efb87ca02f277cc1ab04e602ea77bc1ab1c3d3b460198ed09a7700cc09e83791da11fce3f98d3b0fc53bd619b851d06a93bce03f83b301410abe2bd82ae9de3052c6fd4eef81ca338a776c435085e15e42c685b90a7e121403d8cef009611ca775c03901da01ea1fac3f507fe15a2142c4e30e5109fe13f82850ad13ba61b480730d6a10341d780aa9dcf116c08f4ee581fe0b0c0864ee380de01dc21a8579085d35260838d489dc3100c1b04edf840a07240ed4edd880635ea702ce05021d0006360861f00020d4a76dc435085e3b662bc83de9daf) (q (ReplayFast.packedGroup 6 0x3c2c1c084f118dd037623580dc8183026463b828f18e20df405b8af700b203ec0148b5b0086030476884fd08aa116422d8c7518da0376310838118de037406b89f31502100c71744fd86fa177c137c10f1a9a11fa0e9c51b0a3a3caa060cb5b0086026463b828f18e20df405b8af70066016407d8027018231b422d861917e213f4635826f019e03b407380f51c9e183c4f98a8118de18d435e864707ca194c1ac812104e2147416481d289fb0a3c638845b013231dc1be80b7066e390461b8517068a188c36f8f4884df2bdc010802909fa31bc1c38f1313e606541378c7289fb0a3c63880210dba01dc36a89f31e8a13f463946d5813231dc1478c7102a6318c2f2804306fa02dc57b803300b203746fe46198daa31c2060cb5b00420304039838106fe31bc6358f2f0ca20a3c6388af70086026463b837d016e00cc02c8027068f186431183470dc3145c71146dd8a16199e0e38bf08ca3037467940c196b6010c04c8c77051e31c41be80b715ee00cc02c801f002e030422a86d517e2199c63a8651016e2bdc68087048dab00846a58f568ccf030422a8b5b0086026463b828f18e20df405b8af70066016407d801f002e1b5408f86518c9a194430f86c7019e199c03d46d5818211545ad809915ee13f463986d5175e05ec0d58f628dab009c6c183191b06125c18d8317065a13a40fc83f71afa3c9463744fd8086026463b828f18e20df405b8af70066016407d8021003e009c0ca89f31d063bac0768a8102a6338c0558c630bca11fc36e86e10c8e187c09080d7059239c46378d0b03f20efc6f440c196b60a3c638802906c21b540608d0118ea0fdc7708c6f150206ac5d78d0509fa31ca682c4971b060c6c2734d01851e31c405b80fb003e005c22c81a7035a06c40908bf1175e2a040738d99051a39c403d46d58052010c04c8c77051e31c41be80b715ee00cc02c8021003e005c32686510c3e1b1c067807b0c4231d422c84f118de352c5f8866782a6318c2f2847e8c430d841fb8ee118de11a606b8a80818300a41b283610b2e0f8c5ad8043013231dc1478c7106fa02dc57b803300b203ec013811f023a11641648c7507ee3b846378a8101ae183c31880c104e207e4295428f816e026463b8af70066016407d8027005211a45f8828f18da0e0c3108c6f01c20dec3338f4b030e2d6c4f980431e32183c3188647023e047422a82c906c20d941f185970a5607e413880c11e2d199e04c8c770c4231bc1bd846917e203841478c6d070602dc57b803300b200a4333836107c634045ad8107175e1b5454080411e52374470f4d0181c2016407d80431da1199e23286668dab2fc4201866789f231d2310c28f18da0e0c04c80210052188407583fb06c603242cc828d0a55188657b846917e20a3c6368383016e007c00b8a810c4201ec0ab83328c4318845ad80f113e601fc06980291e0231d40108d4b070603ec72283e306c211547028efe8c4301bc1a7428f88d22fc405b809918ee2bdc02c80fb0042011c1b886d518de0e346a5828f16b6052c3108f0a851f008457b846917e21b546378d4b071a02dc04c8c7700b203ec00f8017004e346c33380cf01b23cd4069807b13e6047454081570c9e192463186730c7a04341618c371a02077412a83f51d9209c4707828f1a09383e1c68e4b0b7210c2333c46917e21b546378d1b00422bdc3338d4b830e062c4f98c731a7703c47664d1b8042069c7948c7515020ff407580c69a0b314c28e81f28ccf011c02c809918ee0dc405b8af7006611a43338bf08dab11a42878bf088d302dc04c8c7715ee00cc02c801f002e009c0aa840d18de0dec2348b5b00861b546368d051dd601ec4f980cf01ce39dc30d8a810c621a8c1f2865304e20cb463185e105be0b240fc8d7c9a0b05547074cf381ae3d8a36ac46916b6010c04c8c77081a31bc1bd8155016e016400f801707063bac03d89f3019e039c73b8a810c6201fc3598c7503620f9c05e46b387060554687446982aa11a41a78c6c88d3026463b840d18de0dec0aa80b715ee016407d801f002e011c2348c6b07123d2c03d8621819e3b42234c047020e2ebc1bd803300b210844f9817b010203746a58f22884305540f8c0ed038d02de57b812f00b604e4098813d17e22d6c6388107175e02dc4f9817b01021114635834f18da0cdc0f88c6f081b0e347ad434f87063d720f8c3b31cc63c8a05bcaf702622d6c09d8c63027a31c409c8bf100aa016c097809918ee008400f802701da3bac1c18389071a31b46358c6f1ece3cf405b86bd0daa168c21040b7866e3bd41aa8c530a363b4a04ccaf7003e02dc04c8139027a2fc40eb8c70813302dc68280991c8230dc57b803300b203ec00f801703e231c41c881d717e20d3c03d8485019e03940788455150231bc7948e050e0a2d6c0838469175e31b4041836d1ba23bea1a7c01f03ae2fc41c88d050066016407d80270296055c5ad8c630586043431d86410c62191c3108cf318da103435982c91e6a07e430f8271051a2a0479480c1069e1c12359c0fb18c6016473d440d98a635f471241f1816e341404c8af700b203ec00b810f0c76190431086b91a76391c1d786b318d60dd476a840d068631b4008838519de346c2a38c530a3607bc0f882711ce22fc406980e1150231bc1fd8ec89ce3051c0a98d7c9c8f) (ReplayFast.packedGroup 6 0x1e421783cd0a0e31ca0fec51d18ed074e08a8c6f008604cc07d819f1d86193406080b71502192431e8627000601e402c802903a631ac01b861f06d60ddc6368c7707f60d8c29f8e5083a7000c038807902ca31cc2778c7507fa10bc1d783c91e4227ca0b2c44d1cce2bda08ac043026603ec0cf8ec30c9a0164070850b0a0a31c46398f1d006e0dcc30f40c1800601c402c802102ea05e44f98c73018202ac63583cd006e31bc0708114816f03ec0cf8ec30c9a04cc021800300e2016401080d3016e05d40bc89f318e603040558c6b079a00dc6378115868a187a05bc0d31c520f8c07d819f1d86193431b86490c46189c0998043000601c403c805900520a3c63a800718da0d842328c710a163b542808c6f18d631cc1e2842e800f020c038807906ae31bc21783af013e27cc1e48c6b066e0dac1a1400380b203ec001810502062ebc5ad8043000e2fc40cf8133016e31bc0fe8a8101a6020c1f3811518e2074c07889f3006205d42068c6d08063b0c0b286490c9a189c30f809f06d6129c635844d18e5100e0a88402881b001c5f88003020a2ebc05b8c6f022a31c40e980f113e605d40a883e703fa2a040818b5b00523c0463a828f08071154242428f8106034c099819f1c52130c0b2411587ce001c5f881fd1502034c001810316b604cc0828baf033e010c02c80fb00520454636850118e61134635803706ea3b54307864d0c620a3a08ac00717e207f454080d3016e31bc001810316b604cc0828baf033e010c02c80fb1dce0dbc326861f1daa00c463589f301e204521f3c00717e207f454080d3016e31bc001810316b604cc0828baf033e010c02c80fb07020e341c38c6d18e231ac7738ed50c9907f605b8c6f000603ac08a8c6b03a631c40fe89f307ce1924311840318da0cdc78a8375075e0d0a201c0eb004200a41c083fb1e2a0d8c76483bf0b3237a467143e7800602dc63780eb03a631c40818b5b000e2fc40998105175e067c07d8029023e3b9c22a845918da31d41c08ee083fb000c05b8c6f03a631c408a8c6b02062d6c0038bf1026604145d7819f0086016407d802901b23b54326811f1dce11542098c6c83a7007c00b8151071a01ea08ac0b718de000c1c381151e1503060bc8f4518e502de0fe802900060d140038bf101c2040c5ad8133020a2ebc0cf804300b203ec30786310c8e047c22a80c118da02dc5408e1f07c60d841c18f5e816f000c0818b5b000e2fc40998043068a038402c860f018231b40828baf016e27cc00f801701ca074c638815106b70e0c03d41d3800e142c5f840c18006040c5ad80fb000e2fc40998105175e067c323811d059218c435e80c118ee01641a280b713e6038400f8017004e3b9c0e98c7102a20d5c54080e500f60e2463583371cf20d521abc0831df503060018345000e2fc4070810316b604cc0828baf033e010c02c80fb03fa183c32380c1023e31b422a8ee718e20d1e0a88f4c83fb009c01a8e2281830e1407d8059000604145d7810316b6001c5f88029068a02dc4f980e10266067c00f80270c62191c08e811f059211540fe83611afa0f8c6838ef701ca2a0205bc175006203840998f04800f000c00f814d000e31bc05b8f0b1dd627cc060834586e60de416acc6b01bb111463840c1820a2ebc0818b5b01ce2a040d580810062033c021805901ba31b41f28efb018218d4639861d026e110c63840dd820a2ebc0818b5b035600c4021805901f600a406e8c71026e183c3188647051f387c08f83e308aa0d8206ec10316b604145d786b318ea0f9c060844318e503061da8e88816f01cc0018099829a071a003c003029a040c5ad801f002e103407a8f4318e201ec635813706d20e3c1c08c7718da116c19b80990d6a001a04cc00302062d6c07d80270d7a191c1ab81210592074a003c0270dc20d12001c05901f6008400f801715ee00cc04c8c77016e0a3c638837d0182041c5d780dd05aa051c0018c6f01ea3d0c03d8c6b070231b40238d9b1da20ebc0bd8f2c80070b5406e80c1020e2ebc04c8c77051e31c41be80b715ee00cc02c8021004e000c7a5817b02fe01cc4f98c731e763a0c7a283af150231ac02083468007030416a814701ba026463b828f18e20df405b8af700b203ec010801f002e3b4408780470082000c003864118da2a0431586b901ce01ec1bf8c6b1e463cfa16ac28f18e22fc47ab8af70182041c5d78bf102e60374060809918ee0a3c638837d016e2bdc02c80fb003e005c0148ed1008e01046368a8107020fec075807b1c6e3a1c1b0412381c2034c06c8c6f15023ae44f940dd81ba31b406780c1013231dc1478c7106fa02dc57b80fb003e005c091807b1e9605240a38c6317e2179407080d301b209bc6378a8113e6115c75c8c748247048c3288c6e824701dc06e8c6d0182041c5d7809918ee0a3c638837d016e2bdc02c8021004e0e1c6358337024627cc77486bd06b60d5c28e81d318a60b2416a8c630bca1b8a1adc02115ee02dc1478c71013231dc1be80c1020e2ebc06e8c6d066e048c4f980cf08ae31d475c8a8101a6199a091c0cf01a238ec540863b018e1af41f183fd06a6115c63a40dd819e030401080dd02463c2c1c0835b18de031c23440dd851e31c401480dd17e2142c0698c6f15020e041fd836081bb00a406080dd18ea033c1478c71028e)))) (q (q (ReplayFast.packedGroup 6 0xf8c1b141df83be0f9e2018b6e86b315f42b441df86860f145b98369067639cc20689b7009e00fc0ef83e707f20fdc1fd83f10ad22dd451e807f08460d645bb837d16e2111c559841f08250d6611283590a890f9e1a183691a120cec73983bb06b22ddc1be83e686b308942918569044307340f041df86d20cec739840d00460d646d18d0903be08f413680f704423c242418b7106fa0d0c5bb83bb0a4615a20efc03f06d234240ee81df1ca208942fa435980fa10344db805b00ae0f8c1fc83f707f60fc42b48b75147a024c59881af017a18d431f83591c7638c45598183089a2dca22bc1af0179107e0ca805b00ae091411c8e0106a50d3e21f8b7306763c045ba8369069d104e027805b00ae0f8c1fc83fb07e215a451e81cd00fe0d4c31d8631017e02f413881af04860be4598440d86760da42018b6f07920d2a201c37907cf11145b84359875e0d0a1a9c1951c76043c59880fb012600b21a7c42f068b03d42778b4286870da416ac33b069509fe07b842e84f3061c0c78ab316e6110c5b88375089a2daa137c591073608b62bc856883e7114c6d984708387051c69e41b585760b443d38d2482cb15e41cd8d71024709fc0748090822b0e041b1410d9dee040466c40dd80e63972060c58104f1004600883d6815b02b40da40b789be1272056c6610e4d017e012802902d2128202cc0ed00ab021c67140118afa338c1ec40078b1a14a2001c14905a6049a000c00718e2000422a8003001b01e472f4007800201540068b5b02062bdc001807500b203ec003810f0c861a8c79c82c905c6318c16f8e7b0bbe0b0c63b8225186d001e0068b5b02062bdc083805f175d000602a800d16b6040c57b800301f600046368011015a31dc112822b000e30dc6318c710586044432286c70bc611fa056c00d16b602b4638810315ee0004636801100aa041c5d780fb016e017c13740b7815a177c63840ad8002001c6364011801a2d6c001807500f2004463b837d1eba31c2008c029001a2d6c1a28c6f00ae01540818af7020e2ebc001807100b203ec010821f044a08ac6298c3718c60b0c0038c7102221904315866f1c2a3b7c1228e2b1ea20dd44f98c6b079202b2003c00d16b6000c03a80791eb90006000836f06d60b52000c055001a2d6c0818af7020e2ebc0018071004200046298219000e05cc0bf817b17e231cc4f98f47038631ac7b28c6e800f00345ad810315ee000c0008c53043a318c10c8c370586087c63b8055020e2ebc02c8ee50c76190432286bd0cde1b1c0038c75016e0d641a98011066e076c635853308fe037205bc00300e200841f183e91e61001e0068b5b02062bdc0198059008e0154001800118a6086461b821d18c6041c5d78ee50c82187c09180c08003011c02a800d16b6040c57b8033000601c402c80fb0042001c54080c7018a0f8c13880b718c604541fe8c6f02ca000461b822518ee14741ac86bf0d8a1af431e86730d1e183c08681f305b6107c29d4001800e2a040238165000601c401080c7022a0ff463780b718c60f8c02a800d16b6040c57b805901f60b0c08686410ca200020b2c00d16b6040c57b8107175e05ec74189f2822b02dc6318055001a2d6c0818af7000603ec08a8225186e0b0c0888003022a001c54080710042031c062859f07c60d3403c80290c761af41a9833718d60d2c145839b1cea101208ac0b7000e2a0400180710042031c062859f07c6079463b822d0a3a0d6435f863d022a00345ad810315ee041c5d7817b02ca27ca08ac055001a2d6c0818af701f6043a05bc007150200840018071018a09c406383e300b2088c1158c3718ee072433e4007801a2d6c0818af7020e2ebc08a83e3000e017e0b980c0800f00345ad8107175e011c02a810315ee00cc0018059016e2fc479480d30c3a017c31486350d62001a08ac00d16b6011c02a810315ee00cc02c811500220d4c35e860f01a6030208ac04700aa00345ad810315ee00cc0838baf000601c402c8021069e0d641a9851d066e31dc6358225045630dc63183430c3e186c32086711dca04540bd89f28687000c038802101ae03441a1434f801a2d6c0838baf0106011c02a810315ee00cc001807100b203ec01086bf0d7a1834307833701ae0344635834398de3c4c4f94055801a2d6c0818af7020e2ebc001807500e201e402c802100b6015409e813b18e2318c10e834f044608ac6298c6d186e31dc28e81c9090a11542338c7506862a040d7808307d202f431c83588687031c06283e304e219f2006c00d08aa000c03c8075068612146384343801a11540018079005211d422d845918da31d41b083f71b7235fa146c07f05190a3e06889f2851b034404f41fd84aa15a20e9c641022105960018071004205fc6718f4118e504561618e1501c30914671400d801a03065f880b79b72000a006c0430232000c038805901f60084099800d175e041457b8033016e31bc07083450c3e183c32686bd0e0a048477f8f2918ea2a046cc828d018e3b746298d7d07c631b411581fd06b102de0068baf020a2bdc09980fb0042346c6a58e051d850036099804301f6067c76186490c9a18f436080b71502030408a8c6f03a6015c14783e307fa0fec1a18c7518da31ac1a98165001a1224639428f81b20a3c4f943579c9602aa1a1c3fd08ba31d2147c00300e2) (q (ReplayFast.packedGroup 6 0x2fe11280be853f0e3c20f428d844a07820a2c1451e2109e61158958847f081470a421981ae38820ecc0e31c39075e2f78d0c810b021477741d384323a3a0e2c37f1b45044e0d281a71525043e1538dea81ff135c1f540e982c2123a070c0f1016102fe1c58546813f1c6c274409d81d60ff46bd407d8abe102a02ec57b0b75015e077805480a703a46cc401380fa2dac1b58b6d009e0dd45b8837716ee0dcc5b7805706d2027402989b700262acc01d844302a22dcc24283b7013e2d6c070807b00ba087c1f183fb16aa28f4139807f051a18cc05f40e180fa2dac1b58b6d06ea2dc41b4801315660544242846516ea110c5b98373068a2dba02ec04f00f610d476d853f1af1004e04e807d16d60dac5b6837516e20ddc5bb837316de016c02b836900ba00f411280e10cca004c2428cef08ca03d40758b75168628f40d481c48027027403e8b6b06ea2dc402d805702aa2d0c00981c481c3014c4db809d00b6015c313863d01c2043c1228e3c802701f45b5837516e205545a1848300de014c0098b3106d62db41b98b6f06d20eb45ba83f7080210bc76d84bb09c9038603e8b6b06ee2ddc74a805d80a626dc04e807d16d60dd45b8837716ee0dcc5b7836916a2017403a815716ca0b0c0518b5b049237fc71f40a38b6a152a02ec07d16d60dd45b8836b16da0ddc5bb837316de0da4242805d16b6027e755835f083d017602989b7013a01f45b5837516e20ddc5bb805b00ae017412481d91bfe38fc1a082c301462d943168e490cf616841504053813a004c598807d16d60dd45b8836b16da0ddc5bb837316de016c02e83690072021c078809f1a1e33bc112822b043e08a45a88b6516aa07240298ab301fe190433780e11d09014e0788087020a38d46718d6103be014a07fc2c30225027e03e8b6b06e62dbc1ba8b7106ee2ddc0ab8155013e3aac199409f80fa2dac1b98b6f00262cc40408b7306ea2dc40aa8b4306d62db41fb83c6813b004c598807d16d60dd45b8837316de02740a8815515662d0c13c818b136e02045b9409d813a004c598807d16d60dd45b8836b16da0ddc5bb837316de0da424280ff06be074c04f89b683a738d4211854081ff0da403e8b6b06e62dbc1bb8b7706d62db41ba8b71013a343c0098b311d5610bc21a8d610b5203fc4db803900a63bb46ca40ff813a027e13c81c71685014e0438ce3077e014a04ec07d16d60dcc5b780f501e22d0c13c89b6810303c41e68e3480a71a1c0b8405182aa3a2a009c36900fa2dac1b58b6d06ea2dc40098ab302a2343c5ba84430101004e00980ff02b601f45b5837316de016c02b80f501e203ac5a189b71aae28f40d08e6f0cca0712009c07d16d60dcc5b7805706d2004c5a180510c761904318862b00a610bc1d78f510a0e26dc1e68b7280a701f45b5836b16da0dcc5b7805707f602740418a3c80a3004c7338b42802701f45b5836b16da0dcc5b78369053e2dcc0098a3d07f608fc2178641079a26dc0bd8050802701f45b5837516e20dac5b6804f06ee2ddc1b98b6f00ae0da4041801303ae26dc0bd80510c761904318862b013a027c1d7842e80a303fc02d810e802703fc03e8b6b06d62db41bb8b7700b60894115821f04522d445b28b5516b60b0c0e481d30106014c02886790c6e004c19a8402853f01f45b5837516e2055407f836b16da013c1bb8b7706e62dbc02d805700ba0da40bf810f0c761904318868d0c5608fc51e8083013a3c1c7558435136e2d6c2d08eeb043e2d54139829e847f18ac346807d16d60dac5b6837716ee0dcc5b7805700ba0da41fd8eab085e10d45ad83af0b423d444db8ec904e20a7a03ec07d16da0db45b7823f01ea0dbc5b882d582aa071a11fc07d16da0dbc5b8843f16e6141c5a141ef9b4215020efc55d0aca09a203ec3e70676077c5bb837d16e23c045ba807d078a02062768b7280fb01f4598836907ce077c5bb837d16e207bc4db808100b6015c1a78447013a2acc31a863f1c7507be1e482d483bf0da419d83e71ce60fe40ef89b701e23bf478941df86d20cec1f38e7307f201f459881df16a2015c02e808106860ebc1e28b730306027c31486250cee18c404e8d090a36149c5aa81c903de09c47558b5b080628f4113c0eb012102761f183f707f62dd422b8a3c80fb01f42288ab2812b0254049856880fb08fc5bb837d16e201f421f8b7280fb104c4db823f16ee0df45b8835307ce077c5a8804f007e016c02b805d06d206541f88b4302aa027433a82d5075e01f4314863f021e044c00782c316ca089c67f8b5b16aa09240ec85351c7207bc51e82711b3101f6146809f147a01f478f409d80b6015c1b486270c7a043c0898009058602745b28249044e2d6a1f8c23f16ee0df45b8833b07ce3c041e3c4ef16e90eb60d48a3d07f635ea1a9c33b07ce3c045ba80f5168610fc2778b72847f042c1d683e70676013c01f836907f20d4c7398569012600b411f816881ef03dc11485b505690eee07a8436875b0f9c19d836907760fc404a8da3069e0eb424c81f286a70da419d83e707f2104c4db81df16a200fc0138343075e0f145b9835307760f1c2b443f98a460fe41b14353832a013c02d805706a61904315828d014628f412480eb07f63b5c5ad441f8b6a24f2209c3e7010e10360788f128807015c02e836904e6020c0f780bf0a36) (ReplayFast.packedGroup 6 0x103a35fc2b916dd19ce08d81b48ba317442f542ef846a0bba19ec52d0a560cf420f427785d607ac66d82768cd308ac17340a99dfa02a22b9c7211bb115c654681a516c915ae25c85751b3908fe18f890083930724334823e8927011435f4417882e37ba0e0c4d103810e4e2898571072635da0e0c163072e0e840e086ab0dda35f220bc5c7092507060e080b90b160e5c11a85ef0a261a0c36886730ae6374c13e80ff0ad6081c20b8ec08743058c1cb8cdd0cb60e846678d7d8926171c56845c185f2170228fc5850a3d15ce2898572821f15ec08742f182ba0bc26bdc3bd0b6d09fe2db827f0b7135e63418d108e2713444a144058b2210122b9c5730e2535be23c84609abf31cc54c827318b93546635835f1b52381c09283a28ce708d43394d4d8da203fa6a5c5470b7d077e2bd81df0b79350619088b89a7b1a9441346a782361a9a69bc5971d3116c62d885689a5b039c06249738a6e14c44b9436587060d9248dc3a509c2127248cc91b0c0a2462378c2ad0dc11b2e0aa807b07060e3420346c99caa10fc1f046c38046009c0b843ef8da20fba35fc2051a6d19de32586771cad196612d80568cab0534674454f93aa065456a448f873e1afa1dcc39b08460f5a1cac02100de045a1a2c39502c212d41a286c90d96090432c848f09f606721a2c39502c212d41a2848f0de21964698819d0d86143c2a783b8868b058425a84fb09ee06741dc86550a9e10cc36142ab85560d12313c1870c4d020e06a80828d7b15e435e4cd985463362694cdd71a4d3496038854a87730e5425383b88d2715cc6f981d50d25346e2bc85b89a1b35bc6168ae3032a27825b4c2bb16d20baa685c563093934261c6842e8d4b06fc0ae84d103ae1a9466e45578dd61bc43858d310aae0bc2328c2350ca20baa5bbc57716ed341e2c785189a0b02e42688a6e8137026c44c455b80de10ba1c9c3930ab5340630a827c85d70aec1754cff847207e2677cccf074233ba67bc57b0b263ab267ac591081133ce2c88de299df37c424946798aea19e2469c56307bd0b1e15d82db03aa0fec17f82c70d51107620e88d298db218408d8954910b15ec63647d599de221418087d499df0bfc18287e498db0ab413381df18d9336611b826898db09a471685189137226c0b087d48aab05842aa4c6b86be11ca629c259066530de11b82929807157c2b185b88f4f0c04454425980e201bc173424f849e09642b445e78a5e179a140c28106650d7629e858d06ba14a236ec2db1bf1199e36e86c08c930aec17941658b2205922f6c2bb0bda058c32486670f4d2ece2bd85b896df2dbc6924b77860e37545b7cd290be11a4611c828c858f1a4416346bf8af200fc01c86bd0d7d0fb605c83ec96db01bc15a415382a6071a5b5c03f00720f7a1a2c22303be0d125b4c1eb0d521a5c1664b49804e05a2152c2a512e92d1635782f28c23333c3088ded1a4926d629b897d83ae35046b14975871e10ba4b8c60312f9205e2c885bc8f4f3aec1794725843e07fa324c2bb02c61922382c2ad1acd1bde0438f3a8dcb0aa439246e3812a05a2339c3970ce511762b2826c87530ea422e849c8dc315ec13646dd8ac61b7236fc4df0e311b7626f84a2816f02dc2b186c08dab164c67b40a180fe034405044578b26115a0b2c1651acd1b1e27087288d8b057470846c189be17e235fc06d007e00e40338edb1c25190e2bc84230c851af6211839b07b51ae60c989ba8d6b039c04846b3839609aa358c17317651a3e77e80ae8d1b28241248c488d0f058c0ae88168c3b0dec30e467d82f6277a33cc3930dc919d60d58aa68ce7162c3724671809a013c296464d8ace09aa0f6c1ed0cf219322e5c1eb0ded14862bf85370b961482337c1731779199e354855589221554385466582c2218a329c5950a55194666d8dd28c9317bc37586f10e1634c42ab82f28c8f30c453881b1169d19160ae8163102900a6012802902d1190e1cd83dc8c8315e467a4639962228240c38c0a8c6f29940d88b448c672d240d88a6a8c57298c5a181b11819000e08380028c4f064c0ca8c0a8c4b29b45a581b11859188e3118b75035228f2311c1a7034a2a6a089c11318062d040d88a608227044c5b481a9147518861658be28c3f2ab457181b11449186e4f08989036226d230cc1a9147118362e082fa8beb25ec2ecc9710a6625d22e4c53912ed0f4e57e8bb502f627e21e0c3c107a615a22cfcbbd180205d4500453b9dfa02aa29ac0ef016114962928535031614ea2ccca99181606945b94545833e2fda29dc53502fe2e3a29acabf02f22b4a292cbf715fa05cc5da452381e2015228ec087015d146615684fd8af616f2244c6830d3111fe04782fa88d30aec0b184390b920bb222ec3ab00590ea61d4849c88b715ec11d8268880307ac6af840088b307ac69685331ac5115e11b857b0ad1107e1c28360815b162426d80b9015a17aa209c023004e05aa201c09b06162792200c5311ac50fee15c82ff1d210fe635586a91aa21a4428c85e1058d0fc60a186e287d703c472c40a38452028a1f3c36b1b3504360d5810c8107020c77c43c7872239821d6c5d91d190e2e2588de086ff16545d141c38096070a1a9c21f0a49035e06b8ef280bf0ea402f434f877e3c0a1a2c57b1d690d0e09c8e688683083c742433b89a2373219ac60712f9))) (q (ReplayFast.packedGroup 6 0x12bc4984019803212e4256881280cf103469d8452807f041c379403d806600c44cc403b8afa08f4052826a8073099c110826c805f00540258d4e80331ffc258892c802f26cc0d28986802b05c400a80671bc603f4064801700d201ac036831f05ce00bc00c878f0f5e1d0c6d980b90a72152c54a40198c0e0062017c03b0033005c3d6879d0ade00bc07e8de30eba00643c4817100ce00e401f806d086a0f64252831b19ce1dfa00cc01901fa005c3c686070f1d006600b80191bc61d7401dcde30c0e1d8200cc06700da005c07e83af086200546f180c9005e00ec01e8019067229e451682c505862a5c1928a90867302e419c86070e850ce605c80170e79006600b8415003202e439e4019802e10543d68575005e17a42c5801500ce378c07e80c9007e00643bf82b9060608d43838b6f0d560ec44c1867883ab159c1ed40fd9bd62474017801701fa075418f831b0e7a1dbc3bf8dc9060635043638798859f10e42f641d58c0e03f20e8c6070c0a09ea07ec0fd063e36ca07ec7431bc61d8401782850f260c7c18d87730f020adc2ed811b059e1a5466786c71bde1e6a03fc2c317b1006e21c8490802f005c00cc31b02e1005e6f58019002e0c7c3d24017803200bc00b82fd0eda006c6f187a30eb21df424782eb0e561e1c69887230ad5006e3b687a3056e1df43cb8d410e750066017801705fa006403f80fd063e006c3b940fd803201fc01780171bd61e1407e831482e337ac48e40fd846a37ac3db856f05fa00e401e857b055a1cd413586bf1bd61edc25284b910461e2a03fcdeb1bc61d9418f8754803300bc00b82fd1bd6378c034803b0072006401e803f00d601b416482b703f201fc3b287610eae1d7c2b782db01fa1a4c3a3857b055a354c1358547045e0dfc6d38d0f1be22dba07ecdeb1bc61d9429785330ca61d6a03fc2c9005e005c17e8deb00fe1ecc3d7801b80360c5203fcdeb123a173c16d82c91bc600642c7807f0f020bac5b486ab058e1ea4368874f1746369c28c834d097e10441fb87430f1e162c1f6407f85b601ac6f18019059207e415b856f003601fc0ea86930a5e14cc1fc865305d6246203fc56f0b9e0b6c0358de300320b240fc82b7007600fc3a4845916160bac35f874b0d52129432986bb0bce114a00dc56f0b1e378c03380390032006c01e803f00d601b42bd8519055a10446a9826b0a8e08bc2b38ba31b4e0fdc1b086c11db612942f886bf0e3e1ce43bc8d4d0ef500be3b48766802f00e401e87011bd6378c0348017003201ac01787b30ece1d343d7831f061a07e417387710f3e07540938c32805f1da401c803d0e02378c0348017003201ac03f831f03f20b9c18d802f024e1df43c087490ed60c340ea8c3280ff00e401e87011bd61d4c03f83171bd600e401e87010ea61edc186803b002e005401f87350f4a07542018ae90f1623fc0b8407f9bd61edc186806900ce00f4035806d0eee0b9c16d8c4103aa1b62017cde3003200e401e8701063e01a400b812700d607e401786050ee500be00a8de300ce031416d85cf005e1d3c3a38737060615c462b8a8d1bae09cc1978c62805f0ae42f7803b007200bc01e803f05fe0fec61989ff19122c0c4c28c57151a2d9435481d104921c2c022807f01fa318c19c860b065e18ec1a18bfc8ed318143b44df9863e0b9a6f9c18702e6270213bc23504ed2c2e6f1823504661d1a2f2c5e519220b145854d7b858a0b0c4ff427f9af609fa2f2c2bf0bc9123e25d848e998f178c2f08cc68a731e8c29c87ac9b13010c6c44df1894a114a6f6c35f0a8d378e6f18deb8bfe17f43d74de386421edc19086050f6530f61258c3c9bc32b7c4ee817b173137760d781ab1699376653781ad1469375e01d803d15aa37465ed82c517f937362668e9a8cfb2b8433e8b9a9b87268c56b817515852c1609f8b049b671dcc3b482db0f5d347e2bb8d1e853b09cc14e4da980e201d475e8ce286cf1ca46d383669b4709446d545e585862c521f8c5e507e107b60f6811c9b3b16942f0827a9b37231c46e8307110136560a681f09afb051c6fd4d7782a23c3a6a3c4ab0952129c40047fd879a0382259c81509661ff2497c4b5096e24ba3e6c0ed02a51a1e14180528ccb1a1c33287cc9a83058c26384a91b85347e1198b6e99bb336c47888d106121faa66dccdb061e0c044924cdb90560c0c3fd4cb984e20ba41914b6b80e610a4055497b83c209aa4b8c21f03f525a60a381c692930e3421a491d8f6618143db48ff89761c6c1cf857907ae0f7c2158054917322e4287850d197117662ec827b0c0e25cc4bb45d98c0a18242ec48b99852142461147218ac215942dc469d8e420cd619a89710d391c862ff860104f51a76304897e866b0cd44c0416f871a05ba03ec55d00f919ae1d287208c7b166c1cd840e85c3164402780490736347a0edc5950ce1044610e81f8801f04ec170869d0c7a19ac088800f03b511ce025804f08e521ae05580b10af63bf2081c1031bb90d6e027835a9047159c2b08b6a84f709ec48e897b06360cd213dc97b04f60cd213ecd21091209f2353c2bb0d4d185e1098d4684f7350413d89690d8e2524435831f11fe1a94411427b84f625ec18d891d10460c240b0827b09560c7c19088ff10d622e417584c70c2d09ee19a897a84eb09ec2a9827484ef161413b47218b36) (q (ReplayFast.packedGroup 6 0x94c13047a9888a0f623d2c17b13b51e8e2be83dc8f3f062c0c789b08f3b061c0c589908f3706544e9459d832a278a149c59d052507f613181fc8c9b157c32645538aa628b23ccc82f060620c219fc33f00591dde3bb8acf15aa0afc56b407f95a601fc5f745e58bca31323cbcaf918ca0b0c61c45c992e617244b74793808e01140208a7e806f00cc01b803113491d0e02387428f0b033c3c280d08f1f119406e8cf08f1b084c1068ae68ed71dac556813515a9107620c841c8f170e442a581ef00ea0e0a0e4c2cb0391141601980350062266a277c505198613bc660450589f2141466447478e8e2c021c1c3831a1d1e26232852c8ebb1d7453447878426081c5f2478587fa10d23b8c0430ee11e0652a81a516651dfe0d48a3283b3037c0ec474b8e960762099c13902651d36106821317b51d2e071874c845308a43a5477d95ba110c611437186e231ec1b58c7c86e30ddc1b88c788ef7083c10b8c3e8ee301140208a368437010c3b8404d809a086c03d477985862cea3bbcdd105820b0c5ee477385820b0c5a845d189f617423b3c6070c1222f23a7c7670e9d1dc60208a348edf0504582476d850a0cd23b2c6070ec91dae09d813902622d023b4c9db0b46278a3b3c7670342067c5104767955a06ac51247658c1221ba3b0c5a316c51d4e4fe85a313e903463a98a5f01a2274a3afcb9f0b462e5a3aecb47036230923adc1a5034e2a22099c13f02662ac210cc0d31515076610c81d915051d665f985a317f51d5e58085a315f11d5652f8b3f03622fe23a9c0d901a626321f6c5db07d91d3e5118abb034a2aaa3a6c0d514d11d2e2a481db00f51d260d28b348e8f037c55c8aef16322c7c099820d06711d0e0208a408e7b035406d89888e7706a40d28b888e7306a40d28ab68e6f169c50c473583a2240a19ac5a106691cae2d38b22877315e41dc4713898e1c4a105c9dd03022e62104c209041608541038c5884170824628820b18d1082610482170426315219ac6010669187610b861c8513083c1444727843607e238fc47908051be635f818d0df11c2e5318b9303562d0a380c17d0302266235fcd571b85002e139800a8cd71bcc35f819f0346292231dc63b0cd51bce37986bf1bb11bce5268b2b03622e7236cc98d144e05ec52746cf88e62a044c6824d14e51ade4f88af502f62eb22a9cb1b162e154c57940d78492035a253c4a71bcd0f96329891886a307ac26c835107c918be302882887df1fbc2fe87f087cb02e42c58d2104fa1a642ac83ee85070a0c38a4141827a05040a18ad486ab0084062433781e20e1c79340d786d60cdc1f280d706aa1adc31746cb9b0a0b6c13d46bf8342377235dc07516d91a4e5278b8f034a2cb233cc0270042090a33bc1191ad6067c0d28a588cd72e742878bce8c7713dc27d8b968c6b1994425460b82f205cc59342b785720ada007c20f0586003a2f6c5ed143a26bc0bf89cc8bdb17b45e98195159517b60bd8183164d0bc60ae84d11c21066e0df815d03360bc22f5c4d1037e1b122c1c2330c9111a623485828bcf064c0c68ae28ba73a8c2e98247049a27ea2e9cc3d13d91746287850d197517165058b13030e30322c4c07300f20ad22c3c5870b4e16945e845879762168c5dc4583988a0924502457f8492281a239c47314ea09244c745738b4a3202265c4cb09a6133426389568997132c43184c110b5132e26584c510ad15c601b80350062279a2b7c56f194213ec603456f89ee143c60644c9926e132205dc161017515ae012802b0485133e26784c509a6213a2a9c36b02e1153659c81a514b50ade15b888c85170a2c43c85688a7f02e40db44ad96260b0c62543a380ee36ba1abc60512c1095611b8cfe83eb03c412a8efd06ad03a625580e883db157c2b183c31dfa3cea05dc125098a3692005c2070cee18d405d8009001607b2092c4c50e4e17fc2fe854d124204944bb853f095a07d42f585c512061ab44378def074515362ff85fd095a0c5c48141f58b12161c0fa44ad898a1c9c2ff85fd0d5a17542f585530b1212b445e453f898a1c9c2ff85fd0d5a174c2f585530b1222f418e8903095b209c179831912410bce15d816105e50e8e18e88bc83ef359c25e41f592be22f448181f7129904962c185d0802b37dc689821f03ea0d7c2cb8671095a11b4635812502960e8c00a840e8a7314e460e8185180914e60bc8177193514ce08b802703b9130e0188035006e00cc576899b07a22baa245c54d091512be043816882df164428c4015802a05ba1adc01506b512b600a8d50892700543654491802a33ca1d4c0150751070e00a81c2891f005436743a3802a0e8a1cec015073900b600a802c80f7005403d44738496091c4c544698496091c4f4445b84da08f411d816888b300541c68d32882b0c3c2b9406982aa01a214ec0d50539104618186be881b00d4249433d895624ba102c5630679072610281c8880713546e2440189c219aa1fdc4df08e50fe6156831308b50fb62f7846887cf025467e43438afe1002051c38f01450ce601b83e685df0c4418687ea858b0574177422d8342291a110c2210f6a18143dc42218bfa17fc3d84171840e364414e40fd8a0e140c61240c988ce3702063c53f1ab101b643c80cb018e10d4217808f0b2608b2035c4cf0986218a034cd190909006600c882712da) (ReplayFast.packedGroup 6 0x369c2d083c70eb2188435b818b0a6e13ba31ec63d0e2202aa3a5c49d02d91cf621080688abb188435b817f0b0d01a605180690bf21114220855c8c3b1e6c2d2859d8f3e30bc2ce8ae480d31cac051872900d1102601b861c80d3110403443e98c0e1d942e4864680d30fa403480a3050615143a3876487d30cbc03443a3986229c41f48c1e80d3028c6d385a1078e01a42d083a308121512380c6190b4a191e3808646802f061c00b46198c321d52068c73d01a118663ad861916c11d1e68687470c4a069c3f147478e8e06a40d3818b14411d1e30d81950c3d1be640c817502e626822f2c3eb0b4e04321f5c3eb158a216c5cb43eb87d6216c0ba89a887d71e9456e40a38892028c1f585e5092e037471a8055078613942cd86f88bcb0fac05185a10bca0d0c3a3838d1cb6166c27086f90a451d1e2f2834301ba0fac05180550afa11141eb46f98afa340c0b645e58146037471a83eb8b421e2c05183eb09c2361a1f5c0dd014601a42d084e51292125c1f58544881310243ac45a38efa2d72204c737030e18821f5c627064e1cdc3ac818f0d6d0f3e2d185a718ed0e0e303874486b3065c0c8817f17250d1e0e781f886870e7c6dd42618afa20ba127c83f105a0c1c41b410d8ffe3332051c4490eae03741a3871b09ca0e6c2cd85a106b20e343c784850296028c75883cf02120faa051c359071a12140ab83470e3613942d0878f00d2003406e839b0b36043414a82b5049e15f46818de901460c7c19385691b421ae411782610bca181c1b2876706862082086c359071a12140ab814b025e0d1c38d84e507fa16843c78069001a0e6c2cd83e30f0a0c6c18f832106660c54129874b03f21e2c2a283af021a1d942d286f90e6a0f143a343598f523a0c3d48069068e1c6c272839b0b361684204838302ae0c6c190882306661aec12883588f531ea41a343eb87d63bf46d58239067d1e1639e878490a3061c16189bc8e131c2433e8179031e265a39ec0df0e79208e1cd859b062a15f4411882f84ae15a2411c57d0f461f9e21f83da8f9706540cb89c48f8705ec0bf817d1411106630484188ea7208c130474b8afa08e4135455d8aba234a0ecc1d90e951d2612a81d304d51afe35f875303421d223a9ca57033e290a39aca71173e06ac5a744b395022ebc0d58b5a845303bc11443658b421cd21a3c441068d0ad619082b4868f16841d184b301ba0d9425080690abe158c29d85450c4e0d1c3a943658a8a12cc034888d001a03742d083a30f823c5405580250046022c190831f09ca07e42cd840906ca1e2c32947bd950e2d7c0d58bb48db31b643de47c18fd61f9c60547618b4e1d823b4c17702e62c523afc8530c0621423a9c7530b461d7c3e089cf031e2f523afc7690ebe060c61747c182ea05e450f47538ea61f045e6818f138d1f060ba817914291d4e611876903061d7a39bc7530b4a1cda259c44909651df62d28b808e6b182439a475780ca018c24244b388820c9c259472b863e37021d1c38d07461212310c7570b4a1caa2b6c7c90c061f2a259c5a101ba1f0425984a100d20eac05586210a8b181c3048826896703742fb806906420c7c18d8dc10b421f0418a84b30efa1882259c4b30a8a15b23bec0ab04ca3bf235bc77d0d6d1e065ca87810342067c51f46d98db220bc56e473b84b614d22a2c5450b4e1cec611477d8b4e1df23e0c38d086d1b6636c87bc8efb168c64246b798fe169466046938d261adc0d0819f14711ade52f81ab167d15165af85451769188629286b70b4e188235bc5a70ef9188636c890915b90436099810d0ffe1adc3108d808df308b43a78195031605fc4dd46bf968e29a40d58b968adb1f0c2b686f88cfb1afc33e47bd979a2c840b98c228df31ef43e087cb19ce1efa36cc18b02f22b12086c7ff0db22cfc0868b8e845b1be433b822d1ad52426384882e91ff2c8450a817b17991d666138758911b0cf4259485797a6067c5c247a988821ea20c8c18b032205e456147f18f9218143e5473b979a067c5be47018e761c04525400b826a002a0eac56103a91fae3f587f1141205d45e14199830a06644dd47eb82ee06443f5479f8f3e2ca40c38a1e904712dc2e4479b8f36215c0c7818b133d1fce3f9888d15991ffe4118df302ea267a3a3c7ff0e8e22360c389ce90c72f1c58a817b14191df63be885b135205d4562485b82e6061c4e3477d972e276c0bd877c8f3b1e74517485793f2061c57e44b39a8e12ca427c4970979212e0be8b9a905f05fc5cb400b8596002a3a1c0430e851c060d38aa88df319dc59b46bf8e122b240ba89ac8d731be435f87010d722aea411cdf3157d20664e1818715811ffe0b98175134a269c4d0899f04260ce220cc419127e058448447f382e605d44d847f1831e05e44e247eb831a272a3f3c9df03022e6a3f1c9b9030e2ad23e3c8270fee0c0c3f347b793b6065461147b59352063c59047b3830e062c508479b97ee1e6c56945e58fc61fcc2f247b184a209742b445398a722f2229bc7c70a6e1f223d7c011015518e62af8dc688bb157422e46278c721ebc313899903322b8231cc639031a06240c889ac8c7318e40c5818f1345189e0cb862713bd1ebe4eb862715ad09862d082608ed71dac5ea817316511dae0c58179159904ce099876a8f5b2b944f1817b173d098640c8eb284a7))))) (q (q (q (ReplayFast.packedGroup 6 0x2b02337c66f160d19765c88c0102fe2b522facbef03162bd22a7c54f160e30040c38a008a9f153c0c5818f134117360c189d4810b16440428d710f3d1726478830b1145155e46e830b112d07265b98c8d18ba072462443058b9217d2120c301060a222200dc2b902c212c418484390b9a155c1208d930035155632e81d684831c5c120871d0bd210e42588554918f0c3c18488c691930c3c3c5c30911911be62be81fd07b5155e15c85ef0aad01762c6853d00ba0e0400345e78df2179a12dc86b0af6096c130878b0cd5022e0588ce30afe39fc1e0857901160f5a4c4c3b71839261e4c3817702fa2b924c3cacd03122e7a3b4cbc70ed2303a4c2cc23179a05d450a49838b260a9c27e42e185c23b2a256c4ad191d179e56a89d502f62e422e2c5e70b890e7e1cf8ed88bcf179c4f08189135d25ce6b08e350156022c25147e79d4215e43f3400b81aa002a39bc9fb032a320a2dbc55f0ac616da104c9ff160605ec5dd417182e20824621820d18d1084631082110e6d25be25089578abe158c1cf853a90872e4c0d68b428503298c0d78b928223044414041cd839a0a3241cc2ad176508564308843060620e2104c215041125266008ae105862f82018c0330062268a49ec22303b924de03b806f086924764d18d7b13c917462e889369213143448445d18ba2247249bc5d1185613dc6104917922e228c30288a0922f17fc2fe889e805b0424016412390f216cc2d6812285ff143448b424f85fe093a497c4231d6d24b663a8a9b04e6317a42bc36f10ad247628484f31849245e2798b9c921314245cb48d3808e010453348d18342067c51e47998a1e2f2a186c59105520acc6cc8ea685ff1e6417f830d109122e639c8a30912308ec378487f817e16fa43ec08700cd216e4eb81831725215e1be8c1e8aff03c442b80e0848f091c623857f18e1215e6d58e4a90ab17f42ff895e90a71fe43f482ff0fb11f563ea88910616232a3edc82b05de1f6a425c39f074a10b2417c30112151fd666d88d1061223c23f2cdbf0fca209418187f4904f03c471a48239c9a1282126c0731a49091e12389f7049a30ea125cc8b18b60b2c5b842478496091c4f540d39046037c0698a8490472fd406a8a6a843b08741a34821862221f23f0c307061a1f823b7c76f104d206672181168f4f1f7c3d388ae8b773a4c75b85ba8fc709245ee47b78fc622e23dac7b50f6d10a6215842900f5156e03b855a8f6f1edc27984fb18511ffe11c802c8fc7140c28384ff18411f2e08286e28f6b13b43da47b7998a143461647b589fe141c61547b389fe141c60447a98af634523d2cd8503a2247c45d886d0d4a252a3cfc085015e0384045840a8f3b12f421f86bc8f1f1f8c5a5478b84ae3abc1df85688f0b1e74536477f9c9616f23bec4b7095625aa3bdc77b15c627840bd8b9c8a9b13ec2a6477b8ef62b2c0ba89ae8ef7061c0b989cc8ef30b0c124887e8edb1db4302876f8bfe20aa3b6c8270bfa20a23b5c7551a9501b6075806c8ec3163c27e4675970a19d45e9433f8c9a09ac11e833e8eb32cbc52881a51721103e2c8840e81b303645fb80db13bd036606f80d913f11d561c8838d0b7d0f862bc83e0809f012402784068de72a9c0d08bd28cd7157c2b185bc8c5715e42de46258ac60eac3268d3b0b7918761de85bc87c30f842de45a380462d2210bc327042d153627b8c228a8b18943aa8b85034a2a9a210ca3504e62cf214ec29d0de615340d3877e802f05cc00b421788821082108c17b0b0d082610882170412306c61a45418ec2168a210c4210b420cd42a0878b1b4d10862a28421090218742d0876d1cb5151619485448c3b1adc28387588a8b112430e8544899f041c701406b80d6133c42a46238c4618aa00ac0151a6d04e609c876e853b056c335428982760a2207ec4ed01f9081e103829c8743135c1d0475f82623a020b8c2130ef5011602281708a63246429889168eb7180430389068eab069c0d48a468e9b068c0d48a588e27133c38942619dfa09823a5ccd709d11cf65f7813b15a51c4630087108e5703d421a47118c0e2302384c779155918f62be864d07bd09861308ce28ae7321c2b98cc28767181c300882a87630ec465f8a1d076632da107c74d17b2083c5f743b78f6618f21dace8306b10ec61da8a0f0762285a1dac3b5076e32c21acc70906b205e40c789cc86b32e740c189e083231c441ac819115c205dc56441918322061455d43598e220d640c4884a8e231c4456b819116211c461ac8c0b02e62f0a305c7110c162e740bf8ae28c17182c0c58aca8e232f4c593817318591c2650e8bd302ea30b2380c0570c4d19f638d842c8c7b269c0c78b1c8adb19f4384856d1376065455d456d830605fc4cc45378a6e1edc56e45378f6a061c0c58a1489df0984291443182fe1f2a1f4c3e910ae068c0d38b3687d32e6c5a581ad18590f1e0758d98874705740af891286cf0414701406988921cac0344283872224f2051c4a3097901a605187290e7a16840518da70a8201a414183e880d3028c034873d06ce369c2d083c71d061c021b3c441014613bc1c6836709de0e34051806901ba369c1908ecf0746166c31e43a389de0e34051806901ba168421883bf07460c6c3a543a38b42028c034873d1b4e15041908ecf0ebe15b429285a50ed60e8a277c73d0146) (q (ReplayFast.packedGroup 6 0x2c2053c3330bee03b46d58e0d05aa39fc477402d9b56022a00dc01b064a00b2052c7651e3500b600d83290036099417e811103ea025c0b6831f0bee0c8401684bd0a4a197429d80f1055e1b642d38d850d9623544718345119500b612b826502da029c73f852504c2392c3bf839b0db2169c3d2401b80361f3400d811103ea05b40c8831f0bee0c8425e819107aa0f342de83c30ad208743d087690ca6176200dc245022207d40b683331b723464076831f06420b544b48ecf003612f419e80ab02fe008c0fc81e1110a038c1dd80a480370ccc07681c700c607d4190896905aa17dc18f811102da006c01640a582da1ef405285490a36053c6df86cb0391038e0b6817f01c61e7a0a7c7670b4e357c09f8bcc814b331c35b827a805b029422983c1069208e4016413f82be0574464891281c705b4445821502fa058457682bf106d006e07681c702da25a40978ecf05aa34646dc8245094a0f441e683c31cfe130c37c81df04aa1dc42a58171027e053c271801b01c60d942a085870c0e057c636414f82da053c07186210a82161c0d5841902fa2a5a071cdbf0966038c670414f8eca1e92088c1f51b2a04446d483150666053c6fc4111822209940fa85f706423b3c0de8223089212f4763816d1b2a0cf4116801b0f6e0a1421642238ec203c429d41bd84ae39fc2248d951c961eda088cd951d8e07d40b683331b1e053c18f85f70642009c010825909f20b9c767811101562ecc10182230ca60ebc227844908a2271c238801b0d2608b43c0877d0ea61d9c29c8735053606f419c401b8eca006a0fac4e9133207d44e88e0c83eb266419484e90d3a359c2c8857b0b7a07d4442499993a60c544cc49d3933213a413282570d3a0b86170885d00460084248499989d205b44cc89d30322274425e49d38cde27466b3869c933313a40b68999032212f44e1c7050d39266619984e91b1e008434e885d9aea359c055401b803609ea42cc0390979211601381e104cd20ee4e1819080372164436883b108a006c42e4209933208224e7c4bd067a090427746bd8d7a1134321463d83c218f24e3c0a71c9a33c43d749c3931a12f20c5cb5f155e062c59f49c1864a189a4dfc3250d711e86115854b00ee0b9a0c2c38501e20e040c2825a870b16fc2de8385030b16341b1417f8f4205fc0c28197158126e62ef8c90936f08ec6d544fb89f61dea3f9c3270d71061e0c38de08f3317443fe87b486eb143c2868a1302ea1e62144cb8703162ae201bc0371ada3784103804506ea1a2c56c8bdf0d3e0a223d6c7f30f5926ae2df85b90b2210ba4d3c5e10b391e5e2c688210f2d26860378972920f245c18587a6920b14242878de0917f241c3028904818f031c0fc48218ac23552346c8850482245c3468c7280fb164403e85bc82f705ec45f88bc82f717fc30288c08017262c41089a702f626dc4c7800b13dd22fe2fe88be8e7b173410980d9105e0a8409a8e270d151ace2bd86b282831cf40a047978b7e15ec1f080bf04d51d263d387970a1e01fa27dc4fb09e63782359c6b30e92031e0638200933b143c2868173179525c60778970933326640c08193158126664d0817d138525c64c6853a8d67073c35945278a4e25c24cacb0313fe065464648c7964e064c50e488b8a2e2ef242dcc8d177a0604500482f969626e40ba8b3690432acc5788a2900162bda071c0d501c62a5a09dc13b104113e60a7866889eb327427a888a898707f426144f189f213c46f0450b8a160dcc1b68cac86ef0ddc5bc4821826a2aca3f5c8c7105e26621bcc37913a11f0612b82650ad113be50484ef17851e866468b0702fa2ef228bcb3714b22ed40058ba883331f043f5819910b510360c5818f13290df65368be9169630040058bf6806b00cc01a8ace827f04fc1be8cbd06ee32ba1bdc0470082267c5508a77153a1e845514187830e26ac0ba8ac6830f061c0b989c886f30de44ce817515790de60c38173137d05065f18bd900fe103209fc37906f504e609c8141027d09061208517104126be60489af178126f6015802706c601dc08b446988d231ba09fcbff027604fc56f437b86e60dec65a4341868229da1bec37506fa32ca021c043008228f2428c17310a126ce5e08a0702f62c3a4d8c37906e6325a4d7c175140d26a65028bbf02ea301a3f1c9d70fc62fc24d3cb3114a6002c5d349a5977e2c340bd8a04923b24741248ae8930f06044ed479f95321e7c5b94769930e1da24cfc04700822a3a4cdca2902e6294a27ac4f509e2301a4ccc8c711b9265e58782c3188d05fe6468bbb02fe2c0a46ccbc5162605ec505441d883a23624c6c0ef1b4639fa277c17b16210efe1df84ee827b04f4559498b95ee27cc0bd8bae807315f401c48ef8782114a452cefd00cd228e27f850713ba065456f4897964a30a40c38a1a911732842858c0c90ab181446d435790aa0d5c4b147a78f4e17f42ff88ec911312dc255896c90430c2441047a791e2181447745c98f4e0c3c18488a48483145c12088ce8a2f0c2c180830f11290bbe2e482ef061e222a007c517001d1e7e639800b18b91cde5848a03032a325238ec73715fd19be0578395016117d62fa8c668b9b1734337818f02f22702337cbb502ea27e22e6cb8f17ee060c4e9459f8b3e17340c78179138517362e68b908cbb1974337818b02f2) (ReplayFast.packedGroup 6 0x3e60a0850d029d038e0048333062a15ec12f871b04ae03ac1918e2f048a1684275803903b203e4233846b05ae04e422587931c361d240ac80e319c21e4c285899d0aa503e61998009062a15ec38d825701d613ac22085bf0646050c238802b0a4e0b62023c57b00521e8c1108047020e3bc40b48db10046024c03c897a808f03e429b82450f36153c10985a101a20a84345857b026600ec0f9846509021d0c03d80470a0a09ac002856506e60db42dd83b71821011e112859d06961022002c2a119c21a2c3368047008200144cf83411455056610782130f1a08340b98ba0829f1ac457d403b8906056201cc009007600e432a8ea519d2126c24b810502d2024c1998315029e1ea434e414f8ab61eda0a1c3150af604d61c2847080731a7401c814d1d160024335811f889e1282088c86f0bfa21c201cc69d06660c5401d80390012113c25083a5180619ac326855b1031038e3c38c1319c100ee071865519d2041401d40e38e36002201dc33300ea05a418a802303c200ea02ec1bf0e1500e6004869d014e02ac6ca833304ca095c07180eb01b2029c055803900ba16343738eaf09f903ae2c986e51dfa2dac3738eae8073029c05586e70071038e053871a81b301c403a8ebe81571c6c33740a7820a12ba01cc4eb1d8e00e4224847080733b1c4de8038808b02ac423401981e60262004c009008a006405340c98bee25c2053c16d00da0c9c197869d0bee20ea022c009064e0cbc0b68045001502864d7820b031a05dc4e440458012006407780451b52022e15a869c808b0024197801905460944767869d0bee1124763816d008a1edc052822d1c960cf2022ce7f09790066004816d00320114036c32f0fe5011600482b3055a36ac00b808a80330024193801880371af425e401980120acc04c82ad002e00b400c400980120c9400d40379ca224dc173400d801a256200dc0370012006c0b6832d0d7100de004832500120cb400d801982da002a00bc58f0b2213a2005c44f0331002600d80090016005c00c831502da0ccc10480f5049a084413d87d50bc2218a00cc009062a005c005800900360ccc00c80f5006e17dc315401780120c5400b4039864607ec16c4017802e002c0378117004e0024038853300360ccc07380390d3a0c7c19081f902da090425e833d000231246af8a0917861d9c4568249113500e607a844f08a20f6200bc009062a006c005806f002e045c013800900e214cc067816d066603d407385bf006e0c7c1908d9f089e11442248241067a31246528a091532327c2b88c7310b631740a182491362011201bc0f50b7e19ac073807100e613a42738ded19e9005e21585790cd60f8422683dc8017002c00b80370012006c194801982da273a005c009062a002c00b82d5003200dc004801b02da082418f832102da0904052898b136602842f186070ece0a6444f400b802e0b544b48d191b72006401b800900360c7c2c78d671a3615e42de8329064201b40b682090482262c4d985e3111213bc1de8e950ad208bc1a3800b0072236c45388c30d4a233201ccae90412247415b82c30336224a00cc01b001200dc274801705aa05b418a8241041226cc34e85e31ace006425e84ee802f002400b40378012026400bc3150665002600d816d0012005c25e833d006e00e42b683d301ea1d840534039806e01bc038801b002e0cf425e800902da3b1c08b80fb007203241948844819305b4199859f0b9a0c7c41782fd014a19dc05080eb0b4e261201cc06f048a16843b08d751d1603ac272859f045a115439e40378036005c19e84bd001205b401b856d07a6346401c8437014f23fc2d38dbf065213ba01cc56d0af6163c0718838806f006c00b833d097a00240b68ec701320c7c199859f0b9a0bf41908037014a08b405080cb0b4e0ff44c240378b3e173410983210bee036418f82450b421d8441c86b3054225d434483e307fa18c4116837d0a2e05d470f8990802f006c00b80370652002400b80390036029c01b82fd02da179c086831f014a02842d2824d0f5902866c286cb1b92238c4758d41119500e62158760806f01c42be83330c7203d442c83dc802f006c01c83290036029c01c857d075e0024122816d0bce043418f85f70642024401b80a5002e03240c385e304f614242d283eb0f5a33c41c781ee802f1d3c00b8d811ada06ac4dd80a10c5218b431f867b0ebe081c161837903a62e2a01bc0d102da179c086856d048a1d8435983bd078a0de41298111019204e401b411181a2179c086856d048a04cc2208037830e178c286803680730ccc6dc8038814f006c053807100de045c013844f08a218f2053cec70afa002400d816d01320c7c2fb8321014e113c0488449014a0406080822c814f3b1c122816d0b421d846b386b31a7e139422a844f0b3e1124053810189fe04044e4818f173104060bc818313b9029e417822d0e7a040428b4009803605b42748009014e12f42b68d190d3a15ec6ba89ab01c70ca405ec2670d2209b2004c4e9001235d434e4009803613a42738ec708aa0f8c122816d0132029c25e833d0b3e173406c882f0d3a0cd410981350b220a8427e868b0d120ff43258631045a047c0048101017a2962053c9c309d1006e00d8315014d02ae0b0885e814f006c08881f502da029c3e68191063e17dc12c8dab1cfe))) (q (ReplayFast.packedGroup 6 0x13ac2228470806316fc14681de805b10a4413400b864a0002002c001065a00040028cf9064a002a002c001005a0c7c12c8153001200144df402d8d3a0004196802d006200e418a800a807300c401683150d7100c60168001001200c46c7844f0942300c721864c806300b44df8000805b000467c8009000b125c19689c08003000418f800909c20c84002800f814a07443d286090ece0d9449086a5129900160078d19000a002400084e10b1e00c4076896f00fe1d84016403180120004002800f09be3464729803109c20ca401c87610482113c4d98509134900e604e8e8a8063016c0a684a11d1619aa007c001066617dc0048039001e1254018400f801200e400780050002138418f867d089e0102044c0cd072a032a020c3eb021a179c2d386cb0e36107201cc0050012003c00084df066617dc01c80410942255c06e87b68083212c3e0857e807315b422484a110961eda007c0010b1e0ccc0078bb30629003e000833300820c842c7831f000a002427084df071e003c24a803900ff0f34757400f871e003c2bf80f104b501063b083148073168469f85af0072113c068810d0bce15a41098139030e178c286803d1ada010403f827306f2087c1a3407f9b1611dc458403981ba1c6c684400f80be15b425083430cd6156c08b8027071e0d8421780711746151a002c009000213840028d19001e1cac01c84df00520d846be8e530caa36e42d18497063e0c840fc837f0a9201fc35b8621032e1d4c1e78ca280ff09ec6df8d85049626e413d8d850bc6092a007c0390012000426f802909c2001468c83611ca619546dc85a3063e163c190837f1a9621f42d18e8b1dc6156c2dc8641017a003a01cc329000b0ccc004849b000200142fb80318f820c52002c009093600c424b83150f46001400084e1063e00e475287b680731e6c2a785370b4e1b2c20e4031800a168c00484970936000427084df1ca224dc2168ce9062a1e6c190857d07be0e1c0e2854f063e36741bf85490b390016004849b0002163c18a87610f820012007c09504850016000800909c20c846c6858f062a15ec41c8005020a0f9a002c4df005213841c78361062a15ec068858f0b42125c24d879b0a9e01fc109800f073e0014222836f1146225a007c029071e156c7a68db080031a740078009000200e4076896905aa02240188e0d1e6600942bc8d67070a037e23884ea806300240008039001e022468c8db90061022607681c700c634641a784a10ffa34ec1e6857b0046008404484911d5d00fe48b891d0f4d00ee21889a303062b0a01cc03f0076000400780391b7209044c589170f4e078c48e409d8e36156a02dcd1900be010e38d8db0807f00ec13386f108ba073441c4001801e000401c80ed05aa016468c8db910fa00c602d84fc8003003c6dc803f0b46077400085bf01be002424b8241093600a40218e6507ba00c2021c00f1b7200fc2d181dd0002037c004849704820e7c018c68d0027245c28184688003003c028809d1a3236e40e180df0012125c01c803f0482265401484530696359c2758455092e114c1a58579008604ec018849b0b4211c41b1858d07ce02542b480270002090c143821304e2245c12384730bc603546fe861709fe004c1658c5c81bf00fc18a40d38b7a016e2df80478b1a151a01fc00f1b7200ec133857b1c82116a01dc329001f1a7401c8009007e125c01d8627062a00ec004803f092e003c321859100721e6c1d28047013a0fdc06882450b42153c10982a10d16192c34f857b0c4e0f9c22b8253000a03ec083832300b60b2416f82dd01a612d430285ff1269034e3c2878f1292069408e4005848a1b8c12981070a0a04cc002407f93120edc56d819513b1011e0b7800e807f1a7401c803b0d72002400783150b22168408685e7042615b435c83a509ba09142bd825308ae1b9c11c803f084a0ff41fb80d105421a2c34f8323059203ac242843f0eae052c084833e807f15ec40b403b8d3a003c2c8803b0846109c435403b801e164419984fd0629003e34e80390012034c24b800f0f360ccc27584550076027406885a1092e153c109849b062a115c122857b06460a84164868b0d3e192c01f813305be0b742f0859d0b520f9c12980fb02421e3c2068708807f153c0838ef107ce04e42d489a705bd00ee00480d30072003c1998497093613ac18a84571b1a011a007c69d01a60ccc0048497093613ac01c80f90a4609140788ceb104e15e419b85a1095e03ec00f803f1c5e00a422a803b08ae06141df8429064616a410182c900fe050406f80d514e228945308a6514ba178400741419c3604cc15080050d16305c32581210512393c1bb407f9c3604cc0c585f506e204846c4864f0d460b7c16e85e1043201fa07cc4af004e00fc24d802909d616fc18a845702861464191875506a60b62069c0d30d39038e3cb851881a71684199800900720c5412280d30ada04342f3849508ae084c19182c901c634fc06882a10d161a7c22080eb8bce04e40c385e305bd038e2b683eb08822412069c00901a6128433580f112ad034e0048333062a15ec12f871b04ae03ac19182c91c5e09142d084eb08aa00e4071833701e23abc69d8e1b12ea342403c836906ba0e04011817102720dec0fd80f919c23b0406980d514e20fc453040f981f2034c3d3850d00fd) (q (ReplayFast.packedGroup 6 0x8d4353400b8016009441840c7820e11b409440bb817625b201bc6b91e2a00da05fc7e10fa20c0c3e7405b82ba057c48840398072016c65440bd8c06204a05dc92112be240c6de88bc8163057c31a40ab9172187a054c0a90c6606a40d38a4481532a94615409f9086068c0d38b30813b23e446e82db1299025612e853481271c9c063408b89da1532041c55f04fd01fe380819080f312ac05d4073860e347a038c06300c2071a02ac5fd1019011e0328061086d010608384ae807f16ac2d8402b8af218742b44017917e17f42ff8902802715942b087ca801b0d946c240078c0a248a000c00106361a740158007001a004c4c684bb002d004e015800d09760102006c01300020c5c003800d1c1a02c429a8c52804b0c2c41f400d8026003403c80008027004c34e8025000e003401f809e804b001c39d800106260c5c18c869d000e02bc01180b100e207e40ee82590cde38340068e8301c201bc01081270e92056401280cf00e616fc02a80470d1d01567328e1b0ee204cc004817b00ba1afc3c0874f0a1e0dcc3d384210c1e0b0c3188bd71716020c52e402b80020c6c02a800d000e000401580ef136e0bea015c00d005627443a5402b80020c6c003800d00aa0004741802b00f308ec17d4067842e037202ac00106360004189800d000e3a0c015874b0d3a00fe2bc85910152359a015ce0d0cde02c405780e10db201bc0108009062e049c281822c803306fc0d940118b1e1dfa006c001000e003402c831301da26dc6dc80870022125c20981e1065e1c3a008c00106361a740008007001a016407689b70dee0fe418d826f09d2126c320858d00b20ab437b80ed010e006443f8010803307c40aa865510f90036000802d00020c6c0008007062e0bdc006802b055a006467683328057015c62980548033000417b8007010e0fe4156885d0af60ccc27482ab04b2256424d8db50b1a019c2df80bf0f5d001e003802d0001001e003801386360002003c013000e0004015803f00320534745807e807f01e4009802b0002001c6dc8d19065e00fc0e1807f90420bea01fc00700020c64448832f00fe0c5c73e8db903ba00fc004407f800e13a40208d67067a241c277403f9b6e334c704803e80f3001c27384eb074a047c00480070026000417d80070026000418b8891005636dc18c8e7d1b72382c19784eb03ba16442b08d65012200fe483803f096500ae00380130332113c35c401380020c4c18b831905ea0c94194832700260104227802a80bb1d6402e8a6103562d0202ec1a1033e28ea020c1f709d100ae24a800702f6002408685e70882061c09c85090bc60fac48b81bf052e00ac69f8d6d0172253c01ec5fd129900ae2f181bf007a14241f5810d042605ec6698d670b220ff421383f706ae35b4736852911a6215c13986a106f2046c0ff82011b0201d401381288027001c2b68ec70012004c274864308920cf411683fd0f6d004e00380090ada3b1c22484a1074a0eac0668100801f155c18783111101001e0008007005a003624b884f06360be413784e8800f0004003802c80170c3c188882c800f00340008891001e1954196832f06320c6c74f8907132a002c00385bf1d2a004c6528509193d001e74f82f91b72346432a80f503860104229800704de346c1a484eb0b1a0d8c238400788a605ec21783f7125e078c003802b03f6357c3d384ff132d010617c85a90b5e33ec2b483f309d1002e6dc8d1900a2394c232800b088a16fc28d8e95002631cc6248a091532326464f80d71935003e000800f005b0c6c34e400f801a189c7528cf9020a0ccc3db85ad0b660f9a006c2f70001002e028876a801304442ff860510e50016011801d004208f42484001801601040028009001e02ac00080190332110c006869d09c21c6c216802c801b002c00082b301320104004800f015600140cc8495001a3b1c38d832b0482066425280a10552017428489a880bb090407b81231d3a08bc02d805d10de213441e88470aea104202dc0390bc63242020c00f00160024000810519d23a9432a8d83093605a403a806f0116024c74e87b6807317842ef8c8a801f000415682a3001d00b60508d7f06ea24242848986801f002434e84e1063e003a006c44312de0662005c001065e0024000800500160034016800100120014005825d001a00e406481908073002400080050016003434e82ad005b1c6c29a400d80020024002800b00ae0ab424d869d0bee1ec2005c6b9092e189a002c3270003002400080050f9a00340058d8f19f21c6c05580d9004e113c0f08822801b00140008009001a00b412c80390e3602c201cc001005a0024020800509c20c8401c800d0016064403f8761001d0106016800d0012002c0c88323092a115c34e403980ee01e417340379336298a016c001001a0014192802d03221ff412084411afd00c659881a514a500b60068001064a06441698005063e1a74171857b005a16fc0ef84fd0b221634275828d00561dac09a402d85ca0b8c0788d3b1e1210941c6838101bd00360028009092e000401684df09c200c418f800d006e1eda018c31f0b1e09640068e3500aa15e44528760805b1a7400284af020e007c2d18009092e126c0148001001600b412c83231c6a01542c982370af207f4134402d85c60b9401680310a3a15e46b383d7070a) (ReplayFast.packedGroup 6 0x1aac3418dd300ee25342e7816305a209d40d2816d171901de4a685cf03ca02741664069894a08d415d8def0d561a0c6e986ad0cc21ba40b184c71a461544688816d101206fc5c882cb0365017615d88b7128208d46e9805d0cfd010e00c8025009a003415d83210086166c03488b712aa25b463680770bb619140eb86a90d2e37940418967069a369c25f8d6e81070aec6e78de503ca14b44b340698106010c2cd8019004a013400682bb06420c7c18d832f052a058c05088b312be37bc35586ad0d061ba42538127016a01a406e895d055a15e43218efd19c502d62cd87b50f6e0fdc211895d0b0226d46888dcb12b502860b182bb0236135421c8cef0cb61b5c0d9840308f2140405d4083894a00640128321063e0c6c041896d098e02ea041c4a500320094026800d05760c8414a808308f211f423d88b30f2a1e444aa8235098e37bc32f86ab0d5a10ec21e86830dd2348c2a883991a22385c0f381e90169020e021859b00320094026800d05760c9c190831b065e020c45989551bde1ab437484a7024e26340b6880d01de110c0504083801a173c00c8025009a0aec190811b099a020c45b81631a3a10e404accef0dad020e006811b0b9e010c2cd8019004a013415d832b06420c7c14a8083087201dc230834d012a259c2c281eb1bca122468840959746009c473812d08820b6c5b34077801a0064012804d057601da041c04d001a046c2e78019004a0aec22f80778dae0176667864515a1010e197831b063e0c8400c871509ca05b414e812d02563704013802100ee17443da8ea91d56163c156808304863a7200cc04d001a009402184bf09be138414a80bd0032056c38d805d0129006611a82bb15a21aac35686830cc2374c49d88090236006205ec321008602de000811c812b0004404405d846a1a946e988010d0a1b4c19d404380861c64363831f0642013400680251ac210b46d3832b065e174404a814300b902566e08d490ccd01764a68d3d1179010e19086c70e2900fe12080be804b181c05e831f06360094081803f016e04ac6e08d1700be01dc021403f809a003405e8025094a2ddc18d803f01d6074418f81030b1e0ab436f809500ba1f3a075c4a5063e040c08c804d001a0aec03986110d2a03ac13d858f055a1b7c04a87d700bb345c036403f8fca0ab407b4025817a0034026832706420c7c18d832f004a369c66f86c70e2a188c184803f0dbe1f92012c0bd001a0134195832706420c6c19784df09c21c540e884bf052a0ab4158805d02b6125c0128599029a141c3d98503180e35dc0f18776829b21543288605114d00961818307029a366c012888280bb01740a98303060e1814443415382b2046c0a986510c0a22c20accb3111a22d0a0a9c8d705b624e20a1c11301b217841418646807f0aec08e8235007e375409d82ad03a100fe14a86ab0d521a0c34b8dd31006201c6f282ad007e201205ec04d0286054c183830902b20c2405e881082b30ab43e94153828600340268321052a054c1428605116a194449f415382860034026832706420cbc14a81d1055a054c35486971a6a056413b86050b1e254c4b285db0236373c6d381e5097e194c29685b5069a332c6bf41598c0a22d20a9cdd505d621da0a7c5db059d0536181830710e9050e0e8804d001a0aec263838b09521c0c156813b8c0a1f5a006c04d063e04ec006814d03a20ab40a184a9098e1c0c302888e8287181447d400d8642050c09d804d063e0cbc0a781530dbe00320a9c0690e3236120a7c7b5094a181c6c282ad0c0a223c2a188c30aee10420a1c31f027613840a681430c0a23da0a6c6051081050e190813b063e050c30288aa82870c7c026813b052a08d46e9867f199e1c1c30288c282770c7c09d871900021fba0a0c16309ae0e5c20b413b863e0032026c31f0636013447a860511e504e675587b68243369c2ca8788807f163c329852d040a14f41b0856b007d0136026831b0242000409ac6050fed048638c81d1009b0c6c0268da70e520c8409c8295123222bc424890b060a377a077c327065e0644036809592e2263404a404d826a0c7c2fb832f06360c841938139020603bc3fc819100da25c412e804c81df247c42488af052a345c14286c1121604ec05c89190a621bea026c0ef123e22bc49085890d762254114804d02420f9209cc1390e3104ee68b86c308d60dfa09ac31b026a24646d3813980021fe209ac321063622bc18d8921063621240f5831f0a36337c195832706360cbc14a813501661a1c37d81390bc22d4c0cf8ba4827317845f241358b0a07ac28d82950276178c2f086fb1ac604e437f8615026a08c40a08be705060ab444a4141853e06942878b5682772f9453d81a516a504e60f586fb17da06945ac41359ab60cca094c5930af620e44c184570daa0e9418e82a4824f24ac302892882470c8408e412183d6148434085ca823f08d42eb81eb0ce504763ee86050fbd044649085ff1249040611e87fe817f02fc42940ff81fe2b8c51281af157503fe07f8a3103422b2a07fc1a90346288a058c6650ff602c448a40fb8b22102a07cc687066503de12080be818302e434186d101fe169c06040eb8b9e1b72070c09f1789037e1098d4505bd036605485e30225035e69f82910515033e17b8332819b057c0b0884881932e0c2e240258172)))) (q (q (ReplayFast.packedGroup 6 0x6d418087c681f7379408f81eb01f61a62060c609066a0a144a680c112da137c3338d6102b602fc49840fb8b4a35e206ec32f00ad030606086ab0dda0502060c2350181036e2ff897e819306b40d78a468157392c41340a58f32036a04dc0f51cd60e944ba4087814a2f1203fc60511f901b60c4804880d3026c493406394b206c459b405784760bec6dc802501da08ec7868e41004a03b4043897302d5014e6478b6503622a32024c61f0e7228840d380aa804b0c6c11d86e10d39006e193805300360ab4158832f00fe0544024806307120e442db802501ba14d2012c05305620cbc156801b00fe05440318049072216dc1c482b306b60f640128001001a1274034888d099232ac616818d1439014e000801b065e1ed2012c4830902012200dc00d0012006c0128499065e0ab4154800100a6015c186800d02f606fc682803c80af16cc2d68e9d0b8219e4371402580360aa402982ad00ae0cbc000816d063612f46b8805d004a15e42098105089a38cc0238e9d07b5006e197800100360a74763832f0002006c193808f001a0ab40368535010a1c6c02e408f80f2020c0b980c88037000415482b31d9e031438a83a7011e16440518641003601b206dc00109f5016e000805a80770ca401d405b88a605547458d191b7201841ec832f01b617e418d83290ac6117424e816d00b5036e34e845302aa3a2c68c8db900c20f6416a80e7065e19ac07d849d00ba22342f683b10e3a28744638b27195605b4209833106261cdc0ee8779189d032e06588150c0a204a065c0cb01b618bc065882b01b70c6c06584a501b620ac09080e10fe2130421c87f90fb208cc32f831f0fdd048606d80cb1056048414288088243036c3fc87d90466032c41584a5072e00fc18f87f11a521fba06dc135094a04ec70c87f0819717cc3b640bb81761fa2048c0cb0b22024206ac0db01aa0a3a06dca8101b6263a08fc2bb046a16140f58d6312fa0eb437f81ab1a01046622185d0822f0bbc3ed410188560402026c4c50099010e26280428223163c41c410f8abe1892080c0ed0fcd015602a880e81bb15e41eb403d81ba17fc01e4007822217f400340ff92d6247c1d0894a81df17f4317405b8482383401dc03b09dd011602d8044819b0e8c06640eb9d06000407787b5089203aa07bc3ff051601941fa40ef814203aa066c0cd10c103ae2b680eb065213bc3e18181135903ae56489cb012f042c04b819309de0ca42b640e9839e149a035c0f1070e0f24035886b1d61017e302858f01c203a441c831f0fda176c07580ef0642206c08e87f10a26335411a811b07da12940da881300be0794296891b083d03be075831f0fda0aec40f80ef102604a43f8811f023903be2f484c1087212a428a85f10dd6122a075c31f0fda1c5c21982eb024503a6302831f0b1e1f5c3f682330bb603a43f884cd1a4e046c35481b51a6a0794075881f0a5a0d3440d846109fe3352075c31f0fda07ac09140e9857608cc74b871681c3202c302880c81bb253c3028950819305f4606407b876a182c085808280e320e41c78518802b0d7c00a40658aca1584113401d803a0402031c01d08b1018600e8f36809f0074249404b803a0ea2024c01d091d011e00e839c803f01ec00ec01f003a0e0c39f401f803e0194027801d00c60184024804b038e011c14e8d611ad10196038801d00c6018403281c7086a1742038c0630092012c0328071053a35a424283fb04410076110801d003f0004064401d80c601840e380dd0092012c00e829d0c0a1d0200ec01f003a0c6c0b440dd81ba0c6c11040dd81ba03243c1876301c21d443a2815d0442076c2c7831f0f5620e43ba852f12f903860648061003a09146718063003e045c18a8169038e1ae206ec3210f72018c0648061038e012400f801d02d2012c000829d0bfe1d02064c7330c0a1cb2061c6370352069c51f40159bee0e44689821f0b2e19c4635814b00f6032420380c300290326635814b1bee165c33883911a26087c03d84271be902fe19d86cd199e2b4205ec239021e164c717857b054e30dc0e582688177181405bc8ed03a202dc47287a70b1e0c7c41e88c31a5e1b0447086f5119a046c2ed82bb046a1b1c46d858b01720d4413e81b711d207941a6852c816f1bd446680b711c212a43d3828511b60c8418f883d072e229c46181630aaa348a05bc7a70dde20f437a88cd029e34aa05acc15153e06945bd40a586522e72050c0e7013102765ba819f1819020e14e8ec701fd01e65ce8bc50312063456589cd1d8e3a0c14e403781c22e4c5e28ec7035200da03bc1071b5901ae75885911d5d01a62db8404800b15ec002405d8e2601aa026c16100f204942e185c70dd203a42ac85511689010e2ea81250dd203a42ac85510d5e0bca012c0c90ef500665bf8c9305963182006c019001a0134190831b052a01746d38043055a009202ec0250032003402682ad00021efc3e287bb058e1f22021c24f008609dc41986051069010e433860510d100960528019804a0cbc18d831f06420cac026800d0032010c02e88bd00ee163c034407786420094197831b063e0cac026800d0032010c02e80b70bf101a630488ba80bb0a54142805d057608d46f786ab0d521a0c34b8dd300d201dc04181eb128e165429581210271020e15d829500ba37bc3548697046a) (q (ReplayFast.packedGroup 6 0xbc2e48e090172296c0c08067132603b44b94071805e00fc060814301c2003417e8009029e334403380c30956131c5e98139097a057c35a8154805f00fc060814301c20bf4004807100f205bc0888321023604f4000804304560244017829c80f303840048cdd09a6000417e80e100f20022038c0c101c200fc17e80090fd601c466e84db01d601e601b806700f103ae00080e080e300240b7814d063e04441908d3f008601c408f822b005e0336000829c8187030c3c588e681870c3c180891280cf04fc00440378e36334424f8037062a0c9c0338009019a020c08580c2819b128c24f88790232030e17e80e101861dea01bc0e1006e3a0c07c86b8806f0384004808f006e13443f540378012023c14081a3006d030e066800909a2133425f80e119a2128c24f83290186158c36080eb0c0a24ea061c00909a2134c061815d1219033625f80e1001206fc0918315019a042c04184a3093e21e408c40cd864e12fc066806784be128c24f8973021e03c403385d0819b12fc00481bf0ada03346b681af05fe11045cc40cd8ada12fc251887908820332091c0e10012027c1408ec71d061ae2061c009037e2e4c19784bf0e363344251855f0ace07b413680c3138903be122805903ba174a070c0e101de1dbc070c131024e0384004828506420474091872f0e62205440481c1103904e60f6863882630304070876d09be054a04dc5fd1011013e25c8d61124d0026027800880bf08dc0ca8163013605a2027c31b009e1814423805f064220ca027c139026100b6027802c820b0414016419d85c200b208fc11f0059066e6ae802c8137026c01640d381a600b2048c091005901c6038802c8223044401640bd817a00b20cac98300590016002802c805700ac0164011802200b20c7cd4b0059063635e802c80fb01f4016418b870a00b20c3c8210059024e049802c81c7038c0164085810a00b2080c10100590616335802c83071e74016417f8de200b20bcc7a90059043e087802c82ef103c0164175877200b20b8c3f9005905be683802c82d71c84016416999ee00b20b2c1df0059058e36a802c82c30594016415f88ae00b20acc5190059055e750802c82ab35c401641538e3200b20a8c5af0059053e2c8802c829b163c016414b8b1a00b20a1c57b005905062bc802c827b109c016411b884a00b207fc423005903ee2d0854a81b716e401640b38b7e00b204acb61176e06ac544404d825604b40378354803f08ac00f40118af20042021c00d066500b60e88043005a247a021c82510da06fc059896b009a240404a82e9008625fc19088bb050a03fa026c0b312d60c5c18f891f009a25fa059c69d012a0a1418d891f063e361404a84df1a8622ec436894b0d4a209204ac69d047e21b44ae82c91bb625fc266831b123e09ec6c282bb10da257423c809501b625ac059815d104902ce15d811b0bb603ec230834d064222ec11a86a7016602e4200894a81f7133408d86d70db6333c331869b15a219242c181b91b9e22ec117889d016607941518292812b133421c871f02c6025200dc17b01f6001a006c13d003600343b6413d801a1a7209dc6070c02258a09cc5f300110416410858d00550276194860c811b3a0c04e808d0d71028e07e84430146174207ec32901f302340508443014613d2046c0a105fa3a0c07c8199011a04140b5808b10f2127207cc0a105fa03f467c80f881fb03f4051c879014604de1e5807281fb028431d80a11d0606040bb89e109ee276a005c2ef09a6002a045c08b01f903ce4bb85ff12f1013e02780f501e504d651e8b5504e62d6a098c13110e503ce07980e700f904c609880c110d904c63f880010e3100c638588d1006103f607e8c2d0a1e32fa092c6070c0223c2070c12501c103262a280030251018e33a80c900c504a60948b9b14da06bc61641298e9a1bca092c76d0fe2049c091831f0fde0aec190811d046a04a440a8645024a1c32094c127023a08d43f787f10bde1b1c40484d90b1602e4353815b0e3620741c988008247048c02f81278fee18143fc41258d5a198437486a91a6a100c24685010243046c26681b281ef38241948a9a81d7257c07b88b10bfa03aa07bc95f00be243c18d835681d70c844b040c389a2134c034401f8722055c00f40b5818602d2066c3eb09e21dea04ec09f013a2f12058c0b116e204c458740b1826e04f2022c0b1019a17ec02240d78962250a04bc0eb045901fe26984cd12c501ce07b80d680bf0484039860500be12dc04b8841058a34c43918cd500fd025e02f84b7024218141758d310e463354432812100be12dc1758d310e4633543568657057603ec0e88605046a0ba46a081bf02ba1a940cd819d012e1b1c4a2409782da24fc00d81f7012d017e09080fb03a201cc30282e90fda017c3f882bb0dbe350440941218c0a0ba418487c6823f096407a8d3881f732e4039c1d1063e03ec00486050bfa08d43d382b9060610440398575114224cc382894f0bd61db207dc5fd0c0a12dc18f88288183181c19a860901820c6c49040c181820cd4304858101f5030619a860901820c7c48140c18c120cd406080fb864222f2060c609016e0cd443782b90182257c2ed811b01f625dc6d38595097e047c0f2852d069a04844b68def0872118c35441218d8e14fc4a6411f8236176c11a80b705d2) (ReplayFast.packedGroup 6 0x96400f84bf001a009418d823b1e1a098c060819d12e60172011c013003e12fc06e401f801a006c004831700260c6c18c800100ae0094741808f018205c40e98023003e29bc5fc8beb04e605ea011cce913420d9a00fc009003e01b4311401f99ca2684267401d99f21954067401b86361db200ac5730b0e06b42a040138626000a008c31b00050016001831b02f60024001831b001a004c00280110086015c26881bb12a2237c44c801502b6006c4a1804f082a3584034401b890e017200ac60d00b90046001831b00120bdc19483130022254400a8129093e035a00ac441014900462688008800b0024001831b001a001400a82f706520c4c0084015925a2a6c0e980b9095a237a009c00900060c6c006800500260054194801b125a074c25685fd11b9006e2698008802b000c004800d0086033c18984d300230024041877b00f61ff40598011037e2fe41398beb1b3e1c940118105015d004e00484db01722a6c07b8a3105ee0046537817314b5001600182fd0086015c0dd811709a6001405d811d002202e404d401195260b045184005801e0014003c007061e0c2c43d400790ea0c44454400589a602e45498a31058205f42fe80ad0baa2312001c0e1000636e468c80c10002001401f80070fea369c2a38110800f004c07080050b92000c196800100223a7c32a80090be6134c19180070fd602e45498a3105820052003c0c1000a00fc0a180e100060cb4009800100223a7c68c8db9065e05b41d2807d02ee05e40cd81c301d20b62002c0030652038419680c1002600040088e9f1a3236e419786550376168c0b68009003a0c8c0bd801b059200141d2807d01fe05dc01681c30dee02c406a8007130200e4293846f00fe24b2003c4d30bfe31d464780ef01bd001600d800702f6001401e84d30d89007668c8db9065e05b43638da7031e03d46b0842e802b0384009801102da002405b87a70c0a0c7c36388c51152233c35288dc8027000c008816d0182017c01f831d064206ec0ad8009002e005417686ad0cc20484009832106ad004e001801102da030418e80e1000201dc197801300a211ba00ac321000d004e0c2849d088211ba002c8c112a20bc4492400381c2000400680050022168c0b680e10012010c00180c1037e004c059816b005e05fc01f893d0c461f8c48b8321078d004e00880050086000c0608009002a188c009856e802b038400481bf001a004400280430006030467c85a3007e00c402481970326032430d8081051a0592009c15100e5001606080e100020c540a180110026041c00685a30052007c00e826b051a0c540a180110026041c371814b005235cc002800d016604540b685a3003e0074135804b002a01d40f040158882031a009c3250022004c0978ce90265004e0088315001a00c400480eb022601042f085dd02da007c07080351d4a1d1c24c815f009200cc252847501a20914009821305421a2c34f82fd02b606fc2ff86050436338401d82dd057a00dc18f800702f60b146b0843f0d561ab449a80b50dfa184c20d80bf06d6147c288803d01e6005403f404180220c540b6801f01d6003401880e1001200d475287470932057c06882450026044c06f803b859200de0a98322806b007c0068011062a00c406882450026002407581130286168c0b680e10152036406f82c9037e13cc3da8b4d09320b2c0af809317d5004e0088315001a00c400480130c3100c60a18073032a05640a78d8c8027003418a8143003e00442d1816d01c2125c3cd8ce9002601d44bd401f801200440b68029062a010474182570cb2099405383250266019c12f820f006a03ac10d82450c3200bc3ae85a7033a007a017c0ab0102342a00fc18503b2062c24e8ce1183210fc6094011818200ec0758037005e0384004800d003e0114018831504ae00444468f1502510046022800900220f240ba805d00f501161e684bc803f00ec059801f008600ec0758037005e03840048315032a05640b78ecf0646053c14e82d700ba01140bd8bb714b609cc5d5401f807603ac01780090ba209e400f80e505a60a72017c0e10002038401d802f0d720c542b680370ef6003425e806b018203fc0a9805c80d71794071402f81c200ec7638009005e025c03884ed00d500be763803b01c20024066807900763b1c017800900d612fc04f8037062a12f4226857d073601cc1ed4079807601c40358089097e00dc190805c80e300ec0708ec7019a0022035c03b01c203ac1ac80a30ef5019e07081bf001100c601d802f01c200240cc81911d8e3a0c018403b805e0ca40338009007606bc0d88b31028e3a2c27b8bbe807700bc19480670076002452981ad147a051c74584f7152d019e07581bb005e021c01d80eb01c200bc0048329153606ac5ba8ec7028e07c446c403b80ce00ec075802f01c23a0c19480fd11b1019e01d80e705aa03ac070802f1d060ca407e84f3136500ee01d80e712d2030401d80e701d6038416a80a1093e11bc7418153099617b202dc88d00c500ee03380eb005e0384004832f00763b1c04c806301ea0cf4060818502ad00ee02d807100d600ea038cd191b720cbc038807d02a6034c02e8141028638342f6407181f61572033c0eb093d00be070800100e200bc01f80c102860bf46dc8067017a078466c40678012038403887eb09a2))) (q (ReplayFast.packedGroup 4 0x3040424021801a0c5c00a802102920bec2b285610cd2030406d40218086006600a8db9065e34640e180030652008c17d401580060c5c00c846f002a0c5c00c801f0042002400a829d1d060c5c00c8319004e34fc03282fb042e05840c1888d07d100860458009053a3a0c0068027019612f421f808d0d92075410b802a802b003401380091b7234641948e7d0042009402882d500c200bc0848015097a016a00ac047020203ec00a402f8886111c03183d91119009618b846f00310086194803080330c6c01380090042003400c829d1d06023401280cb005d006618d80210632003473e8027099600246dc832d03f200c404a803301ea00640c382fa80331d6c2d380188067003402b8db91cfa0c6c0ee82fb1b56174c48b40318632039c23f80c480430c9c00980270636132c004831906520c9414e8e83005e008406584bd0ef60634044402f804e132c00483e900f601541f785071b99009e2518003074a02740608026805b0c5c001402786361db43068319062e0c940048027053a040c0024027801a34fc0c284a28043002438883b30276049401081bf1b9a1d6a010c009028a04b4026812b004e0084041807500de07e40ee8ce306f2179c086827310a20b0c52e4029801a033a011c0c1030d007e009823b05f60c5c01180130086) (q (ReplayFast.packedGroup 3 0x3a002c0010009004e00180090026005432a8004802b004c002801f00b20c6474f831700ee0ca419680150026003418d80110f4e245c2e986cf0616329c0d8877300a50056009800506320c5c0e9831b003e245c00b817b0f4e00540098329065a003418c831702ce0274696807700220c2c029892d026a0b2c0d88a7c802b36e420981dc80270004008c0110ed900160018319062e0084009831b0032005476380270036032c011805d0ef63a0c19280c10009008e0108013004e006c0658015097a0c9c00c8ec700463a0c09b85e502c1008e060815480370084009831b0032005476380270012006c03d856d00ba) (ReplayFast.packedGroup 1 0x8800300260c6c00f800505ee002401680010052003400e831904b2365c6cc80c10c46012400580070312171453780850172))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22363 : (runProg 6 (evenMask 217) (s22363,get4 s22363 0) p22363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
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
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h79 h95 h96 h106 h112 h122
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22363 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4847 u78 78) u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,Z6835,Z969,Z969⟩,⟨Z2014,Z7440,Z2014,Z2014⟩,(R u64 (R u48 Z3272 48) 64)⟩,⟨⟨(R u1 Z180 1),(R Z5077 u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u95 Z1160 95),Z6972,(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨(R u106 Z2270 106),Z7675,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3539⟩,⟨⟨(R u1 Z398 1),(R Z5504 u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1506,Z7116,Z1506,Z1506⟩,(R u48 Z2467 48),Z3799⟩,⟨⟨Z660,(R (R Z5872 u124 124) u126 126),Z660,Z660⟩,⟨(R u68 Z1851 68),Z7281,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2810 53),(R Z4414 u126 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4896 u78 78) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z6884,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2053,Z7474,Z2053,Z2053⟩,Z3357⟩,⟨⟨Z251,(R Z5191 u124 124),Z251,Z251⟩,⟨(R Z1208 u32 32),Z7017,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7756,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3585⟩,⟨⟨Z517,(R (R Z5584 u124 124) u126 126),Z517,Z517⟩,⟨(R u96 (R u95 Z1588 95) 96),Z7159,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,Z2635,Z3878⟩,⟨⟨Z707,Z6737,Z707,Z707⟩,⟨(R u117 Z1907 117),Z7309,(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2859,(R (R Z4683 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4963 u79 79) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),Z6910,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u122 (R u106 Z2174 106) 122),Z7512,(R u122 (R u106 Z2174 106) 122),(R u122 (R u106 Z2174 106) 122)⟩,Z3417⟩,⟨⟨Z306,(R Z5312 u126 126),Z306,Z306⟩,⟨Z1300,Z7057,Z1300,Z1300⟩,⟨(R u48 Z2402 48),Z7838,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3645⟩,⟨⟨(R u4 Z564 4),(R Z5730 u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1724,Z7191,Z1724,Z1724⟩,(R (R Z2713 u114 114) u124 124),(R (R Z4112 u79 79) u124 124)⟩,⟨⟨(R u48 Z765 48),Z6767,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1957,Z7357,Z1957,Z1957⟩,(R Z2911 u128 128),(R (R Z4737 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5034 u79 79) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1120,Z6935,Z1120,Z1120⟩,⟨Z2214,Z7620,Z2214,Z2214⟩,Z3465⟩,⟨⟨(R u4 Z352 4),(R (R Z5387 u90 90) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1420 u32 32),Z7078,(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2441,Z3729⟩,⟨⟨Z609,(R Z5815 u124 124),Z609,Z609⟩,⟨Z1813,Z7235,Z1813,Z1813⟩,(R u117 Z2741 117),(R Z4246 u126 126)⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z6790,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1976,Z7407,Z1976,Z1976⟩,(R u64 Z3070 64),(R (R Z4785 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4857 u78 78) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),Z6844,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2026,Z7448,Z2026,Z2026⟩,(R u64 (R u48 Z3281 48) 64)⟩,⟨⟨(R u65 Z207 65),(R (R Z5086 u90 90) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1167,Z6979,Z1167,Z1167⟩,⟨Z2299,Z7689,Z2299,Z2299⟩,Z3545⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z5539 u124 124),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1510,Z7125,Z1510,Z1510⟩,(R u64 (R u48 Z2471 48) 64),Z3830⟩,⟨⟨Z664,Z6716,Z664,Z664⟩,⟨(R u68 Z1859 68),Z7290,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2821 53),Z4498⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4902 u78 78) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1015 68),Z6891,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2068,Z7479,Z2068,Z2068⟩,Z3375⟩,⟨⟨(R Z275 u78 78),(R (R Z5206 u90 90) u126 126),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1217 96),Z7034,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u48 Z2351 48),Z7761,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3593⟩,⟨⟨(R Z541 u79 79),(R Z5677 u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z7168,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,(R (R Z2660 u113 113) u123 123),Z3886⟩,⟨⟨Z714,Z6742,Z714,Z714⟩,⟨(R u117 Z1914 117),Z7328,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2891,(R Z4702 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4977 u79 79) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,Z6914,Z1088,Z1088⟩,⟨(R u122 (R u106 Z2178 106) 122),Z7527,(R u122 (R u106 Z2178 106) 122),(R u122 (R u106 Z2178 106) 122)⟩,Z3424⟩,⟨⟨Z330,(R Z5332 u90 90),Z330,Z330⟩,⟨Z1341,Z7064,Z1341,Z1341⟩,⟨(R u48 Z2406 48),Z7849,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3671⟩,⟨⟨(R u68 Z580 68),(R Z5747 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u106 Z1743 106),Z7197,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R Z2717 u124 124),Z4134⟩,⟨⟨(R u1 Z814 1),Z6774,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1963,Z7381,Z1963,Z1963⟩,(R (R u57 Z2929 57) u58 58),(R (R (R Z4748 u78 78) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5049 u79 79) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1124,Z6940,Z1124,Z1124⟩,⟨Z2224,Z7641,Z2224,Z2224⟩,Z3488⟩,⟨⟨(R u68 Z366 68),(R (R Z5409 u90 90) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1447,Z7085,Z1447,Z1447⟩,(R (R Z2451 u79 79) u112 112),Z3735⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5832 u124 124),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1818,Z7245,Z1818,Z1818⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4306 u90 90) u126 126)⟩,⟨⟨Z928,Z6800,Z928,Z928⟩,⟨Z1995,Z7419,Z1995,Z1995⟩,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4797 u78 78) u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4879 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z986 4),Z6865,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2030,Z7461,Z2030,Z2030⟩,Z3331⟩,⟨⟨(R u65 Z214 65),Z5111,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u95 Z1175 95),Z6986,(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨Z2320,Z7695,Z2320,Z2320⟩,Z3566⟩,⟨⟨(R Z464 u42 42),(R Z5563 u124 124),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1520,Z7133,Z1520,Z1520⟩,(R u48 Z2476 48),Z3861⟩,⟨⟨Z668,Z6727,Z668,Z668⟩,⟨(R u68 Z1864 68),Z7296,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2835 117),(R Z4613 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4919 u79 79) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1027 53),Z6898,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2079,Z7486,Z2079,Z2079⟩,Z3382⟩,⟨⟨(R Z280 u78 78),(R Z5282 u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1226 96),Z7042,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2358,Z7805,Z2358,Z2358⟩,Z3613⟩,⟨⟨(R u4 Z548 4),(R (R Z5705 u124 124) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1644 96),Z7178,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2667,(R (R Z4043 u78 78) u126 126)⟩,⟨⟨Z723,Z6746,Z723,Z723⟩,⟨Z1935,Z7337,Z1935,Z1935⟩,Z2898,(R (R Z4724 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5009 u79 79) u124 124),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1105,Z6921,Z1105,Z1105⟩,⟨(R u122 (R u106 Z2182 106) 122),Z7567,(R u122 (R u106 Z2182 106) 122),(R u122 (R u106 Z2182 106) 122)⟩,Z3430⟩,⟨⟨(R u4 Z335 4),(R Z5339 u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1367 u31 31),Z7069,(R Z1367 u31 31),(R Z1367 u31 31)⟩,(R u48 Z2410 48),Z3684⟩,⟨⟨(R u68 Z587 68),(R Z5752 u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1782,Z7205,Z1782,Z1782⟩,(R u53 Z2728 53),(R Z4184 u126 126)⟩,⟨⟨Z869,Z6780,Z869,Z869⟩,⟨Z1968,Z7386,Z1968,Z1968⟩,(R u57 Z3010 57),(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5055 u79 79) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,Z6944,Z1129,Z1129⟩,⟨(R (R Z2239 u105 105) u123 123),Z7647,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3495⟩,⟨⟨(R u68 Z373 68),(R (R Z5417 u90 90) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1472,Z7097,Z1472,Z1472⟩,(R u48 Z2459 48),Z3741⟩,⟨⟨(R Z650 u78 78),(R (R Z5858 u114 114) u126 126),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u4 Z1828 4),Z7252,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2759 53),(R Z4358 u124 124)⟩,⟨⟨Z941,Z6818,Z941,Z941⟩,⟨Z2004,Z7424,Z2004,Z2004⟩,(R Z3183 u58 58),(R Z4812 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4889 u78 78) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z6872,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u48 Z2038 48),Z7468,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3351⟩,⟨⟨Z242,Z5147,Z242,Z242⟩,⟨Z1186,Z6997,Z1186,Z1186⟩,⟨Z2330,Z7744,Z2330,Z2330⟩,Z3577⟩,⟨⟨Z493,(R Z5578 u124 124),Z493,Z493⟩,⟨(R u96 (R u95 Z1581 95) 96),Z7150,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,(R Z2582 u58 58),Z3874⟩,⟨⟨Z672,Z6733,Z672,Z672⟩,⟨(R u53 Z1891 53),Z7302,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2845 117),Z4634⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4944 u79 79) u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),Z6905,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2095 57),Z7506,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3390⟩,⟨⟨Z301,(R Z5307 u124 124),Z301,Z301⟩,⟨(R u57 Z1242 57),Z7051,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2368,Z7833,Z2368,Z2368⟩,Z3637⟩,⟨⟨(R u4 Z557 4),(R Z5722 u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u1 Z1668 1),Z7185,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2677,(R Z4066 u79 79)⟩,⟨⟨(R Z731 u31 31),Z6760,(R Z731 u31 31),(R Z731 u31 31)⟩,⟨Z1948,Z7341,Z1948,Z1948⟩,(R Z2907 u128 128),(R Z4732 u126 126)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5025 u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1115,Z6928,Z1115,Z1115⟩,⟨Z2196,Z7586,Z2196,Z2196⟩,Z3458⟩,⟨⟨(R u4 Z345 4),(R Z5369 u90 90),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1391 u89 89) u123 123),Z7074,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,Z2419,Z3719⟩,⟨⟨Z595,(R (R Z5805 u114 114) u126 126),Z595,Z595⟩,⟨Z1790,Z7225,Z1790,Z1790⟩,(R u53 Z2735 53),(R Z4230 u114 114)⟩,⟨⟨Z887,Z6786,Z887,Z887⟩,⟨Z1972,Z7399,Z1972,Z1972⟩,(R u57 Z3014 57),(R (R Z4766 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5070 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1153 u31 31),Z6953,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u48 Z2248 48),Z7660,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3503⟩,⟨⟨Z384,(R Z5462 u126 126),Z384,Z384⟩,⟨(R u95 Z1487 95),Z7112,(R u95 Z1487 95),(R u95 Z1487 95)⟩,(R u48 Z2463 48),Z3780⟩,⟨⟨Z656,(R Z5868 u126 126),Z656,Z656⟩,⟨(R u4 Z1836 4),Z7265,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2782 117),Z4378⟩,⟨⟨Z964,Z6825,Z964,Z964⟩,⟨Z2009,Z7431,Z2009,Z2009⟩,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z4824 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4850 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,Z6836,Z970,Z970⟩,⟨Z2021,Z7441,Z2021,Z2021⟩,(R u64 Z3275 64)⟩,⟨⟨(R u1 Z186 1),(R Z5079 u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u95 Z1163 95),Z6976,(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R u106 Z2272 106),Z7682,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3540⟩,⟨⟨(R u65 Z415 65),(R (R Z5506 u124 124) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1507,Z7118,Z1507,Z1507⟩,(R u64 (R u48 Z2468 48) 64),Z3803⟩,⟨⟨Z661,Z6069,Z661,Z661⟩,⟨(R u68 Z1853 68),Z7284,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2817 53),(R Z4416 u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4898 u78 78) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z6885,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2059,Z7475,Z2059,Z2059⟩,Z3359⟩,⟨⟨Z254,(R Z5192 u126 126),Z254,Z254⟩,⟨(R u96 Z1210 96),Z7020,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2347 u105 105) u125 125),Z7757,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3586⟩,⟨⟨Z523,(R Z5585 u124 124),Z523,Z523⟩,⟨(R u95 (R Z1605 u79 79) 95),Z7161,(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,Z2645,Z3879⟩,⟨⟨Z709,Z6738,Z709,Z709⟩,⟨(R u117 Z1909 117),Z7310,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u64 Z2876 64),(R (R Z4686 u114 114) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4971 u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1070,Z6911,Z1070,Z1070⟩,⟨(R u106 Z2175 106),Z7520,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3418⟩,⟨⟨Z317,(R (R Z5324 u90 90) u124 124),Z317,Z317⟩,⟨Z1302,Z7058,Z1302,Z1302⟩,⟨(R u48 Z2403 48),Z7840,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3647⟩,⟨⟨(R u4 Z566 4),Z5731,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1734 u42 42),Z7192,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R (R Z2714 u114 114) u124 124),(R (R Z4114 u79 79) u126 126)⟩,⟨⟨(R u48 Z773 48),Z6768,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1959,Z7358,Z1959,Z1959⟩,(R u57 Z2921 57),(R (R Z4739 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5035 u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1121,Z6936,Z1121,Z1121⟩,⟨Z2215,Z7633,Z2215,Z2215⟩,Z3467⟩,⟨⟨(R u4 Z353 4),(R Z5393 u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1425 96),Z7079,(R u96 Z1425 96),(R u96 Z1425 96)⟩,Z2444,Z3730⟩,⟨⟨Z615,(R Z5816 u126 126),Z615,Z615⟩,⟨Z1814,Z7236,Z1814,Z1814⟩,(R u117 Z2744 117),(R Z4248 u126 126)⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z6791,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1977,Z7411,Z1977,Z1977⟩,(R u64 Z3071 64),(R (R (R Z4793 u78 78) u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4873 u78 78) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),Z6845,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2027,Z7449,Z2027,Z2027⟩,Z3317⟩,⟨⟨(R u65 Z208 65),(R Z5087 u90 90),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u95 Z1169 95),Z6980,(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2316,Z7692,Z2316,Z2316⟩,Z3547⟩,⟨⟨Z440,(R Z5540 u126 126),Z440,Z440⟩,⟨Z1517,Z7126,Z1517,Z1517⟩,(R u48 Z2472 48),Z3837⟩,⟨⟨Z665,Z6717,Z665,Z665⟩,⟨(R u68 Z1860 68),Z7293,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2822 53),Z4510⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4903 u78 78) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1016 68),Z6894,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2072,Z7480,Z2072,Z2072⟩,Z3376⟩,⟨⟨(R Z276 u78 78),(R Z5219 u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1221,Z7037,Z1221,Z1221⟩,⟨(R u48 Z2352 48),Z7763,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3594⟩,⟨⟨(R Z544 u79 79),(R Z5678 u126 126),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z7173,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,(R (R Z2661 u113 113) u123 123),(R (R Z4026 u78 78) u114 114)⟩,⟨⟨Z716,Z6743,Z716,Z716⟩,⟨(R u117 Z1917 117),Z7329,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2892,(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4978 u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,Z6915,Z1090,Z1090⟩,⟨(R u122 (R u106 Z2179 106) 122),Z7528,(R u122 (R u106 Z2179 106) 122),(R u122 (R u106 Z2179 106) 122)⟩,Z3425⟩,⟨⟨(R Z332 u79 79),(R Z5336 u90 90),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1349,Z7065,Z1349,Z1349⟩,(R u48 Z2407 48),Z3679⟩,⟨⟨(R u68 Z581 68),(R Z5748 u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1761 u114 114),Z7198,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R (R Z2718 u114 114) u124 124),Z4170⟩,⟨⟨(R u65 Z840 65),Z6775,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1964,Z7383,Z1964,Z1964⟩,(R u57 Z3001 57),(R (R (R Z4749 u78 78) u79 79) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5051 u79 79) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1125,Z6941,Z1125,Z1125⟩,⟨Z2233,Z7644,Z2233,Z2233⟩,Z3489⟩,⟨⟨(R u68 Z367 68),(R (R Z5413 u90 90) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1469 u31 31),Z7087,(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R (R Z2452 u79 79) u112 112),Z3737⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5833 u126 126),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u4 Z1822 4),Z7249,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2754 53),Z4314⟩,⟨⟨Z935,Z6801,Z935,Z935⟩,⟨Z2001,Z7420,Z2001,Z2001⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4798 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4880 u78 78) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),Z6869,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u48 Z2032 48),Z7462,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3337⟩,⟨⟨(R u65 Z218 65),(R Z5112 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1178,Z6989,Z1178,Z1178⟩,⟨Z2321,Z7720,Z2321,Z2321⟩,Z3568⟩,⟨⟨(R Z466 u42 42),(R Z5564 u126 126),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u96 Z1528 96),Z7134,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u57 (R u53 Z2512 53) 57),Z3866⟩,⟨⟨Z669,Z6728,Z669,Z669⟩,⟨(R u53 Z1874 53),Z7297,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2836 117),(R Z4614 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4934 u79 79) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),Z6901,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2080 u112 112),Z7491,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3384⟩,⟨⟨Z281,(R Z5283 u126 126),Z281,Z281⟩,⟨(R u96 Z1228 96),Z7043,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u48 Z2362 48),Z7806,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3620⟩,⟨⟨(R u4 Z551 4),(R Z5706 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u96 Z1658 96) u128 128),Z7180,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2668,(R (R Z4044 u78 78) u126 126)⟩,⟨⟨(R Z728 u31 31),Z6748,(R Z728 u31 31),(R Z728 u31 31)⟩,⟨Z1937,Z7338,Z1937,Z1937⟩,Z2901,(R Z4726 u124 124)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z5010 u79 79) u126 126),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1107,Z6922,Z1107,Z1107⟩,⟨(R u106 (R Z2184 u105 105) 106),Z7568,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,Z3445⟩,⟨⟨(R u4 Z339 4),(R Z5352 u90 90),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u95 Z1373 95),Z7070,(R u95 Z1373 95),(R u95 Z1373 95)⟩,(R u48 Z2411 48),Z3686⟩,⟨⟨(R u68 Z589 68),(R Z5793 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1787,Z7216,Z1787,Z1787⟩,(R u53 Z2729 53),Z4186⟩,⟨⟨Z879,Z6781,Z879,Z879⟩,⟨Z1969,Z7392,Z1969,Z1969⟩,(R u57 Z3011 57),(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5056 u79 79) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1135,Z6947,Z1135,Z1135⟩,⟨(R (R Z2241 u105 105) u123 123),Z7648,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3498⟩,⟨⟨(R u68 Z377 68),(R Z5428 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1473 u31 31),Z7101,(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R u64 (R u48 Z2460 48) 64),Z3756⟩,⟨⟨Z653,(R (R (R Z5860 u114 114) u124 124) u126 126),Z653,Z653⟩,⟨(R u4 Z1831 4),Z7253,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2760 53),(R Z4362 u126 126)⟩,⟨⟨Z942,Z6819,Z942,Z942⟩,⟨Z2005,Z7428,Z2005,Z2005⟩,Z3211,(R (R Z4820 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4891 u78 78) u114 114) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),Z6874,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u48 Z2041 48),Z7469,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3352⟩,⟨⟨Z248,Z5168,Z248,Z248⟩,⟨Z1192,Z6998,Z1192,Z1192⟩,⟨Z2336,Z7750,Z2336,Z2336⟩,Z3579⟩,⟨⟨Z512,(R Z5579 u126 126),Z512,Z512⟩,⟨(R u96 (R u95 Z1583 95) 96),Z7152,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,Z2613,Z3875⟩,⟨⟨Z675,Z6734,Z675,Z675⟩,⟨(R u117 Z1900 117),Z7303,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2846 117),(R Z4642 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4948 u79 79) u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),Z6906,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2100 57),Z7507,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3412⟩,⟨⟨Z302,(R Z5308 u126 126),Z302,Z302⟩,⟨(R u57 Z1248 57),Z7053,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2379 106),Z7834,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3641⟩,⟨⟨(R u4 Z560 4),(R Z5723 u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1689 65),Z7188,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2691,(R (R Z4098 u79 79) u114 114)⟩,⟨⟨Z758,Z6764,Z758,Z758⟩,⟨Z1951,Z7343,Z1951,Z1951⟩,Z2908,(R (R Z4733 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5028 u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1116,Z6929,Z1116,Z1116⟩,⟨Z2198,Z7592,Z2198,Z2198⟩,Z3462⟩,⟨⟨(R u4 Z346 4),(R (R Z5370 u90 90) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1398,Z7075,Z1398,Z1398⟩,Z2421,Z3724⟩,⟨⟨Z599,(R Z5809 u126 126),Z599,Z599⟩,⟨Z1796,Z7228,Z1796,Z1796⟩,(R u53 Z2736 53),Z4234⟩,⟨⟨Z888,Z6787,Z888,Z888⟩,⟨Z1973,Z7400,Z1973,Z1973⟩,(R u57 Z3015 57),(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5071 u126 126),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1154 u31 31),Z6960,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u48 Z2259 48),Z7665,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3505⟩,⟨⟨Z387,(R Z5485 u124 124),Z387,Z387⟩,⟨(R (R Z1498 u89 89) u125 125),Z7113,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u64 (R u48 Z2464 48) 64),Z3787⟩,⟨⟨Z657,(R (R Z5869 u124 124) u126 126),Z657,Z657⟩,⟨(R u4 Z1837 4),Z7269,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2783 117),Z4390⟩,⟨⟨Z966,Z6826,Z966,Z966⟩,⟨Z2010,Z7432,Z2010,Z2010⟩,(R u64 Z3265 64),(R Z4825 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4854 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z973 4),Z6842,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2024,Z7446,Z2024,Z2024⟩,(R u64 (R u48 Z3276 48) 64)⟩,⟨⟨(R u65 Z202 65),(R Z5084 u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1165,Z6977,Z1165,Z1165⟩,⟨(R (R Z2293 u112 112) u124 124),Z7683,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3542⟩,⟨⟨(R u65 Z418 65),(R Z5507 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1508,Z7123,Z1508,Z1508⟩,(R u48 Z2469 48),Z3806⟩,⟨⟨Z662,Z6493,Z662,Z662⟩,⟨(R u68 Z1854 68),Z7287,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2819 53),Z4418⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4899 u78 78) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),Z6886,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2062,Z7476,Z2062,Z2062⟩,Z3372⟩,⟨⟨Z264,(R Z5194 u90 90),Z264,Z264⟩,⟨Z1211,Z7028,Z1211,Z1211⟩,⟨Z2348,Z7759,Z2348,Z2348⟩,Z3589⟩,⟨⟨Z535,(R Z5586 u126 126),Z535,Z535⟩,⟨(R u96 (R u95 Z1633 95) 96),Z7163,(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,Z2646,Z3881⟩,⟨⟨Z710,Z6740,Z710,Z710⟩,⟨(R u117 Z1911 117),Z7321,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u64 Z2877 64),(R Z4690 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4975 u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1076,Z6912,Z1076,Z1076⟩,⟨(R u122 (R u106 Z2176 106) 122),Z7525,(R u122 (R u106 Z2176 106) 122),(R u122 (R u106 Z2176 106) 122)⟩,Z3420⟩,⟨⟨(R Z328 u79 79),(R (R Z5325 u90 90) u126 126),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1305,Z7062,Z1305,Z1305⟩,⟨(R u48 Z2404 48),Z7843,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3649⟩,⟨⟨(R u68 Z574 68),(R (R Z5740 u114 114) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1736 u42 42),Z7194,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R Z2715 u114 114),(R (R Z4116 u79 79) u126 126)⟩,⟨⟨(R Z779 u32 32),Z6769,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1961,Z7359,Z1961,Z1961⟩,(R u57 Z2922 57),(R (R (R Z4745 u78 78) u79 79) u114 114)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5044 u79 79) u114 114) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1122,Z6938,Z1122,Z1122⟩,⟨Z2220,Z7637,Z2220,Z2220⟩,Z3470⟩,⟨⟨(R u68 Z361 68),(R (R Z5394 u90 90) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1426 96),Z7080,(R u96 Z1426 96),(R u96 Z1426 96)⟩,(R (R Z2449 u79 79) u112 112),Z3732⟩,⟨⟨Z621,(R Z5829 u124 124),Z621,Z621⟩,⟨Z1815,Z7238,Z1815,Z1815⟩,(R u117 Z2745 117),Z4250⟩,⟨⟨Z917,Z6796,Z917,Z917⟩,⟨Z1984,Z7412,Z1984,Z1984⟩,Z3072,(R (R Z4795 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4874 u78 78) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),Z6846,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2028,Z7450,Z2028,Z2028⟩,Z3319⟩,⟨⟨(R u65 Z212 65),Z5088,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u95 Z1172 95),Z6982,(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨Z2318,Z7693,Z2318,Z2318⟩,Z3548⟩,⟨⟨Z461,Z5541,Z461,Z461⟩,⟨Z1518,Z7131,Z1518,Z1518⟩,(R u64 (R u48 Z2473 48) 64),Z3854⟩,⟨⟨Z666,Z6719,Z666,Z666⟩,⟨(R u68 Z1862 68),Z7294,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2833 117),Z4538⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4905 u79 79) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,Z6895,Z1018,Z1018⟩,⟨(R Z2077 u112 112),Z7483,(R Z2077 u112 112),(R Z2077 u112 112)⟩,Z3378⟩,⟨⟨Z277,Z5231,Z277,Z277⟩,⟨(R u96 Z1223 96),Z7038,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2356,Z7798,Z2356,Z2356⟩,Z3595⟩,⟨⟨(R Z545 u79 79),(R Z5684 u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z7176,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,(R (R Z2665 u113 113) u123 123),(R (R Z4040 u78 78) u124 124)⟩,⟨⟨Z718,Z6744,Z718,Z718⟩,⟨Z1919,Z7332,Z1919,Z1919⟩,Z2895,(R Z4714 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4999 u79 79) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,Z6917,Z1093,Z1093⟩,⟨(R u106 Z2180 106),Z7529,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3427⟩,⟨⟨(R Z333 u79 79),(R (R Z5337 u90 90) u124 124),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1363 u31 31),Z7066,(R Z1363 u31 31),(R Z1363 u31 31)⟩,(R u48 Z2408 48),Z3682⟩,⟨⟨(R u68 Z583 68),(R (R Z5750 u124 124) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1765,Z7199,Z1765,Z1765⟩,(R u53 Z2724 53),(R Z4178 u124 124)⟩,⟨⟨(R u65 Z843 65),Z6776,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1965,Z7384,Z1965,Z1965⟩,(R u57 Z3002 57),(R (R Z4750 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5052 u79 79) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1126,Z6942,Z1126,Z1126⟩,⟨(R (R Z2236 u105 105) u123 123),Z7645,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3491⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5415 u90 90) u124 124) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1470 u31 31),Z7091,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u64 (R u48 Z2457 48) 64),Z3738⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z5835 u124 124) u126 126),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u4 Z1825 4),Z7250,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2756 53),(R Z4346 u114 114)⟩,⟨⟨Z938,Z6803,Z938,Z938⟩,⟨Z2002,Z7421,Z2002,Z2002⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4810 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4881 u78 78) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),Z6870,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2033,Z7465,Z2033,Z2033⟩,Z3339⟩,⟨⟨(R u65 Z219 65),(R Z5113 u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,Z6990,Z1182,Z1182⟩,⟨Z2323,Z7727,Z2323,Z2323⟩,Z3574⟩,⟨⟨(R u106 Z470 106),Z5565,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),Z7135,(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,(R u57 (R u53 Z2518 53) 57),Z3868⟩,⟨⟨Z670,Z6731,Z670,Z670⟩,⟨(R u53 Z1879 53),Z7299,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2843 117),(R Z4615 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4935 u79 79) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),Z6902,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2081 u112 112),Z7501,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3385⟩,⟨⟨Z289,(R Z5289 u124 124),Z289,Z289⟩,⟨Z1231,Z7049,Z1231,Z1231⟩,⟨(R u48 Z2363 48),Z7810,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3632⟩,⟨⟨(R u4 Z554 4),(R Z5707 u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1659,Z7182,Z1659,Z1659⟩,Z2669,(R Z4046 u78 78)⟩,⟨⟨(R Z729 u31 31),Z6749,(R Z729 u31 31),(R Z729 u31 31)⟩,⟨Z1939,Z7339,Z1939,Z1939⟩,Z2904,(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5011 u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1108,Z6924,Z1108,Z1108⟩,⟨Z2189,Z7576,Z2189,Z2189⟩,Z3451⟩,⟨⟨(R u4 Z340 4),(R Z5359 u90 90),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1375,Z7071,Z1375,Z1375⟩,Z2414,Z3689⟩,⟨⟨(R u68 Z590 68),(R Z5794 u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1788,Z7217,Z1788,Z1788⟩,(R u53 Z2731 53),Z4194⟩,⟨⟨Z882,Z6782,Z882,Z882⟩,⟨Z1970,Z7393,Z1970,Z1970⟩,(R u57 Z3012 57),(R Z4764 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5057 u90 90),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1150 u31 31),Z6949,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2242,Z7649,Z2242,Z2242⟩,Z3500⟩,⟨⟨(R u68 Z378 68),(R Z5429 u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u95 Z1475 95),Z7107,(R u95 Z1475 95),(R u95 Z1475 95)⟩,(R u48 Z2461 48),Z3762⟩,⟨⟨Z654,(R Z5864 u126 126),Z654,Z654⟩,⟨(R u4 Z1833 4),Z7254,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2761 53),(R Z4364 u126 126)⟩,⟨⟨Z958,Z6823,Z958,Z958⟩,⟨Z2007,Z7429,Z2007,Z2007⟩,(R Z3237 u31 31),(R Z4822 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4892 u78 78) u114 114) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),Z6878,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u48 Z2044 48),Z7470,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3353⟩,⟨⟨Z249,(R Z5188 u126 126),Z249,Z249⟩,⟨(R Z1203 u32 32),Z7009,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2342 u105 105) u125 125),Z7754,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3582⟩,⟨⟨Z514,(R Z5581 u124 124),Z514,Z514⟩,⟨(R u96 (R u95 Z1584 95) 96),Z7154,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,Z2623,Z3876⟩,⟨⟨Z676,Z6735,Z676,Z676⟩,⟨(R u117 Z1903 117),Z7304,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2847 117),(R Z4678 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4949 u79 79) u90 90) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),Z6907,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u57 Z2102 57),Z7509,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3413⟩,⟨⟨Z303,(R (R Z5310 u124 124) u126 126),Z303,Z303⟩,⟨Z1291,Z7055,Z1291,Z1291⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z7835,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,Z3642⟩,⟨⟨(R u4 Z561 4),Z5724,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1698 65),Z7189,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2698,(R Z4106 u79 79)⟩,⟨⟨Z759,Z6765,Z759,Z759⟩,⟨Z1952,Z7349,Z1952,Z1952⟩,(R Z2909 u128 128),(R (R Z4734 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5032 u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1118,Z6932,Z1118,Z1118⟩,⟨Z2207,Z7593,Z2207,Z2207⟩,Z3463⟩,⟨⟨(R u4 Z347 4),(R (R Z5371 u90 90) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1415 u32 32),Z7076,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2438,Z3725⟩,⟨⟨Z602,(R Z5812 u126 126),Z602,Z602⟩,⟨Z1799,Z7232,Z1799,Z1799⟩,(R u117 Z2737 117),Z4238⟩,⟨⟨(R Z911 u90 90),Z6788,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1974,Z7401,Z1974,Z1974⟩,(R u64 Z3059 64),(R (R Z4781 u78 78) u124 124)⟩⟩,⟨⟨⟨Z175,(R Z5074 u90 90),Z175,Z175⟩,⟨(R Z1155 u31 31),Z6961,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u48 Z2261 48),Z7671,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3506⟩,⟨⟨(R u1 Z389 1),(R (R Z5496 u114 114) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1500,Z7114,Z1500,Z1500⟩,(R u48 Z2465 48),Z3789⟩,⟨⟨Z658,(R Z5870 u124 124),Z658,Z658⟩,⟨(R u4 Z1838 4),Z7279,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2789 117),(R Z4398 u114 114)⟩,⟨⟨Z967,Z6827,Z967,Z967⟩,⟨Z2012,Z7434,Z2012,Z2012⟩,(R u64 (R u48 Z3267 48) 64),(R Z4841 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4855 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),Z6843,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2025,Z7447,Z2025,Z2025⟩,(R u64 (R u48 Z3278 48) 64)⟩,⟨⟨(R u65 Z206 65),(R (R Z5085 u90 90) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u95 Z1166 95),Z6978,(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨Z2295,Z7685,Z2295,Z2295⟩,Z3543⟩,⟨⟨(R u65 Z424 65),(R Z5508 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1509,Z7124,Z1509,Z1509⟩,(R u64 (R u48 Z2470 48) 64),Z3823⟩,⟨⟨Z663,Z6715,Z663,Z663⟩,⟨(R u68 Z1857 68),Z7288,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2820 53),(R Z4490 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4901 u78 78) u124 124) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z6889,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2066,Z7477,Z2066,Z2066⟩,Z3373⟩,⟨⟨Z270,(R (R Z5205 u90 90) u124 124),Z270,Z270⟩,⟨Z1212,Z7031,Z1212,Z1212⟩,⟨(R u48 Z2350 48),Z7760,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3591⟩,⟨⟨(R Z540 u79 79),Z5662,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z7167,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,Z2649,Z3885⟩,⟨⟨Z712,Z6741,Z712,Z712⟩,⟨(R u117 Z1913 117),Z7322,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u64 Z2879 64),(R Z4692 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4976 u79 79) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,Z6913,Z1087,Z1087⟩,⟨(R u106 Z2177 106),Z7526,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3422⟩,⟨⟨(R Z329 u79 79),(R Z5329 u90 90),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1310 u58 58),Z7063,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u48 Z2405 48),Z7844,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3651⟩,⟨⟨(R u68 Z577 68),(R Z5745 u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1738 u42 42),Z7196,(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R (R Z2716 u114 114) u124 124),Z4122⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z6773,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨Z1962,Z7360,Z1962,Z1962⟩,(R u57 Z2928 57),(R (R Z4746 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5048 u79 79) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1123,Z6939,Z1123,Z1123⟩,⟨Z2222,Z7639,Z2222,Z2222⟩,Z3472⟩,⟨⟨(R u68 Z365 68),(R (R Z5395 u90 90) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1444 u90 90) u124 124),Z7084,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,(R (R Z2450 u79 79) u112 112),Z3733⟩,⟨⟨Z645,(R Z5830 u126 126),Z645,Z645⟩,⟨Z1816,Z7243,Z1816,Z1816⟩,(R u117 Z2751 117),(R (R Z4302 u90 90) u124 124)⟩,⟨⟨Z922,Z6798,Z922,Z922⟩,⟨Z1986,Z7418,Z1986,Z1986⟩,(R Z3076 u58 58),(R (R (R Z4796 u78 78) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4875 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),Z6860,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2029,Z7451,Z2029,Z2029⟩,Z3323⟩,⟨⟨(R u65 Z213 65),(R Z5099 u124 124),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1174,Z6985,Z1174,Z1174⟩,⟨Z2319,Z7694,Z2319,Z2319⟩,Z3550⟩,⟨⟨(R Z462 u42 42),(R Z5556 u124 124),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1519,Z7132,Z1519,Z1519⟩,(R u64 (R u48 Z2474 48) 64),Z3860⟩,⟨⟨Z667,Z6721,Z667,Z667⟩,⟨(R u68 Z1863 68),Z7295,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2834 117),(R Z4546 u126 126)⟩⟩,⟨⟨⟨Z35,(R Z4907 u79 79),Z35,Z35⟩,⟨Z1023,Z6897,Z1023,Z1023⟩,⟨(R Z2078 u112 112),Z7484,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3380⟩,⟨⟨(R Z279 u78 78),(R Z5233 u126 126),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1224,Z7041,Z1224,Z1224⟩,⟨Z2357,Z7803,Z2357,Z2357⟩,Z3596⟩,⟨⟨Z546,(R Z5685 u126 126),Z546,Z546⟩,⟨(R u96 (R u95 Z1640 95) 96),Z7177,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,Z2666,(R (R Z4041 u78 78) u126 126)⟩,⟨⟨Z720,Z6745,Z720,Z720⟩,⟨Z1924,Z7333,Z1924,Z1924⟩,Z2897,(R (R Z4722 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5004 u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,Z6920,Z1103,Z1103⟩,⟨(R u122 (R u106 Z2181 106) 122),Z7561,(R u122 (R u106 Z2181 106) 122),(R u122 (R u106 Z2181 106) 122)⟩,Z3428⟩,⟨⟨Z334,(R (R Z5338 u90 90) u126 126),Z334,Z334⟩,⟨(R Z1364 u31 31),Z7068,(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u48 Z2409 48),Z3683⟩,⟨⟨(R u68 Z586 68),(R Z5751 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1770,Z7200,Z1770,Z1770⟩,(R u53 Z2725 53),(R Z4182 u126 126)⟩,⟨⟨(R u65 Z849 65),Z6777,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1966,Z7385,Z1966,Z1966⟩,(R u57 Z3003 57),(R (R Z4752 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5054 u79 79) u124 124) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1128,Z6943,Z1128,Z1128⟩,⟨(R (R Z2238 u105 105) u123 123),Z7646,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3493⟩,⟨⟨(R u68 Z372 68),(R (R Z5416 u90 90) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1471 u31 31),Z7093,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u48 Z2458 48),Z3739⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5855 u114 114) u126 126),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u4 Z1827 4),Z7251,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2758 53),Z4354⟩,⟨⟨Z940,Z6808,Z940,Z940⟩,⟨Z2003,Z7423,Z2003,Z2003⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4811 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4882 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),Z6871,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u48 Z2035 48),Z7466,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3341⟩,⟨⟨Z228,(R Z5146 u126 126),Z228,Z228⟩,⟨Z1185,Z6995,Z1185,Z1185⟩,⟨Z2325,Z7743,Z2325,Z2325⟩,Z3575⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5575 u114 114) u126 126),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 (R u95 Z1580 95) 96),Z7146,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,Z2576,Z3873⟩,⟨⟨Z671,Z6732,Z671,Z671⟩,⟨(R u53 Z1885 53),Z7301,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2844 117),(R Z4626 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4938 u79 79) u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1053 117),Z6904,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2082 u112 112),Z7502,(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3386⟩,⟨⟨Z290,(R Z5290 u126 126),Z290,Z290⟩,⟨(R u57 Z1239 57),Z7050,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2364 48),Z7812,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3633⟩,⟨⟨(R u4 Z555 4),Z5717,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1663 1),Z7184,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2671,(R Z4050 u79 79)⟩,⟨⟨(R Z730 u31 31),Z6754,(R Z730 u31 31),(R Z730 u31 31)⟩,⟨Z1942,Z7340,Z1942,Z1942⟩,(R Z2906 u128 128),(R Z4730 u126 126)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5021 u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1110,Z6926,Z1110,Z1110⟩,⟨Z2194,Z7578,Z2194,Z2194⟩,Z3456⟩,⟨⟨(R u4 Z341 4),(R Z5364 u90 90),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u95 Z1384 95),Z7072,(R u95 Z1384 95),(R u95 Z1384 95)⟩,Z2416,Z3718⟩,⟨⟨(R u68 Z592 68),Z5795,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1789,Z7221,Z1789,Z1789⟩,(R u53 Z2732 53),Z4198⟩,⟨⟨Z885,Z6783,Z885,Z885⟩,⟨Z1971,Z7398,Z1971,Z1971⟩,(R u57 Z3013 57),(R (R Z4765 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5065,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1151 u31 31),Z6952,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u48 Z2247 48),Z7650,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3501⟩,⟨⟨(R u68 Z379 68),(R Z5461 u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u95 Z1476 95),Z7108,(R u95 Z1476 95),(R u95 Z1476 95)⟩,(R u64 (R u48 Z2462 48) 64),Z3763⟩,⟨⟨Z655,(R (R Z5866 u124 124) u126 126),Z655,Z655⟩,⟨(R u4 Z1834 4),Z7255,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2762 53),Z4366⟩,⟨⟨Z961,Z6824,Z961,Z961⟩,⟨Z2008,Z7430,Z2008,Z2008⟩,(R u95 Z3257 95),(R (R Z4823 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4895 u78 78) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),Z6879,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u48 Z2050 48),Z7472,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3355⟩,⟨⟨Z250,(R (R Z5190 u124 124) u126 126),Z250,Z250⟩,⟨(R Z1207 u32 32),Z7013,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2344 u105 105) u125 125),Z7755,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3583⟩,⟨⟨Z515,(R Z5582 u126 126),Z515,Z515⟩,⟨(R u96 (R u95 Z1586 95) 96),Z7156,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,Z2634,Z3877⟩,⟨⟨Z706,Z6736,Z706,Z706⟩,⟨(R u117 Z1905 117),Z7305,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2848 117),(R (R Z4682 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4950 u79 79) u90 90) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),Z6909,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 Z2173 106),Z7510,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z3415⟩,⟨⟨Z304,(R Z5311 u124 124),Z304,Z304⟩,⟨Z1299,Z7056,Z1299,Z1299⟩,⟨Z2401,Z7837,Z2401,Z2401⟩,Z3644⟩,⟨⟨(R u4 Z563 4),(R Z5729 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1706 u105 105) u113 113),Z7190,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,Z2699,(R Z4108 u79 79)⟩,⟨⟨(R u48 Z762 48),Z6766,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1954,Z7356,Z1954,Z1954⟩,(R Z2910 u128 128),(R (R (R Z4735 u78 78) u79 79) u90 90)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5033 u79 79) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1119,Z6934,Z1119,Z1119⟩,⟨Z2212,Z7594,Z2212,Z2212⟩,Z3464⟩,⟨⟨(R u4 Z351 4),(R Z5372 u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1419 u32 32),Z7077,(R Z1419 u32 32),(R Z1419 u32 32)⟩,Z2439,Z3726⟩,⟨⟨Z603,(R (R Z5814 u124 124) u126 126),Z603,Z603⟩,⟨Z1808,Z7234,Z1808,Z1808⟩,(R u117 Z2740 117),(R Z4242 u124 124)⟩,⟨⟨(R Z913 u114 114),Z6789,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1975,Z7403,Z1975,Z1975⟩,(R u64 Z3069 64),(R (R Z4782 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5076 u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1158,Z6964,Z1158,Z1158⟩,⟨(R Z2266 u42 42),Z7674,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3538⟩,⟨⟨(R u1 Z392 1),(R Z5503 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1505,Z7115,Z1505,Z1505⟩,(R u64 (R u48 Z2466 48) 64),Z3792⟩,⟨⟨Z659,(R Z5871 u126 126),Z659,Z659⟩,⟨(R u68 Z1848 68),Z7280,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2807 53),Z4406⟩,⟨⟨Z968,Z6829,Z968,Z968⟩,⟨Z2013,Z7439,Z2013,Z2013⟩,(R u64 (R u48 Z3270 48) 64),(R (R Z4846 u78 78) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22363 ok22363)
