import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s22056 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1135026961187028997) (lf 155653) (lf 155653)) (node (lf 8707655931444491223180) (lf 1008905281033994292) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008925627905540248) (lf 1044916486940721166) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 114852565098911132447113276)) (node (node (lf 112711552835723) (lf 138546787041308) (lf 112711552835723) (lf 112711552835723)) (node (lf 33539064438813) (lf 1117012562409111610) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025162959) (lf 828759098391986224) (lf 123710025162959) (lf 123710025162959)) (lf 3408183)) (node (node (lf 12416393367) (lf 9297969755648862617644) (lf 12416393367) (lf 12416393367)) (node (lf 15638077641) (lf 117656200593492) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 6789149504627947126816) (lf 893027) (lf 893027)) (lf 3449251)) (node (node (lf 10773132748219717271556) (lf 1008918473160097838) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6510223437) (lf 1130524463487221792) (lf 6510223437) (lf 6510223437)) (node (lf 111830139851395718072385586) (lf 8560289163674697580624) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 98959939239941))) (node (node (node (lf 1597603) (lf 1135043453861691399) (lf 1597603) (lf 1597603)) (node (lf 3691421747) (lf 1008918473160097846) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029609626) (lf 7305703364793423233038) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 991329)) (node (node (lf 2214731791) (lf 1117004865827602460) (lf 2214731791) (lf 2214731791)) (node (lf 1515681) (lf 963882476215369804) (lf 1515681) (lf 1515681)) (node (lf 6510288977) (lf 999902481302143036) (lf 6510288977) (lf 6510288977)) (lf 3440973)) (node (node (lf 18143888236557) (lf 1135001672419328044) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535388921925) (lf 9298140915524447191126) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958059) (lf 7969840204539308245024) (lf 1958059) (lf 1958059)) (lf 138547525812229)) (node (node (lf 126455045701766) (lf 1135024762163740718) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107619411) (lf 675621317361451020) (lf 6107619411) (lf 6107619411)) (lf 8389566517) (lf 123154362794038))) (node (node (node (lf 1630343) (lf 1008900880973791260) (lf 1630343) (lf 1630343)) (node (lf 6936804533563976614036) (lf 1135033558256894006) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332555767837) (lf 999881590581215254) (lf 53332555767837) (lf 53332555767837)) (lf 3162391)) (node (node (lf 7674638256168252850316) (lf 8456405020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1630279) (lf 981896877409255500) (lf 1630279) (lf 1630279)) (node (lf 1013431976446263456) (lf 7674566193072293806102) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391835)) (node (node (lf 1319063) (lf 9150548925446248644652) (lf 1319063) (lf 1319063)) (node (lf 130306960629901) (lf 9298276025712291807322) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 8117360116132747804708) (lf 1957999) (lf 1957999)) (lf 138547525812252)) (node (node (lf 12416524453) (lf 1008905279020384308) (lf 12416524453) (lf 12416524453)) (node (lf 103367511405016791359471638) (lf 5903651734897633214476) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7986798679) (lf 8926511162))) (node (node (node (lf 1138699) (lf 8456093724) (lf 1138699) (lf 1138699)) (node (lf 12416622745) (lf 113258154016826) (lf 12416622745) (lf 12416622745)) (node (lf 138553499295948) (lf 846764700808478752) (lf 138553499295948) (lf 138553499295948)) (lf 3375405)) (node (node (lf 98966248267908) (lf 1117019159478976540) (lf 98966248267908) (lf 98966248267908)) (node (lf 8486466157489704943750) (lf 963883578411368526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805324288167) (lf 6936696432321592819738) (lf 135805324288167) (lf 135805324288167)) (lf 3441003)) (node (node (lf 1319065) (lf 1008905279020367918) (lf 1319065) (lf 1319065)) (node (lf 131405666967751) (lf 1130524462145044492) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315726417) (lf 8560280138883256778800) (lf 7315726417) (lf 7315726417)) (lf 1035922481221517356)) (node (node (lf 90673421238059478307651596) (lf 9298086853637220974644) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1777753) (lf 8117459182130410602508) (lf 1777753) (lf 1777753)) (lf 136905641238713) (lf 113258758389838)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035951066443415557) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 1135006070600597556) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794139) (lf 7674521152677973508110) (lf 1794139) (lf 1794139)) (lf 1139548161054703836)) (node (node (lf 7527046280383705464964) (lf 117653516009500) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 68723570810925) (lf 1117015860944044090) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967070935) (lf 972874286468104240) (lf 14967070935) (lf 14967070935)) (lf 3227961)) (node (node (lf 14563877013) (lf 981879282806997036) (lf 14563877013) (lf 14563877013)) (node (lf 6107537483) (lf 119855223881812) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 8191102054232423186464) (lf 909387) (lf 909387)) (lf 3416479)) (node (node (lf 12148056227) (lf 1008919572671741998) (lf 12148056227) (lf 12148056227)) (node (lf 123709085573321) (lf 1130524465097834552) (lf 123709085573321) (lf 123709085573321)) (lf 2007219) (lf 981883680853491717))) (node (node (node (lf 565253) (lf 136348502573176) (lf 565253) (lf 565253)) (node (lf 12148170899) (lf 113258154016822) (lf 12148170899) (lf 12148170899)) (node (lf 53332555817045) (lf 7674728318260832927758) (lf 53332555817045) (lf 53332555817045)) (lf 3514795)) (node (node (lf 3288473613) (lf 963883575726948380) (lf 3288473613) (lf 3288473613)) (node (lf 4765294659) (lf 1135019264605585484) (lf 4765294659) (lf 4765294659)) (node (lf 106389051217826615441096736) (lf 990900779605524550) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3457359)) (node (node (lf 51129237069837) (lf 8265060173910305767468) (lf 51129237069837) (lf 51129237069837)) (node (lf 100344827939109294114947084) (lf 1008923972731666518) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1024109) (lf 8117459193125526880288) (lf 1024109) (lf 1024109)) (lf 9060073500)) (node (node (lf 3825541159) (lf 1135026961187029038) (lf 3825541159) (lf 3825541159)) (node (lf 14698569923) (lf 747678911399510028) (lf 14698569923) (lf 14698569923)) (lf 16712114357) (lf 9060728886))) (node (node (node (lf 1384583) (lf 94566456066076) (lf 1384583) (lf 1384583)) (node (lf 9002857885867424645268) (lf 138546921832502) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 68725718556749) (lf 792718206745051162) (lf 68725718556749) (lf 68725718556749)) (lf 3375389)) (node (node (lf 10403094675) (lf 1117010363385823260) (lf 10403094675) (lf 10403094675)) (node (lf 113812943986883) (lf 1008918475173527628) (lf 113812943986883) (lf 113812943986883)) (node (lf 811043) (lf 6789149499130388987926) (lf 811043) (lf 811043)) (lf 3539291)) (node (node (lf 1269911) (lf 8486484153190006341676) (lf 1269911) (lf 1269911)) (node (lf 8707854109071898132620) (lf 1035951068054077536) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909359) (lf 6789194543922755797030) (lf 909359) (lf 909359)) (lf 9060728860)) (node (node (lf 15637881001) (lf 98961684119604) (lf 15637881001) (lf 15637881001)) (node (lf 119311441748119) (lf 6936696424625011425292) (lf 119311441748119) (lf 119311441748119)) (lf 16712130775) (lf 981896874993221637))) (node (node (node (lf 10403029131) (lf 963869282075574300) (lf 10403029131) (lf 10403029131)) (node (lf 16711622825) (lf 126450682986554) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701915) (lf 990879888884596768) (lf 69825498701915) (lf 69825498701915)) (lf 3522861)) (node (node (lf 10256777044238889312262) (lf 136347898544156) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 5436416069) (lf 9298167932724164952142) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365787996326) (lf 6789194537325686030362) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3285391)) (node (node (lf 1843361) (lf 119852807667758) (lf 1843361) (lf 1843361)) (node (lf 131405532684431) (lf 137998776827926) (lf 131405532684431) (lf 131405532684431)) (node (lf 860209) (lf 8117540271112959230008) (lf 860209) (lf 860209)) (lf 94566926499884)) (node (node (lf 97318390292621) (lf 98964502904884) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769429) (lf 8191345237617185357836) (lf 66526963769429) (lf 66526963769429)) (lf 1121531563521933496) (lf 136347495596037)))) (node (node (node (node (lf 1138823) (lf 123154363039840) (lf 1138823) (lf 1138823)) (node (lf 1450033) (lf 123151745237046) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357895706) (lf 7674566188674247294990) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8523800671)) (node (node (lf 9961448974183116652550) (lf 136347495383068) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16980091061) (lf 1135033558256894010) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 846777894948012088) (lf 1843297) (lf 1843297)) (lf 3440955)) (node (node (lf 7969822190145161576596) (lf 94566456148012) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14698520779) (lf 123153758814292) (lf 14698520779) (lf 14698520779)) (node (lf 614443) (lf 7969786161343779700768) (lf 614443) (lf 614443)) (lf 3539325)) (node (node (lf 6641602578041397330052) (lf 119852807913518) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1008921229322191048) (lf 999917871176597592) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2056403) (lf 1135006070465789957))) (node (node (node (lf 1613957) (lf 94561087356956) (lf 1613957) (lf 1613957)) (node (lf 11363716799950966136882) (lf 1135024762163740726) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51133398294605) (lf 8191345238716696985614) (lf 51133398294605) (lf 51133398294605)) (lf 3227913)) (node (node (lf 5436219409) (lf 1135020364117164060) (lf 5436219409) (lf 5436219409)) (node (lf 13624729795) (lf 8486466156383682871372) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 1044949472692207696) (lf 123710025113761) (lf 123710025113761)) (lf 3473749)) (node (node (lf 51131384602653) (lf 9298086849239174463532) (lf 51131384602653) (lf 51131384602653)) (node (lf 114912724082829) (lf 1117010363788755030) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389500973) (lf 8117504229121800667168) (lf 8389500973) (lf 8389500973)) (lf 112155286536197)) (node (node (lf 3825606697) (lf 123153758814254) (lf 3825606697) (lf 3825606697)) (node (lf 12544308438262711230546) (lf 891794099475628044) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 2023543) (lf 119852807700485))) (node (node (node (lf 1384581) (lf 113254932529180) (lf 1384581) (lf 1384581)) (node (lf 11437512781245968695318) (lf 1008918473160097850) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 123709890977997) (lf 936833394821169178) (lf 123709890977997) (lf 123709890977997)) (lf 3178785)) (node (node (lf 14161207443) (lf 1035947767908483100) (lf 14161207443) (lf 14161207443)) (node (lf 118211393151171) (lf 1117004866230616140) (lf 118211393151171) (lf 118211393151171)) (node (lf 129757942939812) (lf 7674638250666331865110) (lf 129757942939812) (lf 129757942939812)) (lf 3440993)) (node (node (lf 1237135) (lf 9150593961442522431532) (lf 1237135) (lf 1237135)) (node (lf 52232238784527) (lf 9298276032309361573990) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735119) (lf 7231952435987167510576) (lf 8523735119) (lf 8523735119)) (lf 94566925910060)) (node (node (lf 3959808043) (lf 1035926877187293236) (lf 3959808043) (lf 3959808043)) (node (lf 119311441649815) (lf 6494001588452941152268) (lf 119311441649815) (lf 119311441649815)) (lf 66528440164409) (lf 1135019265209892940))) (node (node (node (lf 11476885643) (lf 1135006070465789980) (lf 11476885643) (lf 11476885643)) (node (lf 11585104750433446281242) (lf 981902372551442490) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 52232909938767) (lf 882795696850763812) (lf 52232909938767) (lf 52232909938767)) (lf 3522863)) (node (node (lf 963853893275631750) (lf 1135001672419229740) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13490512069) (lf 1035941172449427534) (lf 13490512069) (lf 13490512069)) (node (lf 8121032807) (lf 8117396139432208695322) (lf 8121032807) (lf 8121032807)) (lf 3359091)) (node (node (lf 11208532131) (lf 119852807700526) (lf 11208532131) (lf 11208532131)) (node (lf 8781650092566125265038) (lf 127553281785955) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 958563) (lf 8117504244514963456060) (lf 958563) (lf 958563)) (lf 138546786975749)) (node (node (lf 130304007577765) (lf 963869284760207412) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709622509769) (lf 747678911533727758) (lf 123709622509769) (lf 123709622509769)) (lf 1121530463204868280) (lf 8926511188)))) (node (node (node (node (lf 1335435) (lf 126452293746693) (lf 1335435) (lf 1335435)) (node (lf 11879686313) (lf 8456192054) (lf 11879686313) (lf 11879686313)) (node (lf 121510733439131) (lf 8560009904213916385294) (lf 121510733439131) (lf 121510733439131)) (lf 8523817057)) (node (node (lf 13892706443) (lf 963882476215304220) (lf 13892706443) (lf 13892706443)) (node (lf 1548473) (lf 138546921832506) (lf 1548473) (lf 1548473)) (node (lf 6510338129) (lf 999900282278887480) (lf 6510338129) (lf 6510338129)) (lf 3350935)) (node (node (lf 50031738707979) (lf 981879282807029804) (lf 50031738707979) (lf 50031738707979)) (node (lf 13893197963) (lf 136347898544212) (lf 13893197963) (lf 13893197963)) (node (lf 1941707) (lf 7674674284960909033504) (lf 1941707) (lf 1941707)) (lf 3473791)) (node (node (lf 127004935774371) (lf 8456405038) (lf 127004935774371) (lf 127004935774371)) (node (lf 1008921229187940496) (lf 5534662810227242549260) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8389599349) (lf 98964973010996))) (node (node (node (lf 581639) (lf 927836086473162780) (lf 581639) (lf 581639)) (node (lf 103915996995749) (lf 1035951066443415606) (lf 103915996995749) (lf 103915996995749)) (node (lf 51133398229021) (lf 792716007721795606) (lf 51133398229021) (lf 51133398229021)) (lf 3211535)) (node (node (lf 11879456909) (lf 123151745450012) (lf 11879456909) (lf 11879456909)) (node (lf 46734412161093) (lf 8265123241897275113548) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 1044956069761974364) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178841)) (node (node (lf 10478164998020038606860) (lf 1116987273641623596) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 130306960662733) (lf 9298167939321234718810) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941677) (lf 8191327234213792120864) (lf 1941677) (lf 1941677)) (lf 126450682527749)) (node (node (lf 11879653543) (lf 136347898544174) (lf 11879653543) (lf 11879653543)) (node (lf 1761367) (lf 999880490532716556) (lf 1761367) (lf 1761367)) (lf 8121147447) (lf 138546787074053))) (node (node (node (lf 1384601) (lf 123151745138716) (lf 1384601) (lf 1384601)) (node (lf 66524279136309) (lf 112158642372666) (lf 66524279136309) (lf 66524279136309)) (node (lf 1135030266232520908) (lf 1044919785878257690) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3326241)) (node (node (lf 810731505810817156) (lf 1035951066443415580) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7896134315035445444742) (lf 1135020364117213262) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563847118798918) (lf 7674692293861860409366) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457383)) (node (node (lf 1318945) (lf 1035922480751755308) (lf 1318945) (lf 1318945)) (node (lf 100949364644900102929465414) (lf 81373256507404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040902862) (lf 7305793455477668479024) (lf 16040902862) (lf 16040902862)) (lf 94563637493765)) (node (node (lf 94569476931722) (lf 7896125296833490157620) (lf 94569476931722) (lf 94569476931722)) (node (lf 9076798002144061571222) (lf 7674638245168773726220) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905775456473) (lf 1008919575289135182))) (node (node (node (lf 42334217805837) (lf 117653515976732) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548349) (lf 1135024762163740730) (lf 1548349) (lf 1548349)) (node (lf 12913153249393756520526) (lf 846767999343362086) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3424565)) (node (node (lf 3825475609) (lf 7527082324569524437036) (lf 3825475609) (lf 3825475609)) (node (lf 14027399365) (lf 1008923970718318676) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915945) (lf 7969930273233320935450) (lf 136904835915945) (lf 136904835915945)) (lf 3506547)) (node (node (lf 12013887651) (lf 138546787074094) (lf 12013887651) (lf 12013887651)) (node (lf 5436465229) (lf 1130524462816133142) (lf 5436465229) (lf 5436465229)) (node (lf 974899) (lf 8117540284307098763344) (lf 974899) (lf 974899)) (lf 8456093701)) (node (node (lf 130304812884133) (lf 981883683269722164) (lf 130304812884133) (lf 130304812884133)) (node (lf 136903762043033) (lf 882786900355088398) (lf 136903762043033) (lf 136903762043033)) (lf 1007675) (lf 117656200593413))))) (node (node (node (node (node (lf 155659) (lf 119855223881733) (lf 155659) (lf 155659)) (node (lf 8707709974640019669132) (lf 9298194940028278063156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1117015867454570648) (lf 5903633721598635327502) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 139104664527069)) (node (node (lf 112711552868493) (lf 8456159260) (lf 112711552868493) (lf 112711552868493)) (node (lf 68723570860077) (lf 1135026961187029050) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321431) (lf 846773496901500976) (lf 15101321431) (lf 15101321431)) (lf 3424567)) (node (node (lf 14563877015) (lf 810742499382820908) (lf 14563877015) (lf 14563877015)) (node (lf 15638143177) (lf 1008926169741606996) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 7674593220167616217120) (lf 893003) (lf 893003)) (lf 3187075)) (node (node (lf 95119098552483) (lf 1117004865827602478) (lf 95119098552483) (lf 95119098552483)) (node (lf 114912858317001) (lf 1130531060557086752) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023669) (lf 8191345279398627213400) (lf 2023669) (lf 2023669)) (lf 918833285130780677))) (node (node (node (lf 7158066364012550996100) (lf 1135043454599921784) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959857203) (lf 1135019264605519926) (lf 3959857203) (lf 3959857203)) (node (lf 9224362949183415074970) (lf 7674638246268285353998) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1729451534465302624)) (node (node (lf 3288473615) (lf 1135019264605519900) (lf 3288473615) (lf 3288473615)) (node (lf 1450145) (lf 981896874993287244) (lf 1450145) (lf 1450145)) (node (lf 53332287299617) (lf 1044938477575929916) (lf 53332287299617) (lf 53332287299617)) (lf 3457357)) (node (node (lf 33537319477275) (lf 94566456180780) (lf 33537319477275) (lf 33537319477275)) (node (lf 51132727140365) (lf 981902374967394390) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056395) (lf 8117414157129253093408) (lf 2056395) (lf 2056395)) (lf 9060728837)) (node (node (lf 1384489) (lf 117656200593454) (lf 1384489) (lf 1384489)) (node (lf 14698602707) (lf 693635715870965772) (lf 14698602707) (lf 14698602707)) (lf 7852433461) (lf 138546787041285))) (node (node (node (lf 79791760605869320014184452) (lf 1035922479140667420) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 9002857885867424759972) (lf 126452293746742) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057741) (lf 1044917586855002134) (lf 68725987057741) (lf 68725987057741)) (lf 3227927)) (node (node (lf 1204243) (lf 981902372551442460) (lf 1204243) (lf 1204243)) (node (lf 56630687899719) (lf 8486511192379956658252) (lf 56630687899719) (lf 56630687899719)) (node (lf 1013430876934635680) (lf 7969714098252183502870) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3440987)) (node (node (lf 1319055) (lf 9298122878036193493036) (lf 1319055) (lf 1319055)) (node (lf 8707854109071898132676) (lf 1117012562812010586) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909415) (lf 7674728330355460833316) (lf 909415) (lf 909415)) (lf 8455946245)) (node (node (lf 15637749925) (lf 1135006070465806388) (lf 15637749925) (lf 15637749925)) (node (lf 103367511432038389123694614) (lf 6936669403027247153164) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 7986798647) (lf 9060728890))) (node (node (node (lf 1006739467) (lf 98959670804508) (lf 1006739467) (lf 1006739467)) (node (lf 16711622837) (lf 117653516222522) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 891800697082265632) (lf 1826911) (lf 1826911)) (lf 3440941)) (node (node (lf 1237015) (lf 1135033558256893980) (lf 1237015) (lf 1237015)) (node (lf 4899528773) (lf 9150566958536455831630) (lf 4899528773) (lf 4899528773)) (node (lf 128108608413863) (lf 8117288053041151606810) (lf 128108608413863) (lf 128108608413863)) (lf 3457387)) (node (node (lf 15100813465) (lf 1135006070465789998) (lf 15100813465) (lf 15100813465)) (node (lf 114912858267791) (lf 999876089734742028) (lf 114912858267791) (lf 114912858267791)) (node (lf 893009) (lf 8560289146082511536176) (lf 893009) (lf 893009)) (lf 1116987274514333740)) (node (node (lf 90673421238057828838834188) (lf 963869282075836468) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53332287348821) (lf 8191246158425383026700) (lf 53332287348821) (lf 53332287348821)) (lf 136905641107641) (lf 119852807913477)))) (node (node (node (node (lf 1138821) (lf 1135030259721961477) (lf 1138821) (lf 1138821)) (node (lf 11142328842871013457958) (lf 112155286782006) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 52232909840411) (lf 8117261024846317568014) (lf 52232909840411) (lf 52232909840411)) (lf 1139548161054703804)) (node (node (lf 918828891447050372) (lf 119852807700508) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 68723570810909) (lf 1135030259721961530) (lf 68723570810909) (lf 68723570810909)) (node (lf 14967070927) (lf 990888684977618992) (lf 14967070927) (lf 14967070927)) (lf 3309881)) (node (node (lf 12416458905) (lf 1008900880973873196) (lf 12416458905) (lf 12416458905)) (node (lf 6107553867) (lf 1035951066443415636) (lf 6107553867) (lf 6107553867)) (node (lf 909355) (lf 6789194540624220913696) (lf 909355) (lf 909355)) (lf 3441021)) (node (node (lf 11611218085) (lf 1117005965339246638) (lf 11611218085) (lf 11611218085)) (node (lf 123709085573265) (lf 972880880249536572) (lf 123709085573265) (lf 123709085573265)) (lf 2056439) (lf 1008905279020367877))) (node (node (node (lf 1155205) (lf 138546921832453) (lf 1155205) (lf 1155205)) (node (lf 98968060313746) (lf 119852807913526) (lf 98968060313746) (lf 98968060313746)) (node (lf 53332555817037) (lf 8117459183229922230286) (lf 53332555817037) (lf 53332555817037)) (lf 3547567)) (node (node (lf 5435957261) (lf 981897974504865820) (lf 5435957261) (lf 5435957261)) (node (lf 13356277955) (lf 112158642438220) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212121) (lf 999907978860281926) (lf 123710025212121) (lf 123710025212121)) (lf 3375445)) (node (node (lf 51131384569883) (lf 918828890439909420) (lf 51131384569883) (lf 51131384569883)) (node (lf 100344827939107644646129676) (lf 9298194958719975735382) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893005) (lf 8191246169420499304480) (lf 893005) (lf 893005)) (lf 98959536390149)) (node (node (lf 7046766631) (lf 119855223881774) (lf 7046766631) (lf 7046766631)) (node (lf 14698569875) (lf 792714907673296908) (lf 14698569875) (lf 14698569875)) (lf 2072821) (lf 112155286781957))) (node (node (node (lf 1646727) (lf 98959536537628) (lf 1646727) (lf 1646727)) (node (lf 31339772698647) (lf 112155823800378) (lf 31339772698647) (lf 31339772698647)) (node (lf 51132995575837) (lf 828747003764080666) (lf 51132995575837) (lf 51132995575837)) (lf 3440925)) (node (node (lf 12013707411) (lf 1135024762163740700) (lf 12013707411) (lf 12013707411)) (node (lf 118211393167559) (lf 9298194953222417596492) (lf 118211393167559) (lf 118211393167559)) (node (lf 15637979301) (lf 7674593214670058078230) (lf 15637979301) (lf 15637979301)) (lf 3162463)) (node (node (lf 1269903) (lf 9150566939844758159404) (lf 1269903) (lf 1269903)) (node (lf 8707854109071898083468) (lf 9298276029010826690656) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 8560081975002093977638) (lf 8523735143) (lf 8523735143)) (lf 94566925844524)) (node (node (lf 8560118009301034123428) (lf 963869282075623476) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122610110881991) (lf 7674566187574735667212) (lf 122610110881991) (lf 122610110881991)) (lf 16577781975) (lf 1008918473160097797))) (node (node (node (lf 11476770955) (lf 981883680853491740) (lf 11476770955) (lf 11476770955)) (node (lf 16711622809) (lf 136347495596090) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001999) (lf 999887088139354144) (lf 53332690001999) (lf 53332690001999)) (lf 3408175)) (node (node (lf 118207768879251) (lf 138546921832476) (lf 118207768879251) (lf 118207768879251)) (node (lf 5973286981) (lf 1008919574685155406) (lf 5973286981) (lf 5973286981)) (node (lf 1108013067185733798) (lf 7674638252865355120666) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3457393)) (node (node (lf 15100813457) (lf 138546787041326) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092566125297862) (lf 101165002678328) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7047094321) (lf 8191345261806441168952) (lf 7047094321) (lf 7047094321)) (lf 98959536537605)) (node (node (lf 103915460059301) (lf 8043744285419708792884) (lf 103915460059301) (lf 103915460059301)) (node (lf 66526426865689) (lf 8560280119092047478796) (lf 66526426865689) (lf 66526426865689)) (lf 1121531563521802424) (lf 138546787287045)))) (node (node (node (node (lf 1204359) (lf 1135033558256893957) (lf 1204359) (lf 1204359)) (node (lf 3288719405) (lf 126450682773558) (lf 3288719405) (lf 3288719405)) (node (lf 104576584816600607743361050) (lf 7969714093854136991758) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 14093884496544902529118)) (node (node (lf 9961593089371192508422) (lf 138546787074076) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16980091053) (lf 126452293746746) (lf 16980091053) (lf 16980091053)) (node (lf 6510338141) (lf 936849887495585848) (lf 6510338141) (lf 6510338141)) (lf 3473723)) (node (node (lf 1269787) (lf 927836086473277484) (lf 1269787) (lf 1269787)) (node (lf 13758980235) (lf 1135033558256894036) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133264657432618) (lf 8117360113933724549152) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3383707)) (node (node (lf 1368103) (lf 123151745450030) (lf 1368103) (lf 1368103)) (node (lf 941365585509941392) (lf 999917872787210328) (lf 941365585509941392) (lf 941365585509941392)) (lf 1728691) (lf 1135006071070359604))) (node (node (node (lf 122887) (lf 810742494416699420) (lf 122887) (lf 122887)) (node (lf 11363716797751741530148) (lf 117656200593462) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725718605909) (lf 693636815919464470) (lf 68725718605909) (lf 68725718605909)) (lf 3260681)) (node (node (lf 9731956877) (lf 113258154016796) (lf 9731956877) (lf 9731956877)) (node (lf 14161600707) (lf 9150548943038434689100) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961617) (lf 990910675210174552) (lf 123709890961617) (lf 123709890961617)) (lf 3490133)) (node (node (lf 51131384569869) (lf 963864884029325356) (lf 51131384569869) (lf 51131384569869)) (node (lf 121509793849485) (lf 1135024762298269782) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315497005) (lf 8191291205416773091360) (lf 7315497005) (lf 7315497005)) (lf 5637373957)) (node (node (lf 7046832169) (lf 1135033558256893998) (lf 7046832169) (lf 7046832169)) (node (lf 12544308436063486623812) (lf 936830095749414924) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 8523817079) (lf 123151745236997))) (node (node (node (lf 1253521) (lf 5637521436) (lf 1253521) (lf 1253521)) (node (lf 11437512780695877238806) (lf 1035940071326974010) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 139103322218715) (lf 972862191840198682) (lf 139103322218715) (lf 139103322218715)) (lf 3211553)) (node (node (lf 12013756563) (lf 1117012562409111580) (lf 12013756563) (lf 12013756563)) (node (lf 127007486173379) (lf 1135019264740130892) (lf 127007486173379) (lf 127007486173379)) (node (lf 134155989450916) (lf 7674674279463350894614) (lf 134155989450916) (lf 134155989450916)) (lf 3514795)) (node (node (lf 1826967) (lf 9298167914032467279916) (lf 1826967) (lf 1826967)) (node (lf 52232104534087) (lf 1117019159881777254) (lf 52232104534087) (lf 52232104534087)) (node (lf 8523735087) (lf 7305739412282139934768) (lf 8523735087) (lf 8523735087)) (lf 94561892663301)) (node (node (lf 3959775243) (lf 1135006070465839156) (lf 3959775243) (lf 3959775243)) (node (lf 135804250415255) (lf 7969741114352389636108) (lf 135804250415255) (lf 135804250415255)) (lf 8121032761) (lf 1135019265344110668))) (node (node (node (lf 13624369291) (lf 98964502642716) (lf 13624369291) (lf 13624369291)) (node (lf 11585104750433446215706) (lf 1008923970718318650) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 69825364451415) (lf 990882087907852324) (lf 69825364451415) (lf 69825364451415)) (lf 3260721)) (node (node (lf 2214797335) (lf 94566456082476) (lf 2214797335) (lf 2214797335)) (node (lf 14027399367) (lf 9298276019115222040654) (lf 14027399367) (lf 14027399367)) (node (lf 7047274537) (lf 8117414153830718210074) (lf 7047274537) (lf 7047274537)) (lf 3391859)) (node (node (lf 12013838499) (lf 123151745237038) (lf 12013838499) (lf 12013838499)) (node (lf 8781650092016033906830) (lf 127553281941608) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958547) (lf 8191291220809935880252) (lf 958547) (lf 958547)) (lf 138547391594542)) (node (node (lf 103915728511117) (lf 8265123228703135580212) (lf 103915728511117) (lf 103915728511117)) (node (lf 136904298930391) (lf 792714907807514638) (lf 136904298930391) (lf 136904298930391)) (lf 1024123) (lf 9060728916)))) (node (node (node (node (lf 1597579) (lf 126452897923174) (lf 1597579) (lf 1597579)) (node (lf 11879686289) (lf 112155823800374) (lf 11879686289) (lf 11879686289)) (node (lf 121510733373595) (lf 7231862345302922264590) (lf 121510733373595) (lf 121510733373595)) (lf 1040481)) (node (node (lf 927820697673220230) (lf 981896874993221660) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1548465) (lf 927853679062138956) (lf 1548465) (lf 1548465)) (node (lf 6510338081) (lf 936852086518841404) (lf 6510338081) (lf 6510338081)) (lf 3547567)) (node (node (lf 14698111123) (lf 1008900880973905964) (lf 14698111123) (lf 14698111123)) (node (lf 14698504387) (lf 138546921832532) (lf 14698504387) (lf 14698504387)) (node (lf 1941675) (lf 7969822190140798730272) (lf 1941675) (lf 1941675)) (lf 3506559)) (node (node (lf 92370185240710) (lf 981902372551442478) (lf 92370185240710) (lf 92370185240710)) (node (lf 1728595) (lf 5903597691702104670220) (lf 1728595) (lf 1728595)) (lf 8121131093) (lf 98965107228724))) (node (node (node (lf 1171591) (lf 94563637493788) (lf 1171591) (lf 1171591)) (node (lf 103916265447573) (lf 1117015860944044086) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725718605853) (lf 828744804740825110) (lf 68725718605853) (lf 68725718605853)) (lf 3244303)) (node (node (lf 14026940557) (lf 126450682986524) (lf 14026940557) (lf 14026940557)) (node (lf 13758931139) (lf 8486484170782192386124) (lf 13758931139) (lf 13758931139)) (node (lf 8302034753247350751392) (lf 8117261029244364079126) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227993)) (node (node (lf 10478164998020239958028) (lf 94566456393772) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 121510062301325) (lf 1008926171754922074) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484301) (lf 8191345248612301635616) (lf 16980484301) (lf 16980484301)) (lf 136348502523932)) (node (node (lf 12416524455) (lf 138546921832494) (lf 12416524455) (lf 12416524455)) (node (lf 52232775720983) (lf 1044916486806503436) (lf 52232775720983) (lf 52232775720983)) (lf 8523800679) (lf 138547391594554))) (node (node (node (lf 1646745) (lf 126450682675228) (lf 1646745) (lf 1646745)) (node (lf 11511308765289750265880) (lf 1008919572671742010) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123160135155916) (lf 747685509006147616) (lf 123160135155916) (lf 123160135155916)) (lf 3195173)) (node (node (lf 83572884127876) (lf 1117015860944044060) (lf 83572884127876) (lf 83572884127876)) (node (lf 8486430125394151096454) (lf 113258154065998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798886) (lf 7969930271034297679894) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539303)) (node (node (lf 53328528777233) (lf 9298276000423524368428) (lf 53328528777233) (lf 53328528777233)) (node (lf 100949364644899552838074382) (lf 675616916563476492) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909361) (lf 8117504237917893689392) (lf 909361) (lf 909361)) (lf 981879282806915077)) (node (node (lf 1417261) (lf 8043699249423435006004) (lf 1417261) (lf 1417261)) (node (lf 9076770979996205891734) (lf 8560081960708442816524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905775456441) (lf 1135020364117164037))) (node (node (node (lf 80999653353768227677749252) (lf 119852807667740) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33539064504365) (lf 117656200593466) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025195735) (lf 936839991890935846) (lf 123710025195735) (lf 123710025195735)) (lf 3473717)) (node (node (lf 5972959257) (lf 7896017206044386557996) (lf 5972959257) (lf 5972959257)) (node (lf 14564270277) (lf 1035945568885194836) (lf 14564270277) (lf 14564270277)) (node (lf 16712016073) (lf 8560226083593100328986) (lf 16712016073) (lf 16712016073)) (lf 3539315)) (node (node (lf 801734203301724323) (lf 8456192046) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 5436465225) (lf 1130494776672829472) (lf 5436465225) (lf 5436465225)) (node (lf 811091) (lf 8191327260602071187536) (lf 811091) (lf 811091)) (lf 8926511150)) (node (node (lf 130304812884109) (lf 8486511179185817124916) (lf 130304812884109) (lf 130304812884109)) (node (lf 136904298930377) (lf 972858892902662158) (lf 136904298930377) (lf 136904298930377)) (lf 2072827) (lf 1008926172358901850))))) (node (node (node (node (node (lf 286731) (lf 119855693938778) (lf 286731) (lf 286731)) (node (lf 8707709976289488437388) (lf 9298276004821570879540) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1117012018962432152) (lf 6493929531958414721038) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 139104664395965)) (node (node (lf 774698310208405636) (lf 112155286781980) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 68723570860061) (lf 119855223881786) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321423) (lf 891809493175287856) (lf 15101321423) (lf 15101321423)) (lf 3473719)) (node (node (lf 10805780629) (lf 94561892745260) (lf 10805780629) (lf 10805780629)) (node (lf 1663051) (lf 1117012562409111636) (lf 1663051) (lf 1663051)) (node (lf 892971) (lf 7969741125347505913888) (lf 892971) (lf 892971)) (lf 3219847)) (node (node (lf 99517145063587) (lf 1135019264605519918) (lf 99517145063587) (lf 99517145063587)) (node (lf 123709085573325) (lf 1130524463889874982) (lf 123709085573325) (lf 123709085573325)) (lf 2056437) (lf 98961684070405))) (node (node (node (lf 106501) (lf 136347898544133) (lf 106501) (lf 106501)) (node (lf 3959873587) (lf 112158642372662) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956382669815962) (lf 7969786151448175050766) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260675)) (node (node (lf 5435957263) (lf 112158642372636) (lf 5435957263) (lf 5435957263)) (node (lf 12685090993) (lf 1008918473160163404) (lf 12685090993) (lf 12685090993)) (node (lf 6510288929) (lf 990899680093896772) (lf 6510288929) (lf 6510288929)) (lf 3490125)) (node (node (lf 51129505521691) (lf 918828887621337132) (lf 51129505521691) (lf 51129505521691)) (node (lf 100344827939109294114947140) (lf 8486511197877514797142) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1663147) (lf 8191201133424225517600) (lf 1663147) (lf 1663147)) (lf 94560953008133)) (node (node (lf 2751782949) (lf 1035947767908483118) (lf 2751782949) (lf 2751782949)) (node (lf 14430134467) (lf 720657313635237900) (lf 14430134467) (lf 14430134467)) (lf 16980582645) (lf 138547525812278))) (node (node (node (lf 1187975) (lf 1116987273641295900) (lf 1187975) (lf 1187975)) (node (lf 9002857885867424759956) (lf 1135043453861691446) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332555702301) (lf 720660612706992154) (lf 53332555702301) (lf 53332555702301)) (lf 3277079)) (node (node (lf 1812127763) (lf 1008923970718318620) (lf 1812127763) (lf 1812127763)) (node (lf 56630687948871) (lf 9150593979034708475980) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 8117288050842128351254) (lf 843875) (lf 843875)) (lf 3473755)) (node (node (lf 1826977) (lf 963864886713696300) (lf 1826977) (lf 1826977)) (node (lf 8117504253868195217548) (lf 1135026961321525338) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1040495) (lf 8117504231320823922724) (lf 1040495) (lf 1040495)) (lf 8926511132)) (node (node (lf 12416589993) (lf 98964502659124) (lf 12416589993) (lf 12416589993)) (node (lf 122610110882003) (lf 8117261023746805940236) (lf 122610110882003) (lf 122610110882003)) (lf 7986667575) (lf 112155823800325))) (node (node (node (lf 1812062219) (lf 98959939239964) (lf 1812062219) (lf 1812062219)) (node (lf 136901614280873) (lf 119852807913530) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332690034775) (lf 936836693356052512) (lf 53332690034775) (lf 53332690034775)) (lf 3457325)) (node (node (lf 10256632912558071889926) (lf 126452293746716) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 5436416071) (lf 9298140911126400680014) (lf 5436416071) (lf 5436416071)) (node (lf 131407143297191) (lf 7969741122048971030554) (lf 131407143297191) (lf 131407143297191)) (lf 3506539)) (node (node (lf 1319057) (lf 98964502642734) (lf 1319057) (lf 1319057)) (node (lf 131405666967695) (lf 1130491476929937422) (lf 131405666967695) (lf 131405666967695)) (node (lf 892977) (lf 7969930289725995352120) (lf 892977) (lf 892977)) (lf 1135001672419213317)) (node (node (lf 90673421238059478307602444) (lf 981883680853753908) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 66526426882133) (lf 7969930265536739541004) (lf 66526426882133) (lf 66526426882133)) (lf 136904835801273) (lf 123151745449989)))) (node (node (node (node (lf 1204357) (lf 1135030260460388448) (lf 1204357) (lf 1204357)) (node (lf 11142328842871013457934) (lf 117653516009526) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 104576584825608357357961290) (lf 6493974567954688507918) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1139548161054572732)) (node (node (lf 918828891648401540) (lf 123151745237020) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 68723570745373) (lf 123153758814266) (lf 68723570745373) (lf 68723570745373)) (node (lf 14967038159) (lf 999895884232376368) (lf 14967038159) (lf 14967038159)) (lf 3359035)) (node (node (lf 14563942553) (lf 1035922479140749356) (lf 14563942553) (lf 14563942553)) (node (lf 13893214411) (lf 1117015860944044116) (lf 13893214411) (lf 13893214411)) (node (lf 811083) (lf 7305703374689027883040) (lf 811083) (lf 811083)) (lf 3473789)) (node (node (lf 12148088997) (lf 1135020364117164078) (lf 12148088997) (lf 12148088997)) (node (lf 123709085556937) (lf 1130524466708447312) (lf 123709085556937) (lf 123709085556937)) (lf 2023635) (lf 1035926877187244037))) (node (node (node (lf 1220741) (lf 138547391611004) (lf 1220741) (lf 1220741)) (node (lf 1482805) (lf 138546787287094) (lf 1482805) (lf 1482805)) (node (lf 68725987057755) (lf 7969930266636251168782) (lf 68725987057755) (lf 68725987057755)) (lf 3383707)) (node (node (lf 3288604689) (lf 1008919572671741980) (lf 3288604689) (lf 3288604689)) (node (lf 13624713411) (lf 8043744298613848326220) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 972891878654148688) (lf 123710025212113) (lf 123710025212113)) (lf 3391829)) (node (node (lf 33537319477261) (lf 8265069181109560524844) (lf 33537319477261) (lf 33537319477261)) (node (lf 100344827939109294114897932) (lf 1035945570495938646) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 892973) (lf 8560181050895361425440) (lf 892973) (lf 892973)) (lf 3892543493)) (node (node (lf 3288670245) (lf 1117015860944044078) (lf 3288670245) (lf 3288670245)) (node (lf 102762974726248130400632900) (lf 828743704692326412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980549813) (lf 112159112134714))) (node (node (node (lf 1187973) (lf 3892690972) (lf 1187973) (lf 1187973)) (node (lf 30239992635415) (lf 963882476215304250) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718556701) (lf 846761402273595418) (lf 68725718556701) (lf 68725718556701)) (lf 3490077)) (node (node (lf 14161191059) (lf 117656200593436) (lf 14161191059) (lf 14161191059)) (node (lf 127007486189767) (lf 1035940072937799756) (lf 127007486189767) (lf 127007486189767)) (node (lf 134156258181316) (lf 6789194535126662774806) (lf 134156258181316) (lf 134156258181316)) (lf 3318163)) (node (node (lf 14966546575) (lf 981879285223211052) (lf 14966546575) (lf 14966546575)) (node (lf 1695823) (lf 1117015861346893920) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 8560118003799113007142) (lf 7449927759) (lf 7449927759)) (lf 810742494416699397)) (node (node (lf 3154485291) (lf 981883680853540916) (lf 3154485291) (lf 3154485291)) (node (lf 135804653084887) (lf 8117288045344570212364) (lf 135804653084887) (lf 135804653084887)) (lf 136356019618006) (lf 1117004865827602437))) (node (node (node (lf 13624254603) (lf 1008905279020367900) (lf 13624254603) (lf 13624254603)) (node (lf 1116994424494424216) (lf 138546787287098) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825498701911) (lf 1044923084413141024) (lf 69825498701911) (lf 69825498701911)) (lf 3440943)) (node (node (lf 14429659287) (lf 981879282806931500) (lf 14429659287) (lf 14429659287)) (node (lf 5973352521) (lf 9150621001731984375886) (lf 5973352521) (lf 5973352521)) (node (lf 1108016365720617126) (lf 8117360110635189665818) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3482023)) (node (node (lf 1335331) (lf 8456159278) (lf 1335331) (lf 1335331)) (node (lf 8191291231262545068174) (lf 103364025933884) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 663601) (lf 8191246184813662093372) (lf 663601) (lf 663601)) (lf 3892690949)) (node (node (lf 103915460059277) (lf 8265105214304626065460) (lf 103915460059277) (lf 103915460059277)) (node (lf 103971162662587912732344344) (lf 675621317495668750) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 9187586568371679461560) (lf 138547525812308)))) (node (node (node (node (lf 1597575) (lf 1135033558256893959) (lf 1597575) (lf 1597575)) (node (lf 3288719377) (lf 136347495383094) (lf 3288719377) (lf 3288719377)) (node (lf 104576584825607806998102042) (lf 8117288046444081840142) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1040509)) (node (node (lf 9961593105863934074886) (lf 8456192028) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 139100905971885) (lf 1135043453861691450) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338137) (lf 972878684514615352) (lf 6510338137) (lf 6510338137)) (lf 3506491)) (node (node (lf 50031738724379) (lf 94563637608492) (lf 50031738724379) (lf 50031738724379)) (node (lf 13893198019) (lf 126452293746772) (lf 13893198019) (lf 13893198019)) (node (lf 1958125) (lf 8191147090228696973344) (lf 1958125) (lf 1958125)) (lf 3408255)) (node (node (lf 56628540203047) (lf 136347495596078) (lf 56628540203047) (lf 56628540203047)) (node (lf 1008921229322190992) (lf 999920070199853148) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1126035163149123762) (lf 1135006071204577332))) (node (node (node (lf 188423) (lf 94561892663324) (lf 188423) (lf 188423)) (node (lf 11363716799950764785700) (lf 1135026961187029046) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 51133398294557) (lf 720658413683736598) (lf 51133398294557) (lf 51133398294557)) (lf 3195149)) (node (node (lf 14026940559) (lf 117653516222492) (lf 14026940559) (lf 14026940559)) (node (lf 945866985711370435) (lf 9298122895628379537484) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 123709890896033) (lf 1044953870738718808) (lf 123709890896033) (lf 123709890896033)) (lf 3539285)) (node (node (lf 10478164998020239958042) (lf 981879282807242796) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 121510062301381) (lf 8486511200076538052698) (lf 121510062301381) (lf 121510062301381)) (node (lf 2072813) (lf 8560226086891635212320) (lf 2072813) (lf 2072813)) (lf 119852807454725)) (node (node (lf 7046897705) (lf 126452293746734) (lf 7046897705) (lf 7046897705)) (node (lf 12544308438262509879364) (lf 972858892768444428) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8121147495) (lf 123154362794042))) (node (node (node (lf 1384593) (lf 117653515911196) (lf 1384593) (lf 1384593)) (node (lf 1515577) (lf 1117004865827602490) (lf 1515577) (lf 1515577)) (node (lf 139103053766861) (lf 990876590349713434) (lf 139103053766861) (lf 139103053766861)) (lf 3244321)) (node (node (lf 14161240211) (lf 1135026961187029020) (lf 14161240211) (lf 14161240211)) (node (lf 127008023044291) (lf 981897974504915022) (lf 127008023044291) (lf 127008023044291)) (node (lf 134156257886372) (lf 8117396137233185439766) (lf 134156257886372) (lf 134156257886372)) (lf 3408231)) (node (node (lf 1826959) (lf 1008900882987483180) (lf 1826959) (lf 1826959)) (node (lf 52232104534031) (lf 1135033558391292006) (lf 52232104534031) (lf 52232104534031)) (node (lf 7449731119) (lf 7674674293757002055728) (lf 7449731119) (lf 7449731119)) (lf 94566925942828)) (node (node (lf 11611234467) (lf 98964502691892) (lf 11611234467) (lf 11611234467)) (node (lf 9076798002144061571270) (lf 8117315066942334484492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8120901689) (lf 112158642372613))) (node (node (node (lf 7453250302387237781643) (lf 3892756508) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94905178115550791936065562) (lf 1035945568885194810) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364451407) (lf 999889287162609700) (lf 69825364451407) (lf 69825364451407)) (lf 3309873)) (node (node (lf 3825410071) (lf 810742494550982700) (lf 3825410071) (lf 3825410071)) (node (lf 14564270279) (lf 1117005965742243918) (lf 14564270279) (lf 14564270279)) (node (lf 16712016103) (lf 8560136011600552755226) (lf 16712016103) (lf 16712016103)) (lf 3424627)) (node (node (lf 11476983971) (lf 126450682773550) (lf 11476983971) (lf 11476983971)) (node (lf 1712209) (lf 1130491477466808342) (lf 1712209) (lf 1712209)) (node (lf 958515) (lf 8117540273311982485564) (lf 958515) (lf 958515)) (lf 138546786975751)) (node (node (lf 130304007577741) (lf 9150566944242804670516) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709622509721) (lf 828743704826544142) (lf 123709622509721) (lf 123709622509721)) (lf 1040507) (lf 1135024762163740677)))) (node (node (node (node (lf 1335443) (lf 1135043453861691397) (lf 1335443) (lf 1335443)) (node (lf 97318323159184) (lf 963882476215304246) (lf 97318323159184) (lf 97318323159184)) (node (lf 9224371956933029675210) (lf 7305658328797149446158) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1024121)) (node (node (lf 1187857) (lf 1008918473160097820) (lf 1187857) (lf 1187857)) (node (lf 1548449) (lf 8265069198701746569292) (lf 1548449) (lf 1548449)) (node (lf 6510321753) (lf 972880883537870908) (lf 6510321753) (lf 6510321753)) (lf 3342663)) (node (node (lf 14698111115) (lf 1035922479140782124) (lf 14698111115) (lf 14698111115)) (node (lf 14698504331) (lf 8265123247394833252438) (lf 14698504331) (lf 14698504331)) (node (lf 2056431) (lf 8191183119025716002848) (lf 2056431) (lf 2056431)) (lf 3539327)) (node (node (lf 1035920284480454790) (lf 1008923970718318638) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5839167571) (lf 6493893502061884063756) (lf 5839167571) (lf 5839167571)) (lf 8121131061) (lf 3892756485))) (node (node (node (lf 1237127) (lf 963864884028997660) (lf 1237127) (lf 1237127)) (node (lf 134702591025317) (lf 1135030259721961526) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332555767885) (lf 846759203250339862) (lf 53332555767885) (lf 53332555767885)) (lf 3293455)) (node (node (lf 14027071633) (lf 136347495596060) (lf 14027071633) (lf 14027071633)) (node (lf 13758963909) (lf 9150566957436944203852) (lf 13758963909) (lf 13758963909)) (node (lf 1013431976714764448) (lf 6125039690877872898070) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3277145)) (node (node (lf 10805797015) (lf 8043744281021662281772) (lf 10805797015) (lf 10805797015)) (node (lf 130306155323533) (lf 9298194960918998990938) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484269) (lf 8560280130087163756576) (lf 16980484269) (lf 16980484269)) (lf 138546786828293)) (node (node (lf 15637749927) (lf 918833285130797108) (lf 15637749927) (lf 15637749927)) (node (lf 52232641372183) (lf 6124994649384040972300) (lf 52232641372183) (lf 52232641372183)) (lf 8523800663) (lf 138547525812282))) (node (node (node (lf 1646761) (lf 136347495284764) (lf 1646761) (lf 1646761)) (node (lf 11511308765289616048152) (lf 1117005965339246650) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 138553499295962) (lf 792721505279934496) (lf 138553499295962) (lf 138553499295962)) (lf 3227943)) (node (node (lf 810731505810817156) (lf 1135030259721961500) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8486466154191170060422) (lf 9150548944137946316878) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563297027211302) (lf 8117504223624242528278) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359083)) (node (node (lf 1297054836503805968) (lf 1116987274044571692) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 114912858300615) (lf 792710506875322380) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449747505) (lf 8191291214212866113584) (lf 7449747505) (lf 7449747505)) (lf 1008900880973791237)) (node (node (lf 90671650296583557193433100) (lf 8265060178308352278580) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 9076798002144061472918) (lf 8117414146134136815628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 136905775325369) (lf 113258154016773))) (node (node (node (lf 81000833945388945089052676) (lf 123151745204252) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33539064504349) (lf 1008926169741606970) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025195727) (lf 990883187419480102) (lf 123710025195727) (lf 123710025195727)) (lf 3506485)) (node (node (lf 5973155865) (lf 8043591158634331406380) (lf 5973155865) (lf 5973155865)) (node (lf 15638012101) (lf 1117010363385823316) (lf 15638012101) (lf 15638012101)) (node (lf 16712016041) (lf 8117306070738196004896) (lf 16712016041) (lf 16712016041)) (lf 3252619)) (node (node (lf 1351717) (lf 112155823800366) (lf 1351717) (lf 1351717)) (node (lf 6510223439) (lf 1130500274231050272) (lf 6510223439) (lf 6510223439)) (node (lf 811059) (lf 8191345275000580702288) (lf 811059) (lf 811059)) (lf 9060728878)) (node (node (lf 6936768500368374268044) (lf 9150593965840568942644) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 136904298930329) (lf 990873291412176910) (lf 136904298930329) (lf 136904298930329)) (lf 2056411) (lf 1035947767908483077))))) (node (node (node (node (node (lf 286739) (lf 119855828156506) (lf 286739) (lf 286739)) (node (lf 26941189349391) (lf 1116991672091082804) (lf 26941189349391) (lf 26941189349391)) (node (lf 1117015867454455960) (lf 6936651389728249266190) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 139104127525053)) (node (node (lf 918813498284261508) (lf 5637619740) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538661785629) (lf 1035951066443415610) (lf 33538661785629) (lf 33538661785629)) (node (lf 122610245099727) (lf 936845489449074736) (lf 122610245099727) (lf 122610245099727)) (lf 3522871)) (node (node (lf 12416393365) (lf 963864884029079596) (lf 12416393365) (lf 12416393365)) (node (lf 5302231115) (lf 1135026961187029076) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 8117315077937450762272) (lf 909411) (lf 909411)) (lf 3375485)) (node (node (lf 11611185315) (lf 112158642372654) (lf 11611185315) (lf 11611185315)) (node (lf 114912858316945) (lf 1130524464560963632) (lf 114912858316945) (lf 114912858316945)) (lf 2007251) (lf 963869282075574277))) (node (node (node (lf 303109) (lf 136348368355448) (lf 303109) (lf 303109)) (node (lf 12148170915) (lf 1135020364117164086) (lf 12148170915) (lf 12148170915)) (node (lf 1810525) (lf 8117360104038119899150) (lf 1810525) (lf 1810525)) (lf 3416479)) (node (node (lf 2214731789) (lf 113255335444508) (lf 2214731789) (lf 2214731789)) (node (lf 103366442483872) (lf 1117004865827668044) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510223393) (lf 936857584076980294) (lf 6510223393) (lf 6510223393)) (lf 3408207)) (node (node (lf 33537051025421) (lf 7896125292435443646508) (lf 33537051025421) (lf 33537051025421)) (node (lf 100344237589254090412032012) (lf 9298167937122211463254) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1126030764565676202) (lf 8560136014899087638560) (lf 1126030764565676202) (lf 1126030764565676202)) (lf 8925855772)) (node (node (lf 3288670247) (lf 1117012562409111598) (lf 3288670247) (lf 3288670247)) (node (lf 14430134419) (lf 738671712144752652) (lf 14430134419) (lf 14430134419)) (lf 2040053) (lf 8456159237))) (node (node (node (lf 1253511) (lf 1135001672419213340) (lf 1253511) (lf 1253511)) (node (lf 9002839869819446395028) (lf 136347898544182) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057693) (lf 747682210471264282) (lf 68725987057693) (lf 68725987057693)) (lf 3293463)) (node (node (lf 10134659219) (lf 1035945568885194780) (lf 10134659219) (lf 10134659219)) (node (lf 98530627489893313900199942) (lf 9298167931624653324364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811075) (lf 8191075027137100775446) (lf 811075) (lf 811075)) (lf 3490139)) (node (node (lf 10403111055) (lf 8265123224305089069100) (lf 10403111055) (lf 10403111055)) (node (lf 8707800064226900869260) (lf 9298194964217533874272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909391) (lf 8117540260117842952228) (lf 909391) (lf 909391)) (lf 8455946247)) (node (node (lf 15637815465) (lf 918833285130829876) (lf 15637815465) (lf 15637815465)) (node (lf 119311441748167) (lf 6493974566855176880140) (lf 119311441748167) (lf 119311441748167)) (lf 16712130791) (lf 112159246417996))) (node (node (node (lf 9597722763) (lf 98961684070428) (lf 9597722763) (lf 9597722763)) (node (lf 136901614280857) (lf 123151745450042) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690034767) (lf 972865490375082016) (lf 53332690034767) (lf 53332690034767)) (lf 3506477)) (node (node (lf 10256777027746147745798) (lf 1135043453861691420) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 5973286983) (lf 981897976920883278) (lf 5973286983) (lf 5973286983)) (node (lf 1108016365787996358) (lf 8117315074638915878938) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3539307)) (node (node (lf 15100813457) (lf 3892756526) (lf 15100813457) (lf 15100813457)) (node (lf 113813078204559) (lf 1130524462279262222) (lf 113813078204559) (lf 113813078204559)) (node (lf 860241) (lf 8117504242315940200504) (lf 860241) (lf 860241)) (lf 1135001673023848492)) (node (node (lf 97318390292645) (lf 1008905279020630068) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769431) (lf 8560226075896518934540) (lf 66526963769431) (lf 66526963769431)) (lf 1121531563521933528) (lf 126450682986501)))) (node (node (node (node (lf 1335429) (lf 123154228822112) (lf 1335429) (lf 1335429)) (node (lf 11142328842320922066958) (lf 119852807700534) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 104576584825608357357961242) (lf 6789122473134578204686) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1139548160517701820)) (node (node (lf 1171471) (lf 126450682773532) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 1117019159478976570) (lf 12685058221) (lf 12685058221)) (node (lf 1008928926708973774) (lf 1044931880506163248) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3391803)) (node (node (lf 14564139161) (lf 1135001672419295276) (lf 14564139161) (lf 14564139161)) (node (lf 13758980291) (lf 1135030259721961556) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 7674638256163890004000) (lf 811051) (lf 811051)) (lf 3506557)) (node (node (lf 12148121765) (lf 113258154016814) (lf 12148121765) (lf 12148121765)) (node (lf 123709085556881) (lf 999913473130086480) (lf 123709085556881) (lf 123709085556881)) (lf 2023603) (lf 1116991671687872517))) (node (node (node (lf 1351813) (lf 138547525828732) (lf 1351813) (lf 1351813)) (node (lf 93091568025198314593337380) (lf 8456405046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555816989) (lf 8117504219226196017166) (lf 53332555816989) (lf 53332555816989)) (lf 3211529)) (node (node (lf 5436088337) (lf 1117005965339246620) (lf 5436088337) (lf 5436088337)) (node (lf 14161584323) (lf 8265105227498765598796) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212065) (lf 990906277163663440) (lf 123710025212065) (lf 123710025212065)) (lf 3424597)) (node (node (lf 51129505521677) (lf 9150512896649229615148) (lf 51129505521677) (lf 51129505521677)) (node (lf 121510062301387) (lf 9298276023513268551766) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389501005) (lf 7969930276531855818784) (lf 8389501005) (lf 8389501005)) (lf 8925954076)) (node (node (lf 3825541157) (lf 1135030259721961518) (lf 3825541157) (lf 3825541157)) (node (lf 12544200349672429731908) (lf 846758103201841164) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2007221) (lf 5637619717))) (node (node (node (lf 1253509) (lf 112155286683676) (lf 1253509) (lf 1253509)) (node (lf 11437512781245968695334) (lf 981896874993221690) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 68725718491165) (lf 891797398547382298) (lf 68725718491165) (lf 68725718491165)) (lf 3522845)) (node (node (lf 12013723795) (lf 1008926169741606940) (lf 12013723795) (lf 12013723795)) (node (lf 127008023060679) (lf 9298276018015710412876) (lf 127008023060679) (lf 127008023060679)) (node (lf 134156258181284) (lf 7231916392896497319958) (lf 134156258181284) (lf 134156258181284)) (lf 3342687)) (node (node (lf 1826971) (lf 8486511174787770613804) (lf 1826971) (lf 1826971)) (node (lf 44535523106831) (lf 1135030259856408672) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 8117504232420335550502) (lf 7449927727) (lf 7449927727)) (lf 810742499852582956)) (node (node (lf 3959791659) (lf 1008905279020417076) (lf 3959791659) (lf 3959791659)) (node (lf 135804250415303) (lf 8117306059743079727116) (lf 135804250415303) (lf 135804250415303)) (lf 2039929) (lf 1135019264605519877))) (node (node (node (lf 11476787339) (lf 1116991671687872540) (lf 11476787339) (lf 11476787339)) (node (lf 11585104750433446281258) (lf 8456405050) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 69825498701903) (lf 828752501322219556) (lf 69825498701903) (lf 69825498701903)) (lf 3457327)) (node (node (lf 14429642899) (lf 1116987273641312300) (lf 14429642899) (lf 14429642899)) (node (lf 7047159881) (lf 9298194954321929224270) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 8560081968405024210970) (lf 1908841) (lf 1908841)) (lf 3539313)) (node (node (lf 2617548835) (lf 117653516009518) (lf 2617548835) (lf 2617548835)) (node (lf 8781650092566125297806) (lf 118757188722776) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577299093589848621104) (lf 7969930291925018607676) (lf 13577299093589848621104) (lf 13577299093589848621104)) (lf 8925954094)) (node (node (lf 97318390243469) (lf 9298122882434240004148) (lf 97318390243469) (lf 97318390243469)) (node (lf 103972048137830297584074776) (lf 720657313769455630) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1121531562716496056) (lf 8456404997)))) (node (node (node (node (lf 1204363) (lf 1135033558995271782) (lf 1204363) (lf 1204363)) (node (lf 11215841098488869093392) (lf 138546787074102) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610379350171) (lf 8191075022739054264334) (lf 122610379350171) (lf 122610379350171)) (lf 1040505)) (node (node (lf 13892722831) (lf 112155823800348) (lf 13892722831) (lf 13892722831)) (node (lf 138551150149804) (lf 136347898544186) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332690018337) (lf 990893083024130104) (lf 53332690018337) (lf 53332690018337)) (lf 3522875)) (node (node (lf 50031738707987) (lf 963864884029112364) (lf 50031738707987) (lf 50031738707987)) (node (lf 14698537163) (lf 1135043453861691476) (lf 14698537163) (lf 14698537163)) (node (lf 2056429) (lf 8560081971703559094304) (lf 2056429) (lf 2056429)) (lf 3441023)) (node (node (lf 88858040197222780681601030) (lf 138546787287086) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1008921229322158224) (lf 1130525567025397852) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2007157) (lf 98964502642693))) (node (node (node (lf 319495) (lf 918828887084204060) (lf 319495) (lf 319495)) (node (lf 101716973740197) (lf 119855223881782) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725718605901) (lf 747680011448008726) (lf 68725718605901) (lf 68725718605901)) (lf 3162383)) (node (node (lf 10805715085) (lf 119852807913500) (lf 10805715085) (lf 10805715085)) (node (lf 1613893) (lf 963882478899740748) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 999920073488187484) (lf 123709622460577) (lf 123709622460577)) (lf 3424599)) (node (node (lf 85837127663781805736280076) (lf 1008900880974118956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 114912724033677) (lf 9150593986731289870426) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941709) (lf 8117540257918819696672) (lf 1941709) (lf 1941709)) (lf 123151744991237)) (node (node (lf 11342766245) (lf 1135043453861691438) (lf 11342766245) (lf 11342766245)) (node (lf 12544308438262711230532) (lf 990873291277959180) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 8121147479) (lf 136348368306234))) (node (node (node (lf 1646737) (lf 119852807602204) (lf 1646737) (lf 1646737)) (node (lf 31339772813353) (lf 1135019264605519930) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218701) (lf 999883789604470810) (lf 139103322218701) (lf 139103322218701)) (lf 3277089)) (node (node (lf 7748434236364146507923) (lf 119855223881756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 127008023109831) (lf 1008919572671791182) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273252903) (lf 8560117995003019984918) (lf 57731273252903) (lf 57731273252903)) (lf 3424615)) (node (node (lf 999887088542466190) (lf 9298194935630231552044) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 52232104501263) (lf 1135043453995942008) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911055) (lf 8560118009296671146032) (lf 16040911055) (lf 16040911055)) (lf 918828887084204037)) (node (node (lf 11611234443) (lf 918833285667848244) (lf 11611234443) (lf 11611234443)) (node (lf 8191327264458147414166) (lf 7231916387398939181068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 113643491687329514818043960) (lf 112159112544332))) (node (node (node (lf 42333143965709) (lf 112155286749212) (lf 42333143965709) (lf 42333143965709)) (node (lf 11585104749883086422042) (lf 1117010363385823290) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364418639) (lf 792724803814817830) (lf 69825364418639) (lf 69825364418639)) (lf 3375413)) (node (node (lf 5972893719) (lf 810742494819418156) (lf 5972893719) (lf 5972893719)) (node (lf 15638012103) (lf 1135020364251758670) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 8191246166121964421146) (lf 136904835915977) (lf 136904835915977)) (lf 3473779)) (node (node (lf 12013854883) (lf 136347495383086) (lf 12013854883) (lf 12013854883)) (node (lf 53331750412365) (lf 846759199962005526) (lf 53331750412365) (lf 53331750412365)) (node (lf 974947) (lf 8191345269503022563398) (lf 974947) (lf 974947)) (lf 138547525812270)) (node (node (lf 103915460010125) (lf 9298140896832749518900) (lf 103915460010125) (lf 103915460010125)) (node (lf 136903762043081) (lf 846758103336058894) (lf 136903762043081) (lf 136903762043081)) (lf 1007707) (lf 1135024762902249558)))) (node (node (node (node (lf 1597587) (lf 1135043454465704056) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 981896874993221686) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 6789194530728616263694) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1024097)) (node (node (lf 1140973581) (lf 1035940071326973980) (lf 1140973581) (lf 1140973581)) (node (lf 1515697) (lf 927853681880711244) (lf 1515697) (lf 1515697)) (node (lf 6510321697) (lf 990895282047385660) (lf 6510321697) (lf 6510321697)) (lf 3375437)) (node (node (lf 119857170497674) (lf 1116987273641410604) (lf 119857170497674) (lf 119857170497674)) (node (lf 1679437) (lf 9150566962934502342742) (lf 1679437) (lf 1679437)) (node (lf 1958091) (lf 7674692299359418548256) (lf 1958091) (lf 1958091)) (lf 3211649)) (node (node (lf 126455112851590) (lf 1117010363385823278) (lf 126455112851590) (lf 126455112851590)) (node (lf 6107603027) (lf 6936615359831718608908) (lf 6107603027) (lf 6107603027)) (lf 8389566549) (lf 8925954102))) (node (node (node (lf 1368199) (lf 981879282806915100) (lf 1368199) (lf 1368199)) (node (lf 103915996881045) (lf 123153758814262) (lf 103915996881045) (lf 103915996881045)) (node (lf 68725987057749) (lf 990874391326457878) (lf 68725987057749) (lf 68725987057749)) (lf 3326223)) (node (node (lf 14027202705) (lf 138546787287068) (lf 14027202705) (lf 14027202705)) (node (lf 918844288368394372) (lf 9298140910026889052236) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976714698912) (lf 6493974572352735019030) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3359067)) (node (node (lf 1319067) (lf 8265105209906579554348) (lf 1319067) (lf 1319067)) (node (lf 121509793800333) (lf 1035947769519194202) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 8560289137286418513952) (lf 15906480301) (lf 15906480301)) (lf 138547391594524)) (node (node (lf 11879653541) (lf 981883680853508148) (lf 11879653541) (lf 11879653541)) (node (lf 103367511432038939215151174) (lf 8191029985643268849676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8523800631) (lf 8456192005))) (node (node (node (lf 7379454317793767374980) (lf 138546786975772) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416622761) (lf 1135020364117164090) (lf 12416622761) (lf 12416622761)) (node (lf 138553297944780) (lf 828750302298964000) (lf 138553297944780) (lf 138553297944780)) (lf 3260711)) (node (node (lf 98966046916740) (lf 123153758814236) (lf 98966046916740) (lf 98966046916740)) (node (lf 8486466157489772093574) (lf 9298122896727891165262) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407277777095) (lf 6493974574551758274586) (lf 131407277777095) (lf 131407277777095)) (lf 3391851)) (node (node (lf 1297089471455625232) (lf 1135001672554086444) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 122609573945543) (lf 972854491970469900) (lf 122609573945543) (lf 122609573945543)) (node (lf 893033) (lf 8191345257408394657840) (lf 893033) (lf 893033)) (lf 1035922479140667397)) (node (node (lf 90673421238059478307651620) (lf 918833288486420532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9076798001593970114710) (lf 8117450174931155845132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905641238745) (lf 113258624172110))) (node (node (node (lf 81000834017446539126980612) (lf 136347495350300) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 68723570860085) (lf 1035947767908483130) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321435) (lf 999890386674237478) (lf 15101321435) (lf 15101321435)) (lf 3522869)) (node (node (lf 10268893333) (lf 8264952087519248678956) (lf 10268893333) (lf 10268893333)) (node (lf 14564335817) (lf 1135024762163740756) (lf 14564335817) (lf 14564335817)) (node (lf 1117020816129196200) (lf 6494001599448057430048) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3408249)) (node (node (lf 10773096719422698307588) (lf 981896874993221678) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436465169) (lf 1130504672277626912) (lf 5436465169) (lf 5436465169)) (node (lf 679987) (lf 8560280156475442823248) (lf 679987) (lf 679987)) (lf 98959670804485)) (node (node (lf 8707709976289488486564) (lf 9298167918430513791028) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1117015867454570696) (lf 999880490666934286) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2072701) (lf 1117012562409111557))))))
set_option maxRecDepth 524288 in
private def p22056 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1932371c6ed0dc51b3e37686ea8cf31c0433c46af8e021aba34cc6990d9d1a7634c869c8d971c0c36545818df61602373c6f90b011b8637b85808c5f1bc42c045138dce144a312c6e10a25010e3178042801318940044dab8aa617d408a81d11b5509be2fc826e84ef17e413b42718bf209c213ac5f904e918062f986008c2717d430944118bee104220ac5f7082910362fb840c881f17dc20744138bee104a719c5a91c6539660db819a849301041244df78bfa37da6eec5fd1bb9076603881d881b300b406c419d807e06720d0c03f03410b7602082dc85c3010417042db80820b6a16cc04105b10b7e02082de9b0f01046c3419f807e067a210c5fd0841107e2fe841e884b17f4212441d8bfa1072306c5fb0c19022e015808a810f00ac04340df805a037a06dc02d01b5026e01d809a9b7300b46dc40f1807a03c2044c02b01110236015808c81bb00b406e40e1805a03820c8c02f03210afe01882be8c1f17ec307460b8bf6182a304c5fb0c110ace16e82b30b2935be1d283a7004534866b78d1f094234826b7c4a7094a35ba72bc54b09b5395602083d69ca716ec2de8b2a9c9b3934237846d15bd39365748477164d36862d38da1099917c672685f09ca317241ec85870bd5393e2a9854b13653936237846915c917c65748475167117be2f785830be138e62f085df022138ae1fd8e2a957f38e44518aa9086a2afa725c3fd0981392665b812f177138e671c844b08722c1a71cc8bf086223523b0c26304811a36262854f0b861a323a5c7610ea21d2c3aa84c50a9e170c0ca81d11c711a360ca84da8c5b18b43464e478b0e0f242f546838d221c0434182509c8b19ec332c6ed0cc9390e1858d8a9b2b07446ca4e41874211cc20746a98dda1aa271fc3c70b2938ce016802f1c6538f611585949c7717e40e8826e9c73136c382826e9c6f19bc3494dbb9b76160271ac5c907e6179a719c263048d38c62a584d88c631bf431880429c5f040402f4e2d81f6129417586bb82be1aec1f746b98d72190638186409c570ff402f4e298db21b12379c7090de61602712c65502bd2e1613f891a8d9b240c13f89228ceb10b4712463d8cea1b3431e4b67970e2d9c1048b849c4f2c0c2248ab89c4b10dc2198aa4885738942158ac708622c3a215c42908562aa2712cb39157e10f45834e238b76170c5244e21844608944e14e1f8e021a0a37ac7010dea160270ec6510c6f1c0c31b46bb8d761bf432a4e179c3a385c5904e1d88e611dc57247058db21a4a31ac7050c691d3e141827f0e9d386e35583b09c331a3c34046c78b7a11cc1d0840f0d8e1b4c34a871b04e6142c3094e1788ea2b7a34bc6970d361b2235bc7010d6d385605f805e9b8717e408a84391b85384e34d86968db31bb436c4de98bf237a2708cdaf0e0d383e1d08465081937b62628dec9c1b0b1426c4377888a14cc03c83769c170c341a146338c66010a344c6fd0d1138260e184fe8d171b34345462d8c5a1982371c6e30a251afe229860d0b0e1072201ce090d6d0ffe38986be87bb0ffc02d840287af0f742c683d69c131c0438b4e0786320c5401144dd898a1372702c55705ae172c2764e03837a06dc26746dd8c5a1b742894e01890613026ffc6a50da6199a314c6290d8d1b0638486c09bfb0c7418d80229bf70de41944395872a1b026fcc6d70e2d37de1d1848908491a8e37686a28dbf14b41bc830700f20ca2338c39f08621032313c5ab0a6a133a107c4c50a261b7c313866b0daa1c5410784dd06ae184a315c62b0ce137d633686d78e021b5a6f9c1d1041537c60e682130415363e6c785129bdf0a4c6e04ded858a13726f5c5130d8a1bb43714dab9b56184a6f4c22504dd379e0e8822504ed37961ce83be9bc7103419486bf0e261a7a6b1c56d0ace358a6f0c6bf0e261c1a337c6ed0cdd377e33786ed0e31066e01f819a8c671ba4319424985560b6a120c2410b1209220dcc03f0372066a6eec3a3083d0336053815c8197033406585949bb700b42d480e09bb30bcc1b0839298eb32640d781b118ea07bc6464dd7878a0f342ca4dd5805a041c02f4dd389ca149a158c04105620c3416c41d982ea07626e8c5571b9f0c3429340d98192041c06c435f85e60d7c1cb4dcd80820bdc02f4d358ad215b469a4dcb83ee021601580848cb71c1432d4dc9836e00fc0b8819c9b8f00fc0dc819e9b8b0e3402f4da98bf20c2408a8da90c5a1a3435f8dc384ea15fc2094da98c921a7c6d481369b8317ec29a85ab0c1536fe134826b00bd36f6180805e8a03140430087070c5a1a34378826f0a1e1602280c5010a0a16041378dbb8dea1c043484db9818e037a6cec5fd08fa36726dbc6630d42365c288832a9b6b014c20046e58d4a144c31486e49b670e741f183be9b63046c08e80229b230e8c2fe8d91084a0c6c16d4daf8e261a326d6c16501810e56313871487230e4402b839486ef0ddc18383289b1336242124d978a66365a6d5cd9904e536a625383289b4f14ec22d4da58c861bf431d44238bfa0c442114da384c609126d0c2fb0bcd367e2fe83a3090e367618b841c9b3717f41d18487062e10926ccc7150d1f1c243474d9780f2078a6cac22304dd364e17e84fe9b230c5c1d184249b1f1c2436f4d8d844a09d26c5c5f7073e10cc2064d8987520eac0114d8785620b826c2c2c506b1) (ReplayFast.packedGroup 6 0x2e40434f758212101a7b9c0ff018e036a7b8c33b010d3dbe0088045010d3db6033809a9ed71b8c34982749ed312d43044f67820a03827b2c271026a3d8e326869487db039c35c83ec9ec3032406f4f5f9b5e19da7aec09706dd3d6e13a8f598a22104a7abcdc307613d5623283a1081d01ee31a807a9ea7041c0704f5185f202ec19b83989c4b18c47124f4f8d92384c1384f4d861610427a5c3011e9302fc1cb469d8b5e1a727a3c47308d229ca7a2ca7108da29f27a1c53909993d0608183d101e13cfe08183d105ea101279ec31706dd3cee0b881909e7302e40424e8389da3a0c2734f3789aa070c2664f338a6e0aec26a4f31862211442104f238622107237ec4c50df9216e2b3835890af171431748558e4e185442f485387460f52428c3111bed213e23d8ddc909b11ec72047278b561c9a425c16307ea1302418c6dd0cc11ca637186e08e4f1c9c42e861710c11c9e7918e87109e214c798842708a6215c2fb839f061214d430582790e520adc39384cd09aa103427a817d0d8a1b0c314852b10b619e438d84c50a861b8c428884d039e20c414a884b04461b9c11785c104aa21541f985ea90a316c430988608e533a1c427852b1d0e213c798845310ae0c24429839f084e3c8c393840d1bc61b141f086a3064a0dd41bc8851090a3cd2393c7270e52118c79988550b920fcc2f585e709f6218423a88511b7e059e0b38e769e6b05a42604f3388e62182798c5350c113cb6148860c9e473cb442f85351e453cbe27a85ec9e5b167c4294f239e463b344254f2b84aa0f842f54f2982fa1352793c1cf04dd3c9629d8ecc9e47168c4294e0b870a382a75bc58f04851a7629c8eb68d0f1a340ca86db0d0e094a075c5df0bb21652068c01d002e03ac77740cf81e2034406785948c7f1a7431f434b8a2a147c1a34345869614641a24f2186820ccc2934f1f820a036a6e7c2bf0a6e373a78ec51b0a4a0d2278dc01d0032047c22a829686e316bc26a436d86da0dc278cc0bf07313c5e05d8396800f039400381969e2b145428f83489e27017402a83969e230cc419e85269e1f0d8c04d4015857e1004202801509fa38aa069c0d31e1b01a408f4f0b8db21b82784c0d30b293c1e06480da9e0b01a4043463995fa185c580407d80c6024c03e86350c713c0e03580bb010d3c0618b848b08493bfe1d183d89dfb36ec3784efb814602846874ef980ca024a77bc0af014a303277ac029004e31c2779c3a1073a2c22778cef1140e168c58c4ef18b3616744f44eef9ade0f626c4c2f11b113bb60ea85269dd713bc2f74ee982120382773c3e3073a0ec2772c4d502fa365a771c5530c253ae62cf8eb89dc30a34733c59f1ccd3b7e184832a9dbb0ffc3244edb8b4a179a76cc53d0c153b5e0be82b709a93b5629e82930c153b4e2ab85cb05ae139a768c51104ed15e62bc86129d9f09fc3784ecd8b5a0a443054ecb873e103a735c5af1cd53b26101833f09a93b1e1f98eba9d8b172c2ca4ec3870a3a5e18685571d2d3b0629b85af09993a2e2d38e8a9d6b16842988eb49d1b169c7464ebf822a1b1a75ec5c70b513aee2e485a89d0316847404eb98a5e18022d4c5a904c617aa75bc18f099d3ad614486009d6713142e186f49d6318bc3834eaf80ba01642034ead8a1e39ea6d1c5a91b453aae11282709d5319fc2c04ea780a60e620fcc1f90a4d39fe1ce8e7e9d4b063c751c53909a93a8611182749d3f073c1394e9d80d60212085c10b00bd39061888e409d370e1474cc451097d3a2e2e38e8a826f193409b4e9785ae0daa74ac2af057d3a4e2d186f49d1713d427384eb0a2a380c7454e918b4a171c27a85351b8238c42678293052209a4747c17303213a362e384f50bce17a41f08269077e0b0427384eb0a2a3a2e0cd8171099d3a2615582d89d0f115c7314e8587f613dc2f34e83837a066a740c28b0c0139fe1f283be9cfb14d42d586089b4313ec6d042bd8a6e0af42664e7b8c521b9a732c5351cc939e62d28e31060617aa73bc38b098139d60b58dbe9ce7072427f4e71820e03726f1c4311bc619c2737c3851cdb115c25f4e6b831e090a734c7150d8219c26f0cde10c01399e29886009ccb16ac2664e638a761822730c385061a0daa72fc5c10e321c5c36c86b70dda0efc2778e5d87c217ba72dc53b08aa182272bc1d1050a180470882729c8f14ec3054e4188a21072718c5a50bd1383e1cf8e0d861610326f8c21b0432017a6f1c3ad1b871abc3614da988f636561d1841c9b23074413b4d8d838e13fa1b6c51f06d9362615582dc8ce30c24338420f8aaa083a389c4391b511c262fb8de28a0317cc28047038612370a363c5f90d8d1c062fe8d888dfb170470646bf8bfa1afa37dc0411b211be62628e568def163472346f18bf23652376c4c51c611bae2fa8e408dd317dc70746d38a9237c2338c5f70ce109ce2fc827289b3131426c417f804e05fa0c0c027030101fe012807e80f7009403d407d804a01f2073c03501cd03a601a80e881cb00d4072409180660242049c033012502560198094832f00dc0cb46ad8bf23632163c039058d136e26284da8d371c24356462f8e2618ba004c6e90011197e374865e8ce71ba4339465d8dfa1972321c6fd0c851a1e34d86868cff1a6c33f46698d3619a2327c69b0c9d1ace36986b28d4b1b4c352464d8da6)) (q (ReplayFast.packedGroup 6 0x40ee08a86d2a03336bc1ff839f022a40ea32fc03f008213b2322c5250401065e0cb865f0c891b4e1cf901889e3065436944db8a8613c42da84daa0a714e4268505180520094196469980520ed232cc6990cb140862629020a09f170439440cb8196037a71ec01f004238f2826c6b30cf9412e1bc8324a09311fc210400980121912823c6b30dcd4116262854d0dc5410e34b8272a0830e8c2ca503f88f6214a36ec54d0db940f6360868f2077104c2888272a0731a9433e50378a2209d281acdaf0d55401e08a90069eb70ffc6d78f5aa067005c06d50319e12047a817c47f1e623f2c6d84edda00e3b7409c502d9fb6401a815c64d0ccd40a61ff8412a04f1a44812c4132047143437a4b6b96d618ba101c18f202e006c10150218b821bd26fac20b1bea136a808c39f0a9207442fc852b200e40442bb857d2039407e1f283b0a03b17e436186c90dea384c2878276a0370bec15f50078862401a80cc30b082540462188309202140261869008a02b0dc480a84ce855f0abc80a50179d4a1a7480ac2fd057d0d261868348a02715f437141e180f214cc0f050119bd6401a807c5330dc540361258cfea0170c2c20a5009870a0dba803c39f200540160968bbaa0070c24209500180d6021a7ffc12d1759147e28a851f06853ff67fe8c8a9fd3062401141919fd2064415f42f18b4e13d474584cf09a60bc41558537057d3ff6624812518b93fee02082d500453fe605d8e4c9fef112c21a8ac09feb0e7c2094ff39f32133417b8f369fe32d0c57a847116612cb659f8b2d08e22bc279bcf3709fe13320c8cfe900ba0bf40c884ce9fdf14b40f04fed8bee0e7c3794feb9c06133c6c984d49fd3135479b81908a270c2428986e31c261b143814fe78cca1b8c2ad81e09fcb01a40454685849e082c33786849d6f160c75b4fe3812e0db27f0c8bd154e01e449c4dfd8b2608a46fe84249fbf038c0ab4fdd883e10841d58fd1863a008a7e5c3a9063610726e2c38f1b893dae2fc8f6a909b0e8c42646bf8c1e146435f4f9d8bea154c0e886e30d261b1413b857f082520c610981cd106207827c4c01903aa080a793c22304f63c9a107c5f5041d3d1e2628f88802b0bec00a4ec98a6e3b22159c04105651c2618487089e8b0bbc7e5407d814e01f2068cf471e89013e02780d08d0f170c3434de3873e378a7c2c2251e4d019605280649e77029479d484b8906212a0b3c48502cd3a162e38e849d3711f474d43d382060f4a189c2f71fa101d618980749edb07247ce4efb85f63e121b4c31706d11bf62a686fc9dc311347704ef7814a3bea713c0b11ded1be62dd86f88ddb16ec3764de78bf2379a033c0671c4d02ce0598f6c9d4b16bc7524e8985e23a2272cc1711cb1092617882489f7308a47dc441188ea10427edc69704e93f661ca86129faf0c0c20343d387a603c27eac0bb011918c617f840489d7172c2754035806a03dc318416f82de05fa7e9c5a7099d3f4627182da9f9f14641b74fcd87e60f5a7e5c1b501fa18c27e4c0b91c993f1e290852506e53f1605d833b1e090036084800d01b50ab615682be9f8719cc32b4fc1885a233c45b843f11a93efe2e483de9b7b071c6de407180e601c42934fbd817e071c10e4fbb817a0e627dcc227004501f61a8807c9ebf3d7c1184e19844a094c70c826e9f6f144428586a90db20d642b384d8864b0c1c1924fb58b4a3a1a7d9ce8104423ac27d8c5870b1a17aa37bc3d70b921bdc1ea4da59df203146d2420d8a9208327d7c18702f53eb629b83489f4b09f413840b7816e39360348084888b05a4222842d9f4a10a4217842d117d11160b484451c9a3e9e4678b03089a2ce2726c169084e39347d38fa880eb02040eb80749f533ea445c844911393ea6227844d154939360b4842711ba2c3c2258fa7158d2aa67268b4e888b109c7d48445088e11045838fa715513ea67d4843f11aa10fc213843d1f4e228a7d5c61b11d536562448d949f53109c45b88bf0886225c7d3c311027e05142104fa59f4a237421988b89f4b10ec21a8b0e8d7b18cc35e83ee85630db46c48f990562155c1b74fa3857e3e64156836a9efb017402c84009ee3051415342d985b23dfc16e4f0981aa3c22174c02905d218ca006c013001a042417f805e9e1f0bd402f406580ca3df233ac0b51e1d146e05d8f70840b0c0c33a41fd83fa146c1024da59b4a039233ac10d0ce9105e20b845c9f43171c2f34f9f802e02127cec10f0bca09b27cdcf4303213e6615582f1057d3e5e17d84008d17072402f46478d16191a7cac063013e024a7c9c0670166021a7c8c1c31b9903260648f789f1f0034009805e9f1b05cc115400b8016004402f423d8196036a11bc23d046e16527c5c05300ae101a7c4c6f30daa13727c3c0dd1bb6032a7c2c33f057d3e0e2e485c705b93e061c58e2a9eff155c274406b80d601b42934f3b86a2024a0dbc1b71e753df61a780929c4f02cc0424675805602dc02f442b8cea10ac713843f08862a8a33ac67508552afe55f8f7d1efe1134224889a9eff3df445b844f15453df621d8433086e225a1b4c48b08390d9e1b383690a4d022605d833100da02220f2c05900b6138c27f41dd83ba14140f24f7b8036026a7bcc10901b536d602b8db4830306940b781809c4b02b47124dbd817e36f27bbcba302462eba101c1ff0406) (q (ReplayFast.packedGroup 6 0x23ac22582250bf2080c4af81cf0b5e046408982750d2a193484c4119874614ac417882d0bfa3c046fb8dfd15ee0c1476286df02322d52101c189040516b61f5861711d60a044af827d141209e40c48ad3089620bc41680090b3611fc4dd820316660e741f28ea51da20adc08983ad206a379a101c5cf0a72080a26dce4918d50fae004825188a639f2127d0e90e0a136a0f8c225049e43a208cc6dd0d3d002630e86ff0312185c0048ac1129a235c5a28dc1052227e4859867b0cca42ec4d541178ada0782004c6ff16d606242cd86170b7208941cf85ad08623fdc3a3874311d6175c4248291039e43b48168119022e09640e7859b0b7208942fc905b03e209bc34083eb07ca1a4412880090de93fde1cf85f9022a401c756902c8b5b0e7c0c4859b0c2e16e411285f9125622940e78ff7022a16b237fc6170dfe37bc5a246ff8c2e16e42fc86ff051e0a4c47585d114112dae30b8b6b04f2175c1408dc112bd2dae13c861703b61bfc46b8b4504fa439a37fc6170b72089481385d79b8223aa0f8c59b20b63c9c37f86910bae1abc27783ad056e39920c4c61d1ebe43dc0c482590b36185c2dc85cf044a17e40b490f511d62d148598451109a11fc33b81f1218a2ccc25e8109073a2daa87bcf5f0bf206242dc85d10c2e23ac87ac4571cf9062630e8188a1030c4429d84552101062687a81890c2e28244fc84550a760c44840847f1ebd43d60c486170b7208948138872a1e7073c39441898c3a0622849c6c30d921bd4709850f04e906260c48f5f8c423d7a2d6c6ad0d22424c34a41898b5a185c2e788eb105a20bc0b490f3168a213423f90651c8211440f884bd218a089c2c381090312091a879c5b9044a409a878c1c3048142ae439844b13bd4126824844d08922262824c8cb08962ad280bc27b12bd16b62d68e86a02b119408a8eca9e5b16b47964f89822641226c9c39f073a2c8a101c28f04050b5629a90148407080c80b818f1b263e2429082d521551b9618386e4a1df10f456950ed90e6277c4818115039e40b2875c69104e943a61128e3aa1cf253414a89f8a19b172c86650e583aa066a20ac68f0d821052871c461084103fe24480fe87db03dc1f6437f86fe0d627d2c1151f493b460c785391e62080c7c4852503ae1c0220aced1082943867808ae8a1bf0c5c23e8424a1bb3b5c6cb50db8bf2073c29686e2a04f045481350d982263c0286bc68f1c3d409e2fc859b073e409a734ce690c250e56865847507291afe22986bea1ab384c38e86950c520e8423986130a121052869c45313cd407680e8412a007045421c9002a1a3416c38a5025822a4092867c1d12059433616b83dea07710d481d50cb8aa211d430950c982d212fa853c4bd097e07c417f80530726429c72d50c78aa211dc30950b38b36089485950c583e2043c25e4137826e1a52318c05500a609b20f8c4bd0c6212fa0f3c1e703e2149a0dcc1b9054d3c2e2628f0b0d19430e36c868ca183084415350bf8166055a761c4811d85429e2c38e4081ff0e8c2fe85cb1d8a429c1ea40f181fe03c285ecf5f0c2e28fa85dc2872173073410981e09fd316bc7f4462d83a20a0403c821304de18b47f74da7852216b47668da70c19409e21a901d204e3d627afc617151a089430b90870a6a16ac2cd8ecd1b823b5413c8a0112aa09647af8f26a16f074470850b59b5e1bc2840d0810c1142ce12c90b184fa08c2708c26f1c22180280fc59b203d42be029821ca15b0b4415a50ab8b963a0a854c40707b5429e1138dfd05aa36c2762c3a31d8942062c3841c9b273a9480b869d031e364c00d8055038e420270fc2811f09093e0ca86911c3e093a2e8c4350ba1429638b8612a147040c7eb509f8746109484f8ddca10f187484350a19bce1c14346509f8622118284ec44d050a140284dc10101e13d6608a8f5904ed426622580790271403e2fc81cf060e403a84bc1bd033d136e0ca84daa12b1acc1d850938dea18a42868412a0270a040e7852d202542461118234a11f0a446e04f639ec604e270dc5b71c350ae615c8e249c37166c1ce83e50c5e386a29ec53d0c1d4236361840ca1170ec46e1840ca11317d4262854b0e51421e30b8b4e8aab0c2c2aa45d1873e166c111811504fa174420985110a1a36ec13a50858d5e0ec2841c2bb05693f467e58fd108391b7626286dc89bb152c26e45d18446166c36186c90c521abc33c8e13076208c413a85d10a1e1b9a840c08703f90a562d6853d052a182a83fc44b158d108618b848b084141f62448ddc9fd340547f4507b88962372263c2d70b96155c7414009898e13240044e0f88ea383a82dc5f90d1e416a363c115086a1b1a1cac3951c1941e6031809f00fd41de2c383dea0eb16b472d50738de226ba82dd05b0de540c60389030a0df0adc7524ffb9ff63a0a214c42920dd1b9637283248013002407350718a6a135280ac031005e13527f4cfe9202941be2338e0ea03f0e7480f506d88921134452506b898a153418586e2a0d319fc388506783de0902280c2250b3e1402809d01304e94196228902e9bfb089c6fe5063822a104a830cfb90b29417e2cf85f320bb0e74810505b8a1e15f41374501873a140277fc3f30b923bfa82cc4711c853fd62198ff4a0af10cc22688d689cf171c27350558b12163c2f645558aaa1b8a280c5c50a01) (ReplayFast.packedGroup 6 0x185c40f802d005e38cc13187bb043e1cfc120828f0c5a1d9a890c2250c59447e29f8346a23b106c08f47618b4a3b523a7c02d005e09e43b0874ea237169c26951198b4e444a88bc5af04c617a288ac39f0729444e01780310a6e1352885c02f0062442a547c5bf151d444623f841ca21f187c4164f4f9e9e103a886c44d0a01442e2d38ea2a2132ebc63081211899325607c8c948627087c18950f98a6243e2880c3f30979376601580311bb1426630e882685ab16ac16a4313844642620cec31309c600840ce4fc39f86057a7bdc0b505e60d8c7bd82da9f4f082410b40a5814a0ba211ecee90b5e08f27d1cfa311713c2e0f48e9c960f170c7854a538c2e2252319c46114a61172216cb07085a3e9a163c10d22010aa62df82250829065e15482c681cb065c07242e585ca18ca7e1cfc3042d0fb606283eca20f185451e473b8c2e1cea882c2830c01440e1ce83b4a2030bfc2005033a066021287fc33b1fa943f62268a2ea1f7187c51f5099a1321e6287cc1cf1c21405e80b828b04fa2a6280bc8eb04fe2252366c6cd1532405c50450bda17a2122004c009163543de81a8b1aa1ab435446088eb087e237a86ad0d5162211345a750d5888e110458d50bda17a2a641468894a17b0a0c14088ea8d9b1b34843c28905062752221c43f08862aaa830c61d152d41062a1854715e140d630e8b18845f088c13f822ea0173e2c7f7c2ff072d3e967d288da9af33fbc25384a51af13fbe69b84a11a613b6e1f98eda9fbb23a430e88ea962f185c58b4fcf9fba3f067e78fc111b53f767ee861b11b53f7630c90869f9f18847d24fc18c3e2d5a7d2d0bd16212c1e81a842d1f8211045834fa3a17a236a7c8c5151f9d3d8e39f82870f253d5e2208f5685fb0bf47d14f23870a0db2787c3a31e45398e2d28e629d3f3f2c6d88fdc9c6f00bc7c84e0b807a01041ef4dd988a20e141a24b4b8a7e382a1aec2f31bb20e4c1ae8526966f01047874137850201e409b8a3a828f0e8c18b8146958b11942074a8984463e9251dc2811d3d27f62a78e368a1716f486a441588e60e8486a841504ee1c542858612935b0e8480549519ec609d246dd041169628ec59b88db1cb641042d58b4a91b72b148208b4b20c2254446d908f13f9236e46d807915120a040e79041169626b43528f270d2619947f78d970ada05f42d5853509aa39f415b8427064d41868208def1695408e0e886930cde1b648784f59844616847084ded8b8237b2750c5af0bfa0c748304b4d8b76184a0f8c5c303e12c366cc867a947728ec5a685bf15120894586839f20822d2c20485f9135a18a446d8da7022a10d47ac89fd08261a442d190229d270e7c7494319863202641b9450384fa0454750432d8a521802193c32d0a060c9a878c5490d1a06542b4820a935b26b48208b4a935b236c34a8a89135a0a544a88e1f147526b646d90f10d2a2a244fe827d1c7626b2878ca89044a28ea387c2830a62073c34a870f08760454300857504e938de87481951c6e082a876c6c5081937b62a68deca1cf0c6c15a441186161042863c5a304694316227852f1d01410630a8b4c8d4f17f4820453d852614f2312c54d058a13143128d8f0dae1a9c42dc85b0df942ce1f48b4d07c62cc284cc5af005e00b41234f5d870e3d7253ac43314e940d62238fc0a04f153c26c4ff78a2a0daa7ecc66f1be539fe2db8e7e80132a640048a48828f155c16b90cd028e0dca7afc3111b6237da21ec43d0882228a1f4c3e9217936ee05c8f048aab07442aa4a939c8610cc6f046e3890a0db22bcc5f50aa20c1c37186930e3215e41374a9188c20da2201c4030c252a3e2fa82251b7637a2543c213041929fe05f839294eb0a1480c4a69862e1092529c3110849284e2398fd90dd527462a38549131d25d617a82dc8d170c04345491d88723fda447cf5f150e2a4481a8a69142629d48138a7f152611cc30b8a8f0b4a3ed47668ed514a6223c4e8891d0ce21b1433290bb12e942560b484bca06b14d454850279ebe2a1c1288a909dcb1ac43518665065a0ca415b85111dc93fde29980790e113fce21d87469f6711fc7204a1395223d7c5098a869eaf10a41cf8f569ebf186c5494f4d8442168c3794eff821a017c17a8edf85fe0db2768c17d0c4d284e2418a930bea185c54785c90b4a0fcc7da8ec71cfa05a44478a690bd63b5452989d108a6130412a8f53123a3f5450985a3050e088453f80790b7e08c41cf8b591d512a4654986151521197600c801d023d190e16b8ff2800f190c32e80069d8b018c0484e498b2a3c2420c811e9c1b169430443cf879e0db26dbc0790a6636da5b5d0950cf91d1e1d084711c191bfe08a842f08ce3d3236ec4391dbd13a618486e2836f189c0db84e8809f011c027467b8b7a431a2ebc5fd1d8913762dd84dc8b7311ec77f45ad9b9a017c01d836c87d716847d943ad84be43c2101c61d001300247af418984fa0a04481400987d6185c475818915a6112c0048b330b7228241ce83e50b5a166c1d6820312bd16e6859904d203d0eb61f5861700122ccc1ce85ad11d60624569844b0b3616e411285f9039e09bc03c852b0d261a4435186650dea0784286856d0651080e75282b713760eb481a90e8801316b41f5861711d6002450490b30cee36bc08cd0e913750026004847b0b5a185c0c483eb15a6)))) (q (q (ReplayFast.packedGroup 6 0x1dea34fc5a7076613bc29487790fde05a43df87dd090a1a7c25e84c10d62109c1ba83850d4641443ea47bf8b3e00a437e86d50d821a6c82c91031006109c23f84bc876713143d385c31c6a1fe43f783b3044a1efa1d9c39d0b3e17cc014862f0cee1aac1198e5d07651a7e2cf80290d3e440a119c02704aa098c3cb85a104651de6277802907c20fcc3f787f90b3e0e741d986b10db21de434687a68f930e2434540318b4e0fcc2e485e70bd613ec27e826b006201043e48bd680630fcc7e6816700611f3627784d88f93342c73b47b78be60e7c73d8e428f1f0f8412a85ee88630cac218881c8f1b172481f4743804e095413187430f211d7e01483e107e60ecc1ce87f48e870884119473588f612f234fc7ef089a1d0a34cc02704fe4242218c61510490cae21885ab1cfa423c7438ed508a61e3c3e687e906561ffa218c02700521d84128869908621cd43ad8e7d1b82423c21382790f121f8c6db87b10b4619e4848443184a21a643b08431211e009439587851b8209e43db81150f0110c6195802500521d643998533050e1b7434f87af07fe36bc0e7870286570c2401280290862168c72586b10d561a8c1ff832b0a661c9480387528d333ed401387c91cfa3704847842704f21e0c3e287ab04461a62324ce2f102619243fe875f04a220223afc61b10311ce61c083268c9319243f384350e71192632487388d330e7c2d18699209a08d2324c649111e38bc409828104fa1d7c14a878c9c8b192c1cf86af0d311926722888f0ae715d42b98025022a04e47ad86489c8b009472281390c961abc3f38e4b873e1a62722c115111d38ce11a8e4503c515fe35786790d3215fc11a4de18a7e17f418884511dda3782717c615103138ae0cf81a100ba008416d400f801e3a8259bc00f166d38560078e9e9c17003c7af4e07801e3bfa2d6c00f0b5937f60078ffa81ff003c07f4db1801e36c26fcc00f1fa137c600790649bc3003c8174dc5801e37126ecc00f1bf937360078fb89b7f003c7c04dbd801e36f200ac00f002935be0078eee9ad3003c6b74d0b801e39d2680c00f1be132b60078e2a981f003c7034701801e1c025ebc00f1b99008e007802280bf003c02f4bd18aa6207a5aec58f0bd5244e0ca8b5c9073244c498828510712d766f68df90cf5058e0b18e4a95270ea41d182e09427003c17f8e148f8301640c680e08a9315243e042e580720b924e8c5f71d2520c60518fa68e7f088c39f482d8c2a2c5a413c27f1eb110562de8414903f16f450945558bee1552407c59f15251dce2208772901b164411e40a580660292117c5a1045d121e2989104828f121c0a3443f861a3d7221ec43f08791e7e2d1879e832f0b8c0cb402f85ea00ba1d2c3a5215920162a289d08fe3027c76242438b5e090a122c5af04891f7e08381090bdd1f5e2968fe68fa317e480947c18a5a20c21f5c5f307d5083e2dd820e8f7716ec84447b788723b721bfc54706fd1eb621a90148f3f088c85847998b4608c22e8c5f70ba11e4e21a90188ef714ac825451183623892172c0af05c9143e288850f0bee0e7c749908c8ee7168c773476f8c2a20323b4c61f105d1d8e2d28047008200f402585830b0e42a2394c041007a0e8c7df42478b5e091a345c00f1b7d10de007868a88170e7c2df85451fda160439487151c26184c2058276805b00b44738b4108722b3a016c02d089e10dc46947559faa021c0fa806a8ea3015c02a84fe8217003c2c685e71f620724085474f81f2126c0af474b9e623e4a11ec10904791d160d4824b04b6191c074472f8a5a073410981de8ddf187c58d43b78036007c08f43af81ee03d46b440818a7e075c040820086ef003c2c785931c1642b4011431381ee039a16acae1128a0ddc4664051876e15cc1d7404d981e34041048d0a8063003c01e8e2e805f0f447a0801f05b900b6450843b157900ae2cf84331bc23fd2007c6ef0b5e0134015800f005e00c4028802d0ede444c2698ea503361e7c3d68755043a084c16a87b709ea1cbc4478079032a2f4216ac61d05a900b637780311d4a0b5401683130c3a1d8a189c6ef0ea2089401780310b5e134c27782d50be61d3c27a874a805b0c4c16a802d21310c4e3b486ef0b5e00b413183130e8a444c31687d68ed300b43bd42d585aa00b4416473f8b421cfa3b3c27f1d9e144c349856921851cfe13f90b68ddf00b43b387df0dde1c3436782d5105a14a43bd8549005e00c430e88270e7e1f5c1bc910b0b4e1da4269821309de15ba39fc02d05aa20b430e9119104d1bbe016873f0fe21f0401682d5105a14a42d0827f0dde18023b3c73f05aa00b441687730ed21d9c40787931d6a1fc422484330fae37644024793805a1dec3e0873f05aa1e644164773805a1f0439f802d0ef60b544168767101e1dcc3eb87930f331c1c6d78ece8f270b54016882d218a1d123b9c02b00620e14186911e8ecf0b54016910e8e7f00b43cc46ef85aa00b4416844d0e8919a633484a1094a3192334ccad094e319a289c1d113f90c862fb8512805b185401682d50ee500b616a86150c2e207c0268051005a442c10e402d8c2a185c40f802d22321f42016c615005a185c40f832122161d9a190c6150e7e1e4c2958617103e15142fa802b005e00c41098f63217601e43348b5d17ae20c437783210ade13bc88d402d8c2a) (q (ReplayFast.packedGroup 6 0x1c940e78f270d2619bc36c861b0e622b0c51090f113011cc611681b78aae171c0db47258c3629421a9c72514a21c9454e8721159219ec55785c90bea151c29685a5039e3c9c34986910d2a1b6433c86291cfa109c44e841115721a9c7488aa515861e7c2dd832d208a09541a987cd1c61104608a84108e4b1c9430d8a9e8e4b1c84391861b1e4e1a4433c86af04f6088c2d287250b9214d473e8427114a2aac396c79f218e1cae12a817d0bd613541f082b700a11c9679386910d6e1a4c332827b144a2adc2e28725159a261c39784f51da11c9623582c51b662aaa0dbc4f5036d1c8e30d8a588e431d8449487610e23186c49546d7803e0084115400b80163e3c08f46d39082186c42446b98136055a352c1cf0a660c82350ca0b0442271a34fc9cd0442283a34dca190442275234cc221120919f608a89d121d5199e2d18f568c9f120c25e417982f2149a326c1d104e5192e18d800e8c930a1c4914581842625720ddc19b037606f42f4457f8c4228fa2bac62112b915ce2298f2c8a631884503452f864215f4816450580b63a9a1f7c1c30392091a0fec1d51f5d07160e281c103f90c4e1218227033503de07b83ef0d720c4a0a3c1471b3513a62d3859481cb1b143648e130fa1001e29c8fd2800b069c003863b0122000c00280e489af04247cb440d861210e420644cf8b8e13d42d385e884ef089408a82768997045451d44a38b7e2902196c54b16990cae35586770b461e7c79583b0864f410c36942d588660c2c01586d30a0a3f6a102c62115e9056e30f862116661d84598413b80f21a8c33290dd064d04d64f88761128a04d434a8f26827305940b0805e826b251446685351c1a27c411185ab039e09ec2138b01026a2c8c22a8ab700f2114c59485cf0c9a1a94359813902760b54089815b1e020e6c1d88e2d076904d608a839f205a09d455b86910d2a3a1c35786290c9a2ca41d88ecb092e04d20f9c5f709d1078e18782b480530094013802918e62e9c19f8c7082d700c4324816b04f207cc0f1828f0946081439687810b4214a4740870b06561eba102c64902d607cc0f1828f094609e4102872b0b42132c33c870b06590816324816b03e6078c14784a304f208140898115099e135c26586790e1614a474044d78be613143c58789062237dc3c387850b82167c1ce90471dcd133e11182250efd081601281390c96193c33c87110996133c10285750659133e0e8876a894709e4012802710161cf43dc87910446128c09c864b0cf21c8c11a44a38226128c08a87f510a22002251c2230bf213142e087eb08631dcc2d18572840b00944a841e382d609e40f1880b0c3620aa0f1c4d703c6073c0e6876c83c714c4012802703c619843328daf0e1a18042ba826f099d07ce0b5827903e60a3c25182050862135e30f875c8863133c2978025004e10c42c044cf8c3e1eca218c6650e1a399c30f87e4840b0094013880b0f721d940e7852b086237fc0f141f382d6128c102846103e5132e2d08698840b202c3c587b30afe1cda0f9c16b052e192401285a70a7207cc10284cd099e37240fb8bd516c22edc5f584d70fbe2f847c38d8905960b447c142058a72169c01384fd09963dbc0fb84d51ea2351425384a119fa08146a341f38c92009401383910cce132c0fb8d4503e615b46a044cb804a009c0148bcf09962f7a333c5390b4e133426782491b9207dc5f08bd509ae2faa2bfc5a1218a41a434c44a38f96187c3e7416b84f21d84148816b094609e401387e50f8a1ccc3ac87af039e365c33386a50861128e3b080270052128c3d5872d0f021d4c2d1832b1b6d128e3b08025004e00a42bf85a304460cac11a86630cfa1acc02884a30e621c942998581839e078a251c6a10c960094014813b0b021d7425187568b030094325813b004e00a46db84a50f9515fe012802700521e0c395874d0f1636dc0e786af1b2e0144333864d0d4a04ec251c4a3064d05ae3b085a51cb615fc3c487850e5605ac3c0457f804a009c2bf85810e661d643d7852d039e04540f1902b027116060138029073e168c1da86b50cfe08d411182210f3915fe01280270eb61ec43f1852d039e168c0f1832b0cc515ce1ce9046886300940148738876702ec1c9432b804e15fa119c70b0c0105ae01281150ae6391409c4031865600c441584310c920cac01884c50b76152c34f87f50766160427784fd0f461c84656816b0fd60f842a585bb005208cc36a86d70d361c5c028867b0c26109c3ed84631b7e12fa2c0c7eb073a0f842fa85a700521e8c2c085e90e861e4434e87650ee21aac02884270eca16343dc87970e2a1a3c3af47978cf6184c3ed84731b3a20023b8cdaf0f721d7e70f873c8e871fac11085a30c5e1aac3af458184c61e4411085a30b0219fc3a143b3886219241958031076617bc3d1869f0fea1c843b8877982d212140b387c909810ece34f87f509de1e8c3b88169004a00a424284bd0982109c1ba83850f9e0ecc19347718fb6244c3b8469f8b4e1c841f985c91c6a17ac27d84fd04d61a2c685869f0f451c8e2d187ea8d3f13bc39080290906059c25e84c10fb6109c6e287cf0ef60ece35086d704671a343b8403188621924014861502d21c8c2d383b309fa1a7c3fc83f30b923b1c24185eb0f2e00c425e84c104d61f7421387a71b8a08843ea82332072) (ReplayFast.packedGroup 6 0x10360ee872d149507761d08473081a1b14351866503b918967db86248dbb114c39141dd80f214b423987090dba15b415b8f2903b91e0653884530f011a7e03c82210afa17d4148827908a61a7c184854912cd19c623986708d671acc3b947859f6a1e0630d8a728daf186c44642dd80321e02159c2b30dae0b723c1c125196d1dc6111822513891cd602e839881bb007406e472f822a3f6c801469984461a62205c22308151cae10985128b5b3f8c2d6468382c20442214c4291a36128468c4429894e12946b24411844a16fc30987150d1e387c138811511f901462e48dc10b4a1e14028420d844a16fc3418eaa80a3370414c8051063e17246e082910ec2169473c85350f161cc2028c051041a10447da88b90c362302208c20d00a2225a106c0510e5608342088aa50c362aaa208c72b041a01442e487610b4a0fcc0b484830bd610a425e8aa3149624943e38a1b1556109c3bc8e1f15361a543148410841b1dc439a853b1c1a109c2d28e5b1f6a0144106872f15121a5431484110c362b5a3c0c017045508363b880510e6a14ec70685a51cb63ed46e082790ec21234106872f8c362c0a106c1151f6a083430d8992841b3ed40e8864d0d26199433786d90ebe14ec7da85a504261cbc106817d011e189c26a82f109de0cd41b6861b05821bb458547718e6a088c2d28e5b00a2370413c876112762c240e7811504ea1a4c3328a2f1332084c39789fd02fa0bc458a473580a229bc028872d9f6a1c8a395c72b00a23704148861b13d11cae0288dc105221cac7da89e68e5701446e0829113ad1b260f986c48a1319dc265cdaf1e4d01462e48dc10b4a1e14028442988a61cd2152c1cf02e626fc70f8535036f1a4c3328117822e04ea0b9c0790a5a073c1849007022a1b1436486a30cca384c19481e10aba1f42028c0510b92370414887610b4a17ec39883a30a6a36840b984e880a306dc1528051111d0a962e48fb50a76383421382a5036e169472d8a7d073e13d46e08291139e09e4396840b84422842028cdc11f6a0a940db8973151a169472d8a7d073e17dc14889cf00a213142dd8a111e9a19ac27841b780a206dc152853b1c1a109c2d28e5b1f6a17246e0829104f2102c4f982230b463c9c34886af0cf21e7c395823488173ed41528dc10522169413c85c9036e14ec70684270f2e0e7c08a80510f2640f4330866b12c2270439784f102fa0bc44fd41b7854a3ed446f8051054a3ed46e0888d0b4a396c46782910a763834213876110fa073c4368223073e17dc29685a30b7e102c1ca84c5115a06dc46c42a5854a10a430d889488530a942d28e5b0852186c46b4429873e132c2d182a500a214240e785f90a5a186c459854706fa119c214830b0d8a411435488e506b20b047454509844614ec2e48dc104f217ec30d88830ee2381428488e48ee3220c28488e50aae374416b81751d0514262fc8eb30d2243a4430403f807e06f402f44cb854a37041488770854b370414c82a50b4a370414885c90a7638342138e5b00a238c430d89f90c3627541cf861b0a5a13bc08a84cb0d261a5436786291d96104c24c85090ade084c4b242a58c360a92369ced7218d0a966e082910da61a6c36985a30a76383421385a51cb601442e48dc1052209e42fd8a85019617dc1cf872d09de0a944bd472d8b46169471885e704aa0f845b58798854b084c2e48dc10e5a38c41528c8e8e5b13d44478b0714311b4e29d8e0d084e169472d85c91b8209e43cb8a370b4a370413c85c90a76383421387971cb626ac2e4822321d21a4435786790e5901462e48dc105221d842d285351b42014472d878a80a31e043b08dc100a239f421385a304f224642fb839f0da60adc1da86ab0d6a19fc2d189050442431c0be82f1111e13142e1862e8da70e7c2fb87611b82014429a87810b4609e42d284cd09aa13d40be888f098a241411085c31d52431a1e3c221160d01462d287891cb63ed473e84270b9237042fd85350f021d8402884f51d223a2c2f383c709d1014636982230b9209e43c183e10f221e5c3ce86770d5601423cecdaf21d223b23cbc223073e04547ad832a8f23088c2fc85a30b922424486839f098a0cac31785bb12211e0e2e487828f1705cc35347898a6a17246d08e7d1b820a443b085a502e61a9c22d83f30f0e17aa0b9c6d703220afc0b94787853237023c0c5c91b820a443b085a50f0223fc3c2c3f30f070a642f547819b820a443b0861b12051dfe43687718c3621ca3b6c61b139d1dae30d90d28a2303e42884765873a411c881475f8c3624da3aec61b13b91d6e460847311691a7e111869e8eb332845dc812d18d51d5e1c5838900bd1d4e28c8515007601041b9446d8ea611a423689ea8ea727cc23989ec8e9b11cc23a88a88e87129c2528d7a8e7b098c75b8241047a16a239cc05700ba0872399c7330ada15a467d473399d6159c67747258ad23572352c2810d491c8e30d8a668e431c846b9849b1a3d1c8624c84a71a491c463b083530e2a1a3c3908f2712521d843478f270e211c863918a5086a70d4c52c82230e421c941a98f270d221abc39c8ab70b921cca39cc8a50ee62aaa39bc46507423d3a399cf270d2219e4357827b0b4a14d46e08e7d084e0a642f583e1155601468638ed700a11cc622d8e7c82e705cc26a472595920d4e1a987210ec2))) (q (ReplayFast.packedGroup 6 0x1d8408b8051122e04d40e6896e854b0de448e4135822e014453d8a4d1cfa1e0408b878700a21d8448b81b703ba133c447852d14f6168c1cf83090f7608845064117822e109c73e41178b4a370413c8051036e077413781171d0e04d41528353039e168c206839d0f1616342e3850f0996287c2848aba8a1f16946e08279036e07741378135054a10343c585c70b1a0e7402881171d0e0d4c0e782230b4618b426589a512d214262628a8e881b16946e0827900a206dc0ee826f022e3a1c09a82a506a6088c206862d04a2266a265c5a508a6182428c9110881b16946e0827900a206dc0ee826f022e3a1c09a82a506a609445564353839e088c21a879702e61bac2d885c71562131433e42a58b4a045c74381dd044617e40db826f0b4601446e082790ec20a94493844b04a224f41cf8797200e1cbc2d88eac854b04d408b81dd044617e40db826f0b461e1c6e082790ec216941ce85bd0a6a39f4267842708a60a944a484c50c5e1d9433b86d2854b16f411184730a1e1baa09ac11703ba088c0db826f0b461e1c0288761026a25141ce85a51d0e24ac2fc8e7d099e114c4ac894d20421b0c80341358b4a045c74381dd044609bc0db87871b8209e40e781350a6a39f4267842708a60a945608acd098a170433e42a5844617e42d181730a122cfc86384c50b8205f42064135836e07742d180511b820a4409a411783ba06dc2d180511b820a4408b8135022e07740db87871b8209e42d282a5099e2d242e086d6854b0a940db81dd04de168c2208ee709961aaa152c1b7073a045c0ee82230bf209bc2d187870ec225542208ee70d560d4c2e082a486a718bc26282a5899e256208bc1dd044617e40db826f0b461e1c6e082790ec21694152839d0b7a186c08b86c70c5e1bd438b83530656109c22586090a761c42363c4c5099e253a1a9c39d0bf216342e3890b129e4084363867b0d22251c49690d91d55045e3c384cf0b4a370413c81b703ba09bc15286dd039e16f41ce82230b4628e47c286c720b61a4c59a87150cca396c1a985350896045a36ec5bd0daf0e7411185f90b4613143178677218e14d473e817d084e103626a82b70ec90a960ee8223036e09bc3c380511b8209e42d284cf054a073c30d8b25098a16ec33e8b1d1cb62abc316899c854b01443b0878884df07743b08dc100a21e1c0db82a5081a088c2fc85a304f2133c36b8849119a23940e7839d20421a4413746d780a20a9436b861b11891b5e3c384cf03ba1d846e081b7054a103411185a304f20e742fc86d72042186c46c46d78d22186c43e8f851081103636b8894854b07740db8051054a2254444840d111e131436e822110e91b762de839d0bea169474388850b461bd4361867104a2222a152c5a51d0e06dc0ee85a30f0e01443b085f904460a94424883d106e1b7426788428dbb0e7481086c30ce2094441f42a583ba088c2fc85a51d0e06dc2d1878700a214b40e78e7d08a60a9436e889911360e742de8473099e227c81087171dc61c9a36ec0510f0e06dc0ee85a30b4a3a1c2fc82230a5a073c73e8453054a1b74461839f06121eec26788c68dbb37040288787036e07742d185a51d0e17e4111852d039e39f422982a504f20e7420686dd11a21314547887a8dbb01443c381b703ba168c2d28e870bf2088c29681cf1cfa114c152846d8b7a1514208c4731cd110363c384ce854b22944668d9311ae0c2415284cf11c90a962628543209d07760db80511b820a4413c8761081a151420881dd10ca20cc43488630b7a3e14709871d0c2611cc128886a83bb16942088e870ec2370413c829100a206dc20681dd138e0a9447c41dd8ec23704148805103ba23ec23689ca83bb06dc22584110ec2370413c829100a210342d286dd11ee14d473e81dd08a6273236ec7611b8209e41488051036e1034208846d0d8e094447e446d836e10443b08dc104f20a44028840d0b4a0a961528e7c88231d846e08279052201440db840d0efe10443b6861b138223fc112862d12c110463b685a50822396c3ae44118a8a11b420888f5138226fc220875e881b169448189d510e627c40e78771081a280436e89df1cb627e408a8fdb0f591b7643989030c5a2592206c8731d0e42ac4ef817304a227e20dbcdc1052206dc4f48dc10522219c02889e3139209e473e84271d7e1dac4f241b78f0e01443b085a5036e221c41d88b5118214b40e78e7d099e151421388bb098a186c45c8e8708a6225c45b875b074207cc18490ec836f01446e082790ec216940db8a63122a29bc29a8e7d084e1b742068a648dbb1b7473e41b78f0e01446e082790ec216941118709036e2c0473e84cf084e2c5426285430dce396c555862d13311b9e0e7872c836f1d846e0827900a21e1c38485a5036e39f426784270dce186c39146e7839e088c3758afb098a1b9a391ce7d084e14d40e78a2b16063e1474387230d25105608a8414836f370413c85a51cb6186c1288aa50a6a39f421381b68e1324cc49d8e7d084e1c22396cb091de60454352872c8dcf15143528aa11f6a186c57c46b38d661b9a3c5c39d09960caa3c4c61b127d1d7e0b989bd0c363ed44e042a5884e3a1c22982a513b23afc4ed472d84ea2aac34a8fb50c522b1458846eb822a09d434b86ea8e47199408b8aa2836f073c0db8f268e133afc49a84530ebd) (q (ReplayFast.packedGroup 6 0x22cc23488aa88cf119c23788d68a2f237c4568475119d0aae1a48f150a2e0aaa412c0a31829208e2c5879d8f3a0212401c8030c8a3fda3b4c955042626c234fc69f0ed22042392cd630e4a360240cc7e91027187c7d547e991be185446e443388661fa4226843b15a9202e05080ad184d1cee39d87488e9b202c3a688ab08ee230a405c8cd11ae11c445948099fe2202423a847315b920265718477163d200e32282010a420daa400cf931696019a3c8c8010f2231a40918c548f231e440958c44900331843c88c9e81e703e40798cd48f0731ac3c18c5680c7027c6188d5f17d235ac69d80f900c5029e05080a7173d1f167e486dc8a1f143c3e28c4502522e92396c72d18c9062e3ce8ff8800f062c00347ff970e08f23fec263054d1fe61818d8c8fab1f5469d47f58f3a019a3f7c18709a91fae545827d13fd1fa62198ad9086a2b92219c8a7116210cc45547e78f021f962b487118e2231b23f1cd3f18320d5c69647df85fe29fa31fc39f1e9d02a63e6856d0151027e31f809e8fbb36d47f747db89660e423eacd2906ae30523e8cc4b02422eb23e7c7cd0ada03c23e6cc5118ca04845d947cb83ee3a8a3e4cc5d0ada31920bac17503351f1e2b38c9a8f3b14fc0f6852681e303c462e434f88ba1f1a054c0a9190e2fcc3ce80f1069e34323e3c42d0f551f162878125025e2e8a31fc0ad0c7d1efe657856d1915057629f81d5040103360ae80cc8f5f439472c82008f0b356c3c280a3185d116622c87ae8f473ff42b687a28e631d0c3988d228f0b1e146ad46c783823a3a266c1231945091e1238569099906d6363856903691ee604381fb00d508ee2d7823b0bd11ebe21587ab8f5e1eaa3d1c7a318c91ebe2b687ae8f670bfc1cc47b180a211823d1c7a3195d1ebe2b38d608f57356c2b48d7e8f3b15ac3ce80f11902403461a47a78c3e217a287c50f18d11e8e0928c508f3b03c45f98cbf1b4a337a3cbc4f900bd1b4e69a86d28f171e2c265479182620494626423984723a3a3c5ce9d1e41077e0e781de8f1331745d5812d19050aae1a28f1d061a0bec6e782ab06d51e1666e8d671a9e30bc3aec0f500091d0e3a1875d17ba04846794133825604cc5e04743824604c43a147118e2232e23c0cc5d191604bc5d547618ec231b23afc75f18b103c662481211755031e06380f0800b092c002477f85f60ab23b5c05d0ed51dbe02b805308091db618184ff0ed70164202476588321172287cc5502422eda265c50f2212132c6224761a00a328a3afc12117751d76097812517851d6e29c8f368e8704b45e24731979a049c671472f90da237413f888c8e5b2ecc0978cae8e4707a40fa85268dbb1b746308ba5026631a236ec6dd025a04c45db46dd993e04bc5d7456b8dba15aa0fcc2f505bd07ae0f581f88e2304bc5dd44e1839e3daa0bbcfeb09c205dc2ca47098a8a4102322c5190c891bd607c8c928dd700cc61046d7807200dc0198c1c81570c0c70440a9815602a20d6c1b1035a31ba2b5cc3501ea317a0d4c1a3033e06a2058c6d701e603e4666856b19ad02ae05680aa815302ac05880a91795009e0138025174d1b5e07980f919a519f627f81c320e1057605686d6819b1b5c058867c80f73e6c010817105b1018e03180cd02ba194c109807a8dd3126c3a146e781f6325234fc61b0edd0c8e0318f3a848f2f6c2b38bd8815702ac05380af17b102ae5e380ab1a1d027e34f8c0d013e2f1a0c2c185048d01f66458c87175631745f98c8d064601f236ec0f901e630ea36bcef71c4e308a369cd0f0ace345a363cc8f0ace321a350cc8d17e60d5c642469f814e02845ce46998d32208c30b882e8d33185430e88288cfb028c608463f814602a45cd460981760e62266c56d17cd06d62b68cb0836714e40d5c5a70999065e30b8ae280cb0d3c032863f032d06a60d481ab0366069c6a641ab835235240d58d56835306a40da81b11a9505760ae8e1d01211526248861b1f81143e884812d1eed14262e583da8997049c5d2400584120012205cbad01f22e843a28ba887db317c62d83e981ea1d121dac1a7036233221c0ce591efd0d4e076868284930bdc1248f3684df163c2c485e909f613f402f41dd823e439c01141b787e6380207bc5a30769031606282ed07da0fa407b40fb81f603f462f4135821a100208bc059215d03462d183c680a3370413c87610b4a06dc0ee85a304de045c09a805101a20d4c4918a590a5a01e422585351cfa114c5468ee707023b921a9c0d104a206dc0ee85a3026a186c2fa839d022e1e1c267888f06a6102c8104353822e1d8402881dd04de186c528891b0cc642ec4b940d180a21cc40688051022e07740db826f0ec2132c48c8a4f089639f41a98663217625c2265c1b704de10d409a80d109960d4c73e44cb88e616f42a290a486a717d402881b7026a0e7408b81dd04de168c3c38dc105221d842d286af07620f842f585c7111e408434c869f0d410346028811704de1e1c6e082790ec2248c52c8a8500f217dc18484cf111e13142a4897a80a306dc09a839d022e07742d18dc1052216947da8e5b0a7638342138051151a2a1477385f70d560ffc3748a190d36143442b40518b4a396c7da8135022e07740db878700a2151430d80d108160d4c206c4cf111d0d4e2de85f5073a168c81090a4826b045c0288a7b0f0a) (ReplayFast.packedGroup 6 0xcce199861f0c362bda199caeb0c2a2ba217dc4991a6109be2d2840680070a6c001423b80a2101a069c57f148d000e14e800281530144026c63d08c1000e026823b06063dd4001814f0672025462e849b1919000e11d8003009a034c05441779166185c45740d386063e2c7eb83cd00b2040c428833f06820ccc27f845d0bf6181403584d50aae1dc40598dd702ad02a611d804d1fae043c02c80d30606000c7ba826f078a0f2c244848d02aa116c80585370e8a02a422e8e59033617ec302817684df08ec02683031eea0bec137409b9bee366c18e809a86730ce47e742fb809a000c17d833985260cbe04a86210c3616044dc426f81e21d12069c23b21460136026814909a1013611d85df0b920c0c00184d1009a034c1378fe503761f2a069c48901a509be001804d0476177c13740d380d2117406985fb1c9109be1a0833f0b92014422e86a70ee213520a6c49b02be196423c404d8006134411d85df0b920c0c0a6804d08b611841c885fd0746122408d811d08361a9c30383df037609ba026c4d1029e000c11d84d1029a052c19a832f067203242ef85e506aa17242e783b900a2117432385fd02360474353826f1076085c0268377197e0fa467f437787da300c1048cbc86ab1344001823b029a052c19a832f06720c7c2f280c90bbe09e404f856b022617242e783b900a2117432385fd02360474353821f04de20ec1aa8c3919020fa463b4355900a15941aa840b06ee0ed40af849b00c6082463f43b58ca2194c31b863508d10dde5fa83e917e10d561da8355188230ec61b8bed0e9e082432886370fe10d565df8bbd16b62e6424d820913123f0c4b9835509c109be1b0817906ed053600184d10476177c2f283f90b92131c2448417029a17ec0608f091bae047c008826e898f000c11d83f90bca1e3406085c900a2191c2638bd68f1b052c26847858ada1f32268c0030f62000c42884d08ee3070c0fb823889a3014422e434f87d2340a17dd09f08b908ee11d8003069e0bfc7c5900b080e0e640238339066a0bec7328ec109a2117414b81871c151d167d1872d8c42182630d88e8879b3c14304845a869f1cb424483cd069e17ec11e81b48e5b1c9411d872d053a1b4a396c49b01291a6e77481b48c8f0f7c1d1845c8c7b214422e4609810e17c60368df6847708ec00187b106720cd40d5423b8b9208ec0da44598ad231b211dc23b1dd10d2629b8348874b17dc83541a78ee21a6a039c073223906760e3819c834b069c418416f834a05ba187c30f21050dce1f9878c86cb163440643158b923b6a003c4fd000d0bee18a83a48557172c6fe40ff8b5e03fa0b5cb3b0c2a2ce207ac61b0c2a2c3a06ac0d50c36441a06ad0fb1491027602f8dcd07dd01ae035879c80070a64001907d1cfa0354084842d013a3f5c20382ff0f55027607a80d51cfa000c83e842d0b9202740848ee901760a3c81940d581aa0a740b5421780c626bc30a89b082d7000c0b587a3042d05ae2e483f701ea18241988f17091a05ac1b2836302a20f7c2c887f482d70fdc07a8f17091a182419e8f5101760fe473e800320fa055c1e88fc706e637442e7842d02d60bec21582ab1a7a15a4689442b807200cc61542fb807e1b5c63482ab90323ff43c1849b194a325c65482e30a2103d607a863d05560424001907d05f610ac22c8fd70b92027611e809d17190bee155800320fa369c77440f58c7a0aac084800320fa0ee41a282fb080e17c407a43738a3a148c1b9463d80060aac31e82ff021241f41dc840701eb17242e781091ee63ba406d842d045a030c3ff823d16f22e2407a80e70362191c12e463d85fe17c62fd8109080e172411e452585ae3f8a0bdc1c302f5018e30d80628557000c14e82aa898f1724233c5a709fa17a2155c50f042f39f440c41bb9d2a3e641ef40bd817a0e5a0c1c5830b0e0d9c1ef40038296000a007c58320ed000e06480030912367c6ca8f0f0a320e440078f051f1638343df90d51032185430d907f161d003e0018d9f09123c3c1c8811b001e035673e8fce801f3654292851909123f2c1d183f707f21ca42e48e0d1bf2003c14b8201030636b402f40039cfa000a04ac8db0c2e3e92001cfcf027e000a03ec0a3012a18f410b40638c3e26ea001c0631cfa0324001842d00d2034c24685c907f20fdc0a4811f0ad6007406a84c7034201f43d58785013a03aa03ec0d5002601a405d8ff91b96017c0ed81cb0346177c03e81bb05562e0478442ab9016126c7e18b6701d506ee5cb8f0880fb2e1c784400380c612341a683f907ee03241dc80510292000c03e82aa800715ac04f842b18d2206426d8c3f17fa126c0af86510c6e1904049800301cd01f6028856b013e0d342e783b9070e01f426d8781085a15a46348711187e2ff424d803f02be325c32887450c6e3e545ea407d80a22062031c149027e014403185c90192053c03e8069069e10b408f85df003a06ec3c28f09013b15b45c3407d80a201f42b6872d103101f63c0807c80c70e44731831f1fde02f404e83f71e2e03240a781490ad6119c0ed842d00c6136c6348bfd0936057c329863520f22eda233cfef017a053c1c88e6307ee3c5c064842d00c6136c3c085f118d1018e23380629077138c71545f189361da430a85f0906f38fc1b64517891a0db2234d07904261fc2233c51708ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5408986a30d1e3cc48748acf0256049c183852b1bf51efe30b83c50b7a1cac23b8af28de31bc430a8617148a1ee613184ce8f6316bc75e8e850ffa0ff468046f18b7a185450b8a2712d6270c23b86f08f571c1c1ff870b0be60e8421d90248e8f0e8408a847106860aa21cbc5c5074210ec08a83968e57185c50289b70de309f411f469b8c2e2bca323c617152918ce30e8af48b3b11c440744d7a21a2c221e2c5c70b4e3a2c27a82f1099e3a1474481c100f500361e2800d099b01447d143c5801a1fa21cbc5a1051618041f587070a1a40a21a3c30b1bd61d1a107c195041d0cae85a832a801b1fac006434384461674163c5f921250aa608a89ac82d70e84801400d801a2a345a78285058d00363958fcf001a18545938a3d055226bc0b583431bce1cbc0898ebd0b522d1c2c6891321c105ae0e88a3d1f9e1a4c348866f0db219e48788b471d7a05ac4ff82550f3e2c3a1a1c9af21d228f2163c397147d06ce74481b2848f36c453441ef8c66107a0b5c5c70b4e3cba006c00d07b904263e88c5e816333d42668d26801b01443f48051001a2ca41f08b1121aa2d3c546839d0b3e1ccc842870a801b0144058810908c600343d8816a801b1174058848f0f560b1c123830d0a7e00340f74247885a11746da87ab058e1ee40f7c791051e1a6a006cf7d1b6a135c0068342821302c4231810900a2185454580510c2a2c9c2de8953042e3b8c38a90d701a904260288109062202c424587dd0bfa1eac163853f048e098c147864709461cf426b81ef068d091e02880b108c61cbc0288615164e2a2c4ff85bd042e08fe1e286f0821317f46da87ab058e01442308289048e0234287873109ae04246ed8ee9047a08fc2ec84d2848f1eac0288461051236d416382470f73042477480db051e005c0438730848f014423087ab058e1e4414c828f048d1cce14285290b3e18020b5c7330b7a05ac39547ab829e02c23aec19518f91cce30a8b2682d705ac6d582168e57185454545239dc636646c8424181921d62058c051058e02c414f829b1b6a3df410e8241048e1fa425184d71d49128e83384ca848f1cbc25142419b6a3df410e829b053e01441f082470192063c12042478e5e148a058c2c707c202c42f28247054d128e06a8397164e2d3c587839d0945091e13c80510a460a3c12345238a461cac2164247899e091a1cbc61521aa0e5a395c523084e0a2486a8311083a0e6c251c5f501ea035430a8a8b094627fc71086910b463acc2678b468d371fa43e5852902d6085c30a843b151a1cfc50040b1858e0f84058869b0e561ff4774472b80a21cac6d185930eb91cae39787e90f22109c29140b1829602c4163869b054e043c1348db508022cdc76f469b80a202c41f0827905321ba434d85230b5e0a3c2f485c7048d1a6e21383690859148e06a8397164e2a2c58784a313fe168c1ce90850d21091e10b80d5048e2a2c5a3872b12a5091e10b80d50c2a2a345a487690a2502c63ee80b104c61a6a058c051058e1ee405890bf0fd206a639986d30242091a058c7b900a2173c163814b019a0a9c13c8523052e08b42d785e90b8e06a439286d315521eac058815f0caa1a2412e821701aa18540f88b488a470a9c028828f099e148c39247b9818e06d23d5ca73101a2a321cbc61516520e5c588458b8b0a162c2f4475d8c661efa163c2a105460f741638051027e051409a83030f55028e051875c8a471ee4554451d8a3a148c1b748318b5e09142c785e8901b11dc52d47b9842e185406a8a8d16921d9c50047ab888a1ba431987aa8dd3161c2c685e88bc32cec08a8a8c86830d043dc808c86830d0403543978a022a3217bc4a71859079617b81e5007d016e02d8053072d126624c86e9101912663748d39093234ba1a4c3491d29176e2f085db0b29203625084951a651ffe2508cc08feb129c67c47ef818e055a3f5c05101291f2e1548b4e8f7f1e443f447b18f620a34142891a8f63254c1408a8a8e5f1cbc3f5872f050a0a2c4e742a996722c9c5458a3d022a0aa2094cbc9025233823d1c5390fdd0a267d48ac720f62c3a13dc7a304f60a245c247a393fe273c14188fe84f7254c13d8a8a8e4702fc391479d96121d5630b8b048d4f1a9c6888c131a36330c3ae8d048e471d543918e9d1e211e66449887104f6211a1c1c38707061a2a296c5290a5a211a3c6d01713aa0a1450447719b7a17ba39ac0bb1e091a9e35380ad01423092353cd110146304a32cc2131331110e22190ef1635191e3fe8fce8c631414318873504d918f639c8f188b4b16a42c78da28b03405c43942f985f20bcc15a400980122d5a2bfc28d11ed127e141828910c9127630b8ace875f42cc580826787ce0f8c58c425f84be124a079c0f3075e3312132c26704c9124e24e8495093634da12fc49304bd12766c184a51a75097e24e849f1a71061612f8184898f131c4744185844e061227fc61711a509665468a01147e2d2412c89b089a3134463542fb89360bea002cc4117fe001464c44d198ae04845dc43cf879e20da263c8c1112a080c44144a3a0e627fa234cb41082f185c5a2425984b207c21f6c03b00820db21e6c39f21150996132805e800b001463f43cb89ea06ca1e2cd991dc50ed67108e3b1c261c7419684a31dc50dde39f886086ab08843cc43398c360252168c2d10045) (q (ReplayFast.packedGroup 6 0x4545e8410184ca17aa068c615001a00ac242816901a229ec3e18a6f02020e140c7828d0516248c4ea861d09822a5c1fe83fb0255063e1c2839d089a167c29486010e161abc26083e1076104ae1478d010ff904063e18169020209e4146828b124627542d7861d152e1ff41318219043632b42f5818f1d6d0406537859f0a521134300870d0db219943858a590f8628640b4897b2172248c30e8a9702020a3c13187fd0f62086410d888f195a3bac34641018cf228644ea81a706aa417c12a840c81a30a143bd82850256034477984d7087604044cc859f0f561cca080c529072e045421d8225050a07447088501207a16644f4866b0daa2c6413190f1099e2c52068c1690bfa040474d80d082031714112861d020226644dc839d065a13144da82f109ea171c1c04101889e089414285290c5a1cfc280893b13d20b8458c40cf8202033a095c28512da28bc22687330e0e04ac3c98a36825705a40958e9b144904ae2fe8a2f089a1ccc3838daf0e1a19940e8828502d242e4488861d148e04ac13989c502260a3c1318f010ffa128c2c6823d1f6108b61ce81de841f15ec2bb857d058e104a0fcc6171409077e2fc82230b463bf20e9c617136d0606755896a825b2b4455582031449049e57a8adb040628a208cc2231c350346555909d144902464c780358c2e262a015c0350f7200d4015800d0c2a2b7c7298091164229e486587bf164102461e2847f0bfa2cac53c87f715be17d457f8169146202447d984511be21f2c1cd858d097a0e3c17f823d195a1a2c0c286e913de13bc06889a081232ad42958ab5060e26840e8820e806b00ac093812d16aa2bdc4158a99006a2d1408c8008806b0b142a685c1098a0e84238830b05521b1436186a90db21adc1ad835906fe1bf41df83c30ac20dec27980350aaa0e9431d81d301210466093812d0056003458d847f0bfa173c54c882f16aa05a43118a490e3e196c0c08119084e112c25e84bf15a60ff41fd838f1f663714345858d08cd060613e828114120b844af4119953217f457b81810d2604620c0c22516360e742fc85c1098a199436c86fd1bda13bc2b4855f030228242d1862f0cee1aac0984181845a0b840c081df12bd04c658d8a0906aa1e3c1d8412d801a00ac0938709025a298444781f9150a04c483041f9858a170426285290be60b7a098c12d111e17042628a610a5217f4537844d073a28641f589d504c604c477082e1124504c61ce82c50b821c3438586d90d6e417c37e8ded049a13bc72e83c0825b04b409884c50b82187458c839d065a089452341318c3a2d4a096c12d026208cc0fc42df88760b7a119c5c1098a0a142948ef305f208941968b09046638a47f9432d8be6167c2268eb10e650be651b859d145d0b7e2388ff3068e3edc36241f9850a14a45968b3f101e2c52098cae708762b6c3998a750e0d04b60968131098a17f438481f9089a1ccc386870b0db2417c37e8225034e13bc13182e10dd224447d9900f144907e6262847f0bfa0a1429485f3145e08940fc82e11276073c11986d50d1e363c13a81131e620c1c55542339bda06544cc41f993d21d9c4cc41319486427458a412d850a14a45788a2915b608942cf844d20be08ca093c615005600340968647001a00ac30a812d0e12049c70b869b02620b1430b82df1681049e006802b0c2a04b434d8131058a11dc0b48617024e0be452241318c2e2d42096c12d14be223c50b891312f104b638485bd025a385c098827d03f20cb416283b504c619ec72f83a1146a244c4d443b593ee388420a432d967a0aa4314871b0cf507e65728115131a289c11285228263385c09881f9058a0be451a82df86160aa436286a90db2216a0fcc5bd167a36ac4d941318b7a2b946d5898c825b07e423b82df058a0cb40b4812788fe049c6958131024604b46bb8cf717c632ac08d8fc51ef21302196c2df05f20b1423b847f02d2049c6b68a2d073a0ed414b82631cbe0cb21dacd6d051e0ed44b542f9858a11dc2de867b0e321c547db868f1bd10b7e2fe8a410cf61c543478e1f12ae0b7c13e82e114050b7e34790e9136507e62fe8aef144e07e413e828110720b844f041f995b20e742fe81f905be278417089311f0a1a4c33784f113190b86147818f0e790b7e2fa85a3078e26320fcc5690a262632093c1f905c2361c16f8a9305f21302015c00d024e0f2c3e88a7b16460454570830b16660a14294802b16011f4630a8b211c2e2b7c2a88a79146216fc30987bf8e2a1b0481d8afe836713d40d98e8a87970f2c3dccb3314f60a143bdcb01089a1ccc3838daf146643a44d143cb8c2a29e45188617165e2bfc3fb8adf08fe05a44d083cb1f6611443e584bd071a0e3c656868b0de313e437443cb956a412430b8b2f044a1fdc316894307961a4c874827904fa1ec44f743cb8d461dec15b83ca878b185c5974127801a049c37883c50f7200221e2c1270de20f1400442a988e20aa2378c1270de21efc30e87b9152d1f2e23f8e988f7f18741e28a968de3049c378909d0f7e1ee481a47bf824e1bc484e83c520691eae11285c5050a1c1c3d58daf21d226aa378c96d0256271430e87b9148d04ae29481d121fa209a093c6f10c2a049c09586170f722a52095c617078a2a52093c5bd0c2e089420a87bf0f722bcc4db8b4108ee19ec23f85230e32) (ReplayFast.packedGroup 6 0xac54c8979005e29e400f8a6d0c8e223c262838502d229e41ce85530b7a17d43de848502c6285c74d84bf09822a0c21383fb08e62f4403b861302261a3438a818109de14dc7a68cad1fa606344e9401f870a0c3453685530b7a1ef42428557087e3984160801f15060b1c2398a95080639fa017ca990c8e29e454c897914da010c4478a57098a05a41ce85530b7a17d43de8a17032a00bc54185fd013a0e2c1c480550d1617bc27786f90daa1b6c7a6862b13a613c41708920813b29e42a98a6d14ae121450b802f15060c5c021888f032a05a41ce85bd0bea1ef4260816307f601dc26e868d058213bc7f18cad1fee3f4c3e081bf036901de26287bd0daa1b6c7a6862b13a613c40958920808729b452b8a790aa600bc54182a90c8d00be2de8410802b003401580d1002a00bc1c282330bfa0e14004849d0a562c5c0e98375090a05a403b842106d21cd42c68617097a2cbc410881d148a08f411286dd0c5a010c4ad407782d200240e98385093a14ac58b838906ea121425986990c2e2cbc410881d148a17141ce82250c5a256c02180c7013a03dc03b82a71b1a1a7207bc1690e6a146c7c98dd9002e055c3f7909b048902760b483170bfa2c5c0e98385071612142ab809d00ee0a9c10c81e71d6e090c18984ed1bb2089c169811d0371031e1ce81d303f21cac13e81df17162db41dd80c716ed01de1c4838b038a1d5c6ea826103f209f45b681de808708941ce85c5089609e414790e903f21a4c34885a303be1a8c3578679220608c41d882350a1a1324175825701fa05fc194865b00ee010a04ec1690bfa1cd428d8f9306821c8c00b815721360a9a017c01501a200bc2348009022a074c58b8553086a207c1e2402f802a003401580d102d2002404e85cd0bfa121474d84c10ede1dac3b6823d005e06d410e829b0ec21a740fc827d0f8d00be7c98f05005d027624285571e7a0fb418b836b012e007c7c982d3013206e400e84c11ef2052c26587cd0ada0a6c078401f88a23cc46f08e4d1f590056006802b01a21214098801507160e1400f8abf08be063c112824d030a07447118195212a12dc1fe809d01ee036c00e80170342339c6838121010e2f5207bc7910a1e09e47c98fdf1c31027632e8f07034231f200fc00d02d20344006802b002a17f41c283750b9e04c4018848500aa12f4213817b0bde3ec427790df003e0a9c0a48fbd05c23d840888dbd0eee1e5413e809c803f044c2fc827901ee26ec4d08775130a265c4b589b31c9e394c00f839d0a56089434986911c263acc36c86cf0e3a168c376856f0c26258c16183bd051e08344788511026d03de13c811303a209cc34986650db2027414780f70d1a0be207bca232172243a04ec11303a209cc34886790d5e1a4c36786d91c423d840f8868d16562d5440a8acb1626280c2e2839d0a8a077c863879f01ee02747b28b6f035e03f415c41f1948228b451889c3098a388c116417b84aa1de413187770f4a205c3ca827d03e10276565852b0add01561c284b307fa10841b48f070e6a1b7402a82990dd10156259842107fa3c1c1c287350dba04742428fcb07120e2c01f817b1c2a027402a81d5052d05ee3bb87a50fda205c3e9844b0eb901561c583fd071200fc25983690b26121470a817b1b7d0056006802b01a200540b48131090a12fc213818f00aa09320c2cb2b16aa105459e4055890a12fc22f84c107f6109c0b183ed00aa06043458cad005e02640c281c709de0a9c13c90e90d261b643468b2b16aa3afc59e41858b1606140958067035206fc14d873c830b03840da829b1a023ce4265402f805e0db20c0c0971fc600be017815680ab121426083b712ea052c7914015801a05a400a401f8c9a060200ac02b062e17f4006848507da034409881631d3613041fd801f00aa09a411c84ef0bb2177c00a81c7038608f4153827905be04ac0c283ef043e164c6ec82470226052c15a8f3d058215041388e231ca62d5216fc48505660a5c3718f93100508e6134848509820fec37490df02963cf428a82b10355007e006802b090a13041fd8e9b02c617f41f680d1026232b404b8fe31e7a3e4415882c112ea00bc2a0801b003e0ea40ab8f7902260b7c27785d90bbe03ac1598371043e04ac11c808b0eb20bfc711861116a90bfe1388281121e23c44ab8de70e0a409a138c2710d26199436c84d913660be656590b912ad0b7e006802b090a13041fd83ed195a025c1588f9103550b3613e82811201082e2ab82cd09ee139a080c5af020106e66d887008263155c2e3865f090a05a415482c707160e141c4868b157e117c0c784bd049a36fc1fe84f91efe139c2f4819303320d8c2cb85af1bb606e413c90e90d221abc33c820b16663bcc098420ba1d21a4c33781d108be154c2df820b1c32038c0ab8f050fc90b1e24281690aae171c32f84bf0982117c1fd843f0d16133a154c5570b8e197c154838b07121a2c1638ebd0bde3ec427c90df00be3d840a48682858f155c2e3865f096636fc378836885530c5c0b485570b8e197c242836f09820dac04b8cad07f60b4c34584f90dd23dfc0cc824684ef185c5a04233846609960e989ba846708cc0e884170c2e2ccc52482770d2a18a408a850b02d62b4a126c2251376268420a89a8831f28c4524896b031e28d2119cb2f16ae26dc0168b41031f))) (q (ReplayFast.packedGroup 6 0x186c24590810c42056a0c3c54900290616142857e81d72d0c54b80eb12b9060632c893a82f72c642208cb282e70624324415b9de22b4454b8b1912ba01e40c481cf04461dcc2998e330d5605f46d785350b56189c26a8275055e436209cc0150c3604e4003801509223f3c0ad853d08aa14c4098862102d72d0c58c87ad1b861dca09cc007002a186c00a84911f9e3b542c3853d08b63c047b083dd05260ebc2988621152e09f464e41358742119408a85b70686103a098c621152d04b6104807c8217017416689d280bb0a1c13e828b1241001e00380558c360052003c00700a2005402e809900a204b4098805513aa282409a890280ab01440988055025a187c08541358e1e04543148f5482172a644af80eb8446073c08a82750d2e3d5202ac055210e0a2c481405d800e017204cc61f16650176028848b0d9a0a5c00a805d0132042c0c2813501d61244134826b070604e40b5410b8aae082c2e3865f087e1a2c075c13f09220a9c390811708021dc204cc01509220144245805d0d9a0a5c18b85fd084a10842c3858d019602640c280eb026a09ac1c1810b02d7100469041358b4e04d2075c0eb026b13ec15e40eb80a20a5c15980eb0996019c19d836c81d704d409c84fd0bd902662c685570416197c21f868b0f1616342c38135027213e42f6405d8916014404c8185002a12448718fe5052e05ec2308a911ec2015c02e84fb0b0e163436e814b1c0e179a04cc0150922014487185570416171c32f817a800f014400a815b002a1e34003878d034e187c0968a99168a045454c87371689001e003815b0029001e0b5848b030a001c0cf8173002a122c0c3816b000e169c0c2809902360c5c2fe8419031a06041158db105760c3c7998f430592176c0758139054e12641b081e6831b026420c816b002a122c0c3849121aa001c0cf85a7030a063412381fd0b1e1bbc1ce861f1532282419589ba831b0c5c2fe82bb061e3ccc0f581f706c20d2a0c3c16b030a02640c3836902f6163429c8da0830f0054248846082d702642ab820b0b8e197c0b5817b89160054248844308c23d84548810b092636d43d98f0505f6136a085c58702ca04d4085409989160c5c00a849121c610942c683a902f602642128593030a1c04003819f03f9026604c807482c72c6c5aa839d0b82058a0c2c7c3105e1e6c3be87a90ece206a0c0c1d5030e3b220bdc53f09160c5c2fe85571ba2197c0eb81d5037105ce1b48e150b2607f20b5c53f023a046c24583170bfa155c6e881d51c2a36c420c82d303ba0cd41b541639532282458d85f90446168c35941318c3e2d12096c447085e2d1208ccc5f192e04946254111992e317c0978bac81cb06542a584c5044216f407286f31e8e1a041de825281fb0b1431240e58aa6088475990a4811b3ef42f7405594120a1c4af4035940e16845ab4015806a00ac00a800d01ca01540468a7a80ab005401a805500a203f2072c48502d239ba046ca5904a22a1453784351bde248c4bd8051152e423c4ea90bb0cc61abc80f4055801a00540158035090a05a4737825100a2185c5408a9714d611b452a40358056005401a800c8087073c0f0866107fe36bc381401f86121a94140801e806b015424281691cde0144021808d1bde03941018111122210d401a411180a204b2072c43512ba00d456840d195a2433c4dc408d886a12140b48e6f022a1514046881f086a01440688203120e00d450e40d1886a250401a8ab2811b151402881151daa165c30b808d156640444cf408d886a045440f4055808612140b48e6f00a204542fc80551bde2aac31c893b02d60c2414081cf00f21b1407285070fad015602881150a8a185c02a808d08e62bf2046c48502d239bc02880d11fc22a9c49c808d16c61a9202ac0510a7a109c40f86388087010c028825100a9010e847804281ef2d0c1018a36808739f4021825100a2034424281691cde17e42138def011a03dc5a18ac113f225341f2811900f22d7c7748b5881ef12140b48e6f00a2185c4fa8abd1296088c31689a681a31dbc0b3405580aa2c8a021c05104a21e72015c02b002a003402880d114c22a5c53d8a6f0b360f940218a85061611c421a83cc81a3003400a802b00a203dc87a80d101fb185c53b40d188e6185c52e8def01a103de015800d002a014430b80431501034653b8a5501a2247a015c01500560032068c3a10549031e30b892e813b112c06881e080ef0c2c072402f93d22c645848adb04fa00ba02ac617163d00d61408172805743d40218051005600d44c789a3130e26e44d5899906f216dc77984710b360f9448e85d11bc623cc8378964806b015403b809d018e401c36286a3006a185c2d580f70dbe23bc13c8ed881ef031c30b85ab02e63b5447740c78c2e269a04ec617132901de30b89828057201404e80c703a204b4295802b00ee112c57385ab211e3b544fc894d217603466ff86de80572b6c5848307022a00aa04ec09d018f09e46e0409d83a2027429580c70eaa065c30b8809163e15e42de867b073a15c42be90d0818f04541848439003e3e7204ec09d018e045430b843503a22f441938adc818f185c55e409d8c2e2a9a03bc1150a5d015602a84390896264202ac97f086a25f2021c47f08a605a402890a6805f16dc3a3402b88720c8400fc571041d00560688015001a) (q (ReplayFast.packedGroup 6 0x6fa01cc3b9109a0cfc0418f0d166e030c0d180e7180a33440528cce8063091c011814b0292001c11e82a7052e07dc26084bf001e1b8c01883b71df63a8a018c5fd0746106c0df813907bd00a60118f610f91008e1238007004617241f982448047091c0298db900fa008c28780f109661e12011c007054e0a5c11e824700a636e40a8808100fa0fc40778f41079203b4071803d0922076c0fb8029096602ec83e8ffd0f0604642b481b100462afc1d9808703f210ac65c8133069a0c6400d8061007e08540968557057e04943a780310ca2389431b82e301262fe2011c1b10176017c3c1849103b60e1403a83371dea078c0118065024a02b43a780f90072194432a8fc31c4a18dc34482e304ba096c110868717f20d5c036819915d901b61ab820908663be467340658f06063401f822d17de10cc1ab8c6280530a9c14b81f7000e08f412380531b72054403e83f101de3d0401e849103b60ee425f80cd0052117c2048df700da0c6c15680231dea05b43e480650ada324c65386f5036200e40af8e250ca60b8c32d817f1a8501960328c8701f2057c32886cb035a019407c815f0cae3bd405982e50dd500a611e8247097e109c0298db9000e0a9c14b8151036a03340fb807d07e203bc7a080ed007a12440ed83b9067e020c014805f007e068c36b87c9016615b46498ca70dea31ec28882e31f86082461440b380ca03e40af8657190e0ba41728d588103187430b800880fb001c1538297047a091c0298db902a203b4077803d04f212f426080fb01560424268807d08be37dc18e8645063639647c681fd004501f60788569013606c404f849103b60ee442880750a7e371419a81c3037a057410081870a4201f4155815f1f86020432982090cb62fec0b78e2d183502ae19d851b0be2117a03ec1b117de08ac104834d00f9026e3af8c6c8103187430b8265153229241278b5480a7091c11e800702ae02043a5809b00a602d407087ce8103001c11e8247054e0a5c1058ee907e202ac259845f01021f3c29f815703da42fc19f82d706ce16143ad4081815602040ab40ab82ae143c25f90bf070a3e4a040c00f07e200ec259845f036a02041ef80ab1d8602cc3e740ab81561d6c19f810a8103163c2c685cb01ae02ac84b8f3303fa0204011420b800e08f41238157054e0a5c1dc83d7097a130422f838f06763dec33a85cb0102013c72c86830212061c71b820b18ce30d42ea83e8849b172c7bd4247854e001c1238fce847b001c24182a7047a091e2e48003048b169c2f5423d800e120c7e741d58ab2208a065c5870b2216340654025813e15ac01281d509360012012c6a7092a009211cc3f31ca1028e62e8c5f18b62fbc0518c3482232ff461f811118fa028c3c04235809a1e42119c40707ad01966aa8d5319d2307c0328d50846312f412f8094845b1f54096422b98ce2fbc2ea8209134e024423a89b8843f126c24a8c66841f126404a420b8ebe174c1f4840b024230ca0c2c429041a129c25281e505ee082c0c241e183c22df2106c4290d4e12842ea834f0ffd082e0518cda840b1d941ec40998172026480040df81c2037c0298f9e83f331a407c8c9683e31724027418f831e33c20f5cc911ffe317a0f3c3a307ae0f642e586fa83cb2f6467581211a1d07865ba8b6516fe028c5bd41dd8b92122483e83a302920f620ebcdb90995029e07d80070772017464e82ef18c2029c24b86ba83ab323424b8c8883a70b2c1678558838b36e47b08156835b06b463a86a108f1061e0c38c5a837f07b40fd852683730fb4168836c835f0f5c0208d6e83570d84293419b868a147c4009008832f160c2c383d8831f32ec6058ced0146339a096cc15025a341a099c18f10162092094c7310e8604cc094418f9f8631a2092cca9024a313a0c6cd3d0fc610ca012ccc71a2a347468480a3182d0006012800101ce2e820c5c1e509c61d420c4cbb50242314a0c3cba90242311a0bcc123193503ee37380fb02f10616672812117a5042e22f808102ba35a202ec10b00ba06120bdc37d024f049c53040718342172c272807082f3346c07c8c6682e70fe41fb805e82d713d40d5416389ee1e5a0adc19b09d6156209cc5cb0ab104d626f8558824731940918c5080e301c47848e49055601cc0bc404f81c2037c774804e81d73abc59b409981723c2c79040558662062a017c42f08822c22003c0070c4200bc02a80510c362cc2003c007005500be00a815b00aa0144017861b140d00be02a80510132005400380eb005e186c0b58138805f1244247805107ba11ac1f385b71726186409c8223026a00ba075c05500a2005424883dd013211ac003815b06fa186c1338b19152e11043b9827d0d621abc35186d1095205640b1845501d605ea0b1c05109220e445688d210dbe0a4c4ae415b8c42005209ac3e3172210c2075cf6101be0eac2114099800e015400a80510c36081202ac09901d601545044099830e015400a8135013104e65378a8507c6199a09ac0eb002a2a6458d87730d6a19fc3cf8255099e2d54262816281d7187c00a4007800e03ac00a861b026901e61408078826b14c400a4079839e01e4299871281d7001c00a80eb0c36188459840eb802a186c0038139026a0a1c0ad80150c422d0c21780ea826b056c00a861b02e625344ae8923085e04d20adc187002a) (ReplayFast.packedGroup 6 0x144757801909961d8c012809501de03b47a081511426186c1b6817b02f1009e0198007000200e40118029053605240cb80271daa391c31e402985360d4c02885fb0032132c3c885830b0e1d8c3018099012a0f5401480308067001c000803900460ee47e785cf009e000c1fc83f7003a08d40a480331f921f140f5845d00a6051c6e38c7907d230f2029cfcf0b4e00e40038fcf009e000c00e83f700023d240118235029217241fc80330f8a11741d183df1f9207ac3ac814b0b9e0ee42f4819d18f20fa41998c0706a23362019c219043600cc680404f800e3f3c00080390046394437b85ef06a6071c5eb80b902920136026850e8073053c003848d0906000401c80510536013c04a8ee9201605e430d817a809f0144003848d0906122414d8153000a025400c821b0b06161c30d862107b6281c54b835f04fa348201cc0070906122422e80391dd2000c3c84039800e120c7e785cf09121174216848d00020ee42f78f4b1af20a6c0a9872f1aea348c6b880f305da02bc35d4035806a2d5c4dc8e57152d00de6dc80e1038a3ba4027884b049a0f5a019c729001500a60e98d00801f065c075800e804f394410740258bf6055c85f829b00ce00640f481f50305008e6dc80e11ec23ba40f88197022e3b540268230800b025430d86210aea2a5c5a18af5022a151c03b86fe80030014000816102d2001c09f8141053a051400c8197001e0bd413740199c8e182c306845b0a3237da002c005000205a4003813f053a00640548445193e00763c6861b0e5d006600081691f9d00167b38001800a39f400c800500020a9c14986050c0e114c22b865d076e064200cc005000e008c000802900320a9c14980510bf609e428780f102121344302860708a6115c0d887cf096603ec1a9801d0baa00e42b4809b004a00f40a8809f004e01540c081a7152e00cc06840278602143c259801d08ae12441dc81670eae00fc0e181871c0a009c01b867d0d7a3e641738c4f022a223c50a819512ed00960ab83d70cea02d4037835c803b062463340018052006401182a7000a0a4c02885fb000e000c00080530292052c0cb83d7012a08c401286070039014e07884d1043e014a000c007000a01441538293003200a401187cf0292052c1dc800309320f5c029800080530a9c0028293005243fc73e405588ea031c10980908073252c10989a68067045407b4029800a001c153801900660144149802900ce17ec25f860508ae3f940458157002e0b741e483d30b2900ce00380510526000c014c03100520252018c49921fe097a00ec1d900e2007478d807303560e42014c4c121fe12f200cc023054e00141498051000e120c0a7802900060062014c32f01e10066003848d09060a9c00282930bf600a41c8808901763c5c789833d06be021403583010032056a014c0070906001402880950cd2008e153800500a200a47b08db9000e055c011804f0b963ba41eb8f7b0981008e6dc8157000e032c13c8ee907ae0f642e58f7b0932008a014c005054e0a4c06f8051000e120c246814f00523ba40188095094e12945f281210fe900c60188007000a3ba4241848d0052053c0aa82a70526037c6dc8051077200cc01c805391b6185c3b44039841a062c369403383ca344466f8cbf09420312018c007000a3ba4241848d0052053c0aa82a70526037c0658db900a209e41dc8509006206140114031833e068402c80dc8053016c070402391b6185c12c4005854e001c1dc8297047a091c24880230292052c11c8f610ad600c404f802906ea00e41eb84bd000200cc0af86510ca618dc31a805301020f5c11c818b0922057c3298635032e076c1dc80050816015418f884d070a14fc03f865d049201842e581ae80ab0f5c17983b908be10241d1814d07b20d342e587510725014e21381db077202042ad85650ad232d45b98bbb18022dc471687f120f23e5410386e48067001c1dc82470922008c0a4814b047a08e47b0803100720f5c00084590316028a000c09f0ad631740af8bf30ca219540198641000230e46448c8101d23d141258c8f031631da01cc0290062001c11e824700463d840a4823902960a9c14b83b9096602043c085690e2200e408880a3025e102a01cc1bd0a721eba014c023029600c404f8149000e08f41238f610ad608e424882a7052e076c1dc8039010206d40c5802902be194432b86370c8219cc0298c8d17e6321c191840a8073091c003823d09820fc4011814b00620304425809f02923d842b5823909220a9c14b81db07721a640da805f007e068c0e180270052057c32886570c6e1904339803900a715b403280e91926092c63d4039991a2fcc64382e506462ec2018c0230292001c11e82471ec215ac11c814b09220a9c14b83b900d207b40fb81fb00623f1439a80bb097a21341c28331071a0fd41db8f0d0016030c1d3803907be0b6c029856900da02b40af86510c82039c621813516d20152036c33100da062c09a81e100a901b60e58b831ba5014e2b5800707723174029815f01422fca029c6510c82039c61c40398b960752018c2a7052e008c0a48007047a091c7b0856b0472052c24881db0772212c26084bf019a00a40af86510cae19043398031036a062c029884d00723c342b680c301ce019660481a51995014e034845f010e17f420d875109be)))) (q (q (ReplayFast.packedGroup 6 0x3b4c1eb80ed007d01be30b889080db015c01984c680af002401bd08f000100ce0288008804f073404e4023919221e445a82031111002601184ad004e00cc00488d508a200dc01a88eb1162228c45f837500ae232c1b98f9906ea228c458805711960dcc17985b9029237dc37d851902d5015e44085bf060e15441ce867b08ee1c6438b86a90d6e0d641628e8d11c500de0048033004e235401184ad006a0e2c2fe87791126220402a85ef1f6213bc5348113006e238c75e85c702c63d842ca81491c7100de850885e801300cc013802309220054000800908a20e3c1c68b4500da09da004c023092200540378033095a117c00a800101fe002402b801b1bee00dc28c831d1fd1002608982650012185c5228b51152a408c6f34071919a23044418501112900ce0388035006601c42138ec700eb14a430a887306ee2252038c6150c3a00cc0378b19148e2a5c142804f0e0e36bc87489b880df3aec0004033804e12440198451002a01c2019c6150052109c46088cd114a00d444a839d0b3e17cc03788830066160475c870b1d6623942d384f51f4100ce1318ebd0bde23942778b0710c1009e0138409004612b41ba8427006623ac22f88bf070a0e3c1c6854511620c2c23a8e0f0d8a18a4354871b06b2185c16088e70d161bdc039c67b119500ce0138023095a0dd40198385071e0e3403980351d7607c434583530bde08e40b184ef01c61854441886111ca069c3434073806a10243a6868b0bde13bc30a88c11166390c2a385290d8a203c3678279218215ba013c023084e01cc01983850922000400a8ec700121024040802680e718540118033070a124400080151d8e049c0408b19152e291c1428115044a0b52036c5c9020100ce204845e804700cc228802300da235422880718c2a235a037c225110501b6011842700da23ac45f8035073e06dc26088cb0b7a12141ca88b080db008c01a802309821854036806f09062332037c52908c617dc24288b30616390c40786c50b0216a475e85b101fa2392036c615118101ae30b88a080cb16cc2df887e803f045400f4021850a0a3448f401b8036008418d870080c31874568405b893e20d413f883280b32a54140895a80af37dc6cd81e7063a015c35c4035806a3f7202ac58916b9014e1c2819a809f1134399404d8b3e1eda021c617117900e630a849c806f03bc00a40358c2a185c4734033898211fc22f4031850643e2001c3f3000500a624880148047130400ec4910906005200cc2810085005e02580450731001e009804701b500164ae8ad1152e01e45a14001800a0a84000400580320014003801700020a7c3c08f6d0fc9001e00280190002036414c8128800b001c00c853d002e001400080df003a00a401c40198002005c14f80190002005c003801d80a2043c01b4007800e005c01883f3000600140f880330dba0004134823507ee043c00e80bb00461cd200ec007000a00c40f8801707e6000c019801d0e42327c2168f0f051100ce000829f0002005c01880070bca0fcc00281f1000600cc01a87888067001c00b803107e600041fb85e508ba00140f887290d1602ec0da40318002005c14f8f531eda00cc01887e68067000400b810f000a09b40e08fcf1eda3d4c01884bf00723fe439a833720a500c60008017053e3f3c00cc4b31ea63db40da4017800e001400c84c10062000425e826b00a209a40198149002d00ce1eb85b90082371422f403180621e1c0004031802e05240038005003212f421384c10002005c06c811300620f5c1798299053e1e24019845f07460f642e58e73006b15a43b04033909a0e140408565004e00d200cc001002e03640038031000a00640a48051009e0a6436e4019800a000400b80d900620a643ac821f0129005e00380310002005c00c8032802f00c40038005002e07c4028804c802f00c4000801700670a642654017806200cc0038005000236e4738810707ae005c136829f039219d40d44033800a00040ab829903ad00c60028001000e00c426084bd017643fc7e2833b1ede3c0c7c9815705320a7c076843700660c540554033800e00140ab80ed000209b40e0853903fd00c60188007006600140008053007201a42e4814903ba19740d7405380620144002800701520524027c5c9040900e614c879080630004002809504be126419d8630800b053c0a2800500a200c201bceaf04d9001601b8007091a120c2448004806f053c0a28def006100ce7a980008063000414c800709063d4c11a40299ff239b47f240239e1e002a00cc483006d000600082a300020a6c00380010072006401b80291b82008a014c3f3036e08e42f78353007a36f2011c0010536008a013c82d0c2a1a6c5228b41004b16fc88a40238046044c00380010072006401b814b0d32020401283f107ea34047e487c500ba090421384b31936159c2b187610ff2071c02f80350a4a185434d835117ed0096011814b0292001c0008039003200dc1a984c1097a0f5c7e28dbd05e61d643b08d01014d008e000829b0032001c0008039006e008c1fa83f107e6132c3c880b9015605e434c85671a02017c02e81c70161008e26084bd01560a6c2654019800e009c0018007000200e40118033004e006408980511f163abc04a821d0a7a186c3108427034e281c54b827d1eca126c65040198006) (q (ReplayFast.packedGroup 6 0x3e742bd85710aee15f480e4017816600d4059831f009a23ac46084490b3e005c40c847f02d2225401f8fcb007a12f480d8883044a00c442485a70f45005e02688d7063e02cc22f80af0162230447583070a8e20640b480170d8a41646c588cd08c6440200bc8c1060e0c7c354807b11ca005c3a68d851199013605980b1060e151c057831f009a01cc22f8615017a235436284750d520d6440c816900f6238c16288cb017e193a039c61500ea013405980b1015e0c7c039867b11961224061839108c202a42378d7c818712240b480bb80be01da039c427087a1114054847f097a0fcc0394075809a02cc05880af063e1c6438a86a30db21b0430a80bd0176122403a8427087a41f405481490b7101d61d185c90bfa14ac19282b7017e214c03a82c109de13d437688e2817f0fcc30d80a8817b2afc70788d481771c642fa80b301620c1c295831f1032185446585bd08ee03f403d88e2809b02cc30a88be802f169c26285c907e63b1c71a85eb10e613ec4418221002e170c03b846308f6013446b407b899e13d4131807a816b120c0b48076816737042d580510162151c057852b063e39f42138607016a024c22980610166234c45e88e908ea383c5c786c503e60a4c44881cf108902e62ff8609015102d60288617098d02ce3ed8f690011024e02884cd01261822058c0b3015b22c405680b08167185445940af86f222cc30a8379116202bc058c051115d02be1bc80ad8c2e22ca055c19305b102a626688dc814f233405380510c2a232a053c6171191029625a80088147014454b40a187fe36bc81b839f086a418a037c61b00dd01862578060813f0104000409d890601da03cc3f300f1026e792800081271884266407f8002228203dc5a70b8e3a142678e3505e23a2c1348f9900f5019630f806e80bf024c03f805f00860fcc263817700ca185c73e842708a64454469405f8902017a03fc07f21ea024e1f9803480ff0fcc03f88911142024c02183f3211e21bc2d1822311c223a42dd8543098a026c12888d2813717e41cf83090dc2436c6f7884481270fcc473861511d101fe03f861711c901fe021861d14a601fc10190f5110101fe2a184c50086187452982030c2e2294440852b00fe235c2b9847b0746114c6ee841d10e61afc29e8113060a088c13c84e1109101fe29585430b6a13142fc859b073e0c2484785ab10e63b5411190f31091010e46083f30085017e16b805e80fb000440c4007800e01fa030c00700c101e6003807880ef001c03e403f800e00fa004c0070011006e003801a8097001c0b14049800e05ca023c0070255011600387b08083001c325403d800e385201dc0071fd100ae0038dd8804b001c6df4017800e342a009c0071a0100460038cac80171a2c003c0070026024c01d8041001600441b68007092200aa008c0070022004e04d800c802300740494007800e05a40038483007a01047e6800b0026004401d81570d3212fc229811e800f005c00580410026004401d803d0a2e028408f815708c6001c3ec861b0fc1001e0498007008a04540124007800e01163e1861b0f69001e0038025900e186c3fd40078126001c03788110f4210d4012400780260044049811f000e002c04f837d085e186c11281230c7e1fca00bc1450d3e01dc023804b0475002e02380450092012c04e80a3002e002c04980010b5e396c34f40a389220274049804500260044025814f023e005403b884d074612cc6ce8392813b028c05280a7096212d404e829d0c1d029e05280a30126012c05e8001028a1d4c76640a58d3e028c0498041007a124425884b707ae0052051c0930002001c0518291012600ec01e8157003a1a7a051c09309961e4419d8f6e8143011c020803d009612243948232813f186c3d4409d808a012c3a9853b0725026e248861b0c421a7c02888288127024c3a080510e75024e30a874881171a6c57b405f8136017c86681031da6024c7eb405f9da60c0c70281bd0b96155c32f808b1fae017c00185e51fc602fc1c38fbb054d022e1d385871da638142e585570cbe022c1b58e9705fa1464607817109a9022e2c885870a0a0c3429b808a81373b4c1818e05037a172c2ab865f07ea1d5c2d6409980020162049c2d71d1502462d1905c811b000443740058c42186c002401f8872007a045c5571c0a149c70181748113064c0ca8e0516a1021604283f300f902161f9848300ed01762e1805c8107220447588cb1162244c471407f86060eb402f405d8a9e06546fa405b80ba016a011c023098501f600484bc80f3002425d4077807a395203ac4e90b4e134c7a19055046e1b1a038c06f07e62c62037cb110fd603d202cc05910b201bc02c87a710b101be310805110b9016642a88608043008402c406b80d60992036c485219101ae30a861d1371016e02d879880c312ac00440579e7a0db42ab8974807f00241fe83fb07e6109c01f8d01005217fc02b8615217900fe00483fd07f60fcc0148427007e04ac03a403f807e015e30a8070807f09e43fe85ff00ba016a019c06115a5008e04682a68013008c004845300ae235c02884fe8047015c004806d0066115c213804300d611b401184830982423c0378617008601ac2368023090614ac184839f00ca21fc4378225072a168c0bb816707121c9c0e887bb0a6a16ac47086431c0a) (ReplayFast.packedGroup 6 0x6c1534021806a005c038802101a2185411183b90bf202b433d8717004e06cc0354027812200b2010c059002e00d404d804d077205a402286150105007e26284cf00d5005e00b84c7002e212404f80d9110601c40e7801f02d200fc460803b0056029434890570d5a0c447c4401781b2005c01a861500e201e405681cf00e6009c02d802d0cf61c5c35b84770b7a0e7401082c51d1a01aa013cb0d1bd1005e30a801700e201e40e78545011a1214019806900fe11cc0168081004e19c45ca86c880670e1401a8615002e01fc0388f3508e601e42de83b907c200b401980370582379435b87171dc6016201bc3851cc23c8c033834a80670fec1c281cf0562023c02c8ee31bbe2a1a00bc47d002e11447208f31070a3a6c02984b9006a02dc1fd83488043098c38b86b7073a16f472f8de500d60f8475e401782d2185403c80590aa601c423e81cf0b7a0ee401a807704260fec0398225002e095413482630bca002c2ee85e30d0a009401980ab1fc5005e03983fd00f2084c0e78017006e016c03d802100d613bc02e40378a2601ec035401784f20a6c01b8513002e16bc035806d0716012a038c0711129012e2e3804b0bd1017e02f809c80e31854038402b803e167c01d802a80a3016400f8ecf112900ee44182251182007c33c803b20be239427a82f10b4e05f42f48255045e445c068403b803e171c4728883044a417a017c169005e0362006c09b001900be1b2829d054605a40068001028201441508145028604fc20f80750c3e00bc0c7861b0146045401d40518546025402840759cb20a7403a409586ca041478383dd012a098c7b8402f8c3600ba024c0490165029602480d28143012405e409f809242f204dc0491025020e024808280b7012402d4035809200d204ac04903dd0236024852c8117012410b40638092018a044c04901a9021e02490d48103012455f407f8092235203cc049108d01ce024888080e30124449406b8092238a034c049114501860248b1a809f01245a3404380922a2a020c04916a900f6024895e807701245a2403780920a5a019c5fd075238f2016c049117d00ae3858486804f012422f40218dd220c40648f00802f01840b48017001e00fc00fc01f11d5005e02480090c2a029401a807907f6232c00b85e50bc6098c2ee800b0e4a11cc23b88d5116217f418b80971fc60dbc2ab82b2802f0a9c13c888100b2224c28984cf11c5003e01b800f006a005c01086150a8a00dc00785491f9e00544268b41148a16fc0578435073e2a5408a839515e63b0c4db8b511bce428404486930ad23f6200bc037001e00d4019852b004218542a48fcf002a005c5a0802d06122a5408a803d136d008601b800f1f9e05a401b800f1f9e008400e8034804300dc007803516ae15247e78015148e01dc00b807116862a5c1128285009e0284383401b84f2077a00bc0050056006c2dc847b109a0e8c03b83f107ea032400b80a50e6a36a46cf87df0726017c3c085690e221d44039809e802f00ac23d807701920fd41f8801b0b72213400b8dbb1fca01a40438021000206d43a88ea500e606ea010c47b0175005e23d8077003616e4426803b0042005c021887701622282010c47b008200ec01580770192006c23d84bf08a601dc1fa83f10b722134000808b006601ac0108013051e06d4060800680430204057807f0042084c0134041829600aa01dc02b023a046c23d84bf08a601dc00d85b90bfa00d4000814b0b5e06e411380ca805711ec1d18425109a377400280090efe0fc428c801b0b7200ec00085af0056175c79b403b88f6377422983a321be213401d401b8186006c4278da9027a11ec07783a3000201041e9807680370524229884d0746437c00d803b802e033c30a88a4803711ec00d80ef1bee0c7428c884d0076000203fc037001e01fa01bc037010101fe4ae861512b501f6131801980323f3a028c01908b9012600780378c2e007e01b8051098d006684780da801f006400f800f21ea0132007c00f003f026c00cc051003200dc448401980a200dc00c88d31cfa114c05c401980a210248478e7d08b6012403f8051211e023473e84271b8209e400c88bd11d205a4004805f08da029a00cc1cf0b5614d4281801f00321a4c2ae813a8093423c6e0805105260004422400f80a21cb2002c29d028205a40b08165000a012403e8fcf091241d400780950c421d1419c895d02622b4405f9121137101f60638049800a0a740b08165009200040544005853a05a40b08165000a014403e80498b92098c2d491170092001c0e18074800b05a40ac87451f9e03147928f2d052a109c19c80050bc22b24546813712a9003e0078ed881bb0004026881301b7014406240d9809a1d14028881280eb01d478f40d780020342045c08b0c2a18ca067cd9b10a2033a054c0510186206201cc3d11e7e178c0544033807200ca069d06d11d503464398617011a0144438861510e5033e00b88a28143045405040a589660292040c5cf010103362fa80e48197375c1e74045851e0112063c169018b00043a240bf8672034a049c169012605a440c40bd8d9a186c13d40b381662d2430a8b468167186c30f8b548147187c310861b01462a62058c203110902be41690f68007000c75d40a98bba033a03ac229048501ce2e385cb0809013626687e8807b))) (q (ReplayFast.packedGroup 4 0xa9a006c7fd0013004414f82110012008400681170e72022c04481d10032008c200401d80ca007200cc0190bde3af4277801e8047008400c829f011600340e88011011216bc10885c90bd213bc02e84cf00910086008800f1d8e00a4009400980420224004800e8043003c004800d0116074400882110042008c02440218042003a011c05d09de1a72010c29f099d004600780110012037200fc05d00910076037806080230004038805b01ae0044007800100e60844151829f00220264289801d0002006c2df823f08c60214009401d81120034050808b0032144c00d861b099e013a00dc4cf00810036006801a80230374000829b053e0a8c007803f0012008c1f980128013086410d82a3002201dc004864f003a004a00dc0a31519003630d86150085001e049816907ba00040178165001a043414e8007106100360b480050032003400bc2630001004e053803501b2002e0b4800b002e01c401d801b0d22150c009804511c9006e00b800b110601c401d866d0d22004c14780450ffa23941088059032a37ca009c00b00a20342005c017077201c42de803501360134010861500e605a4242805900ee0fec1fe802d0026011c1ce80d10036178c2d182690016177406680251fc6025c0358f910a3a00e416981570aae015c818401b803e) (q (ReplayFast.packedGroup 2 0x46000800b8126004c02f80d88013003c00580110922186c03e803d0006018c05180890426073400c8007001209e4289801a8023003c00180150025000e00280028017185430f800f00162a344aa8089044a00742cf80870061002e008801500162332001c003001900461f980b4801700a400540098012) (ReplayFast.packedGroup 1 0x2c0078001002600240084001801a005c0018001000a002401780551cd5000e00080030002003400385a4801b00340004013851e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22056 : (runProg 6 (evenMask 217) (s22056,get4 s22056 0) p22056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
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
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h10 h56 h64 h78 h79 h95 h96 h106 h114 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u91 := (R u96 (R u95 (R u79 Z1585 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s22056 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1125,(R Z5402 u127 127),Z1125,Z1125⟩,⟨(R Z2290 u106 106),(R Z6899 u10 10),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3183⟩,⟨⟨Z264,(R (R Z4811 u78 78) u91 91),Z264,Z264⟩,⟨Z1508,(R Z5563 u93 93),Z1508,Z1508⟩,⟨Z2432,(R Z7107 u10 10),Z2432,Z2432⟩,Z3574⟩,⟨⟨(R u68 Z580 68),Z5086,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u68 Z1863 68),(R (R Z5760 u106 106) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),Z7412,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3861⟩,⟨⟨(R Z888 u50 50),(R Z5251 u87 87),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u56 Z2044 56),Z6336,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2929 57),Z7840,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4257 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4723,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1239 57),(R Z5447 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2345,Z6975,Z2345,Z2345⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R u4 Z339 4),(R Z4846 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5663 u106 106),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u64 Z2471 64),(R Z7134 u10 10),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3674⟩,⟨⟨Z654,(R Z5113 u93 93),Z654,Z654⟩,⟨Z1925,Z5794,Z1925,Z1925⟩,⟨(R u117 Z2745 117),Z7448,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3966⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z5283 u87 87),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u57 Z2095 57),(R Z6731 u10 10),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2953 57),(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4761 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1335,(R Z5501 u91 91),Z1335,Z1335⟩,⟨Z2361,(R Z7050 u10 10),Z2361,Z2361⟩,Z3422⟩,⟨⟨Z384,(R (R (R Z4867 u78 78) u106 106) u127 127),Z384,Z384⟩,⟨Z1765,(R Z5686 u127 127),Z1765,Z1765⟩,⟨(R Z2505 u128 128),Z7196,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3735⟩,⟨⟨(R u95 (R u79 Z737 79) 95),Z5162,(R u95 (R u79 Z737 79) 95),(R u95 (R u79 Z737 79) 95)⟩,⟨Z1970,Z5835,Z1970,Z1970⟩,⟨Z2806,Z7508,Z2806,Z2806⟩,(R Z4044 u78 78)⟩,⟨⟨(R u68 Z1010 68),(R Z5320 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2213,Z6764,Z2213,Z2213⟩,(R u57 Z3013 57),(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4783 u78 78) u87 87) u127 127),Z175,Z175⟩,⟨(R u96 Z1432 96),(R (R Z5541 u93 93) u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z7072 u10 10),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3527⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4895 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1817,(R Z5724 u127 127),Z1817,Z1817⟩,⟨Z2648,Z7297,Z2648,Z2648⟩,Z3805⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5201 u87 87),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2009,Z6016,Z2009,Z2009⟩,⟨(R u56 Z2871 56),Z7683,(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z4170⟩,⟨⟨Z1100,Z5371,Z1100,Z1100⟩,⟨Z2242,Z6865,Z2242,Z2242⟩,Z3093,(R Z4552 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4653,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1135,(R Z5417 u127 127),Z1135,Z1135⟩,⟨Z2295,Z6911,Z2295,Z2295⟩,(R Z3205 u128 128)⟩,⟨⟨Z277,(R (R Z4817 u78 78) u93 93),Z277,Z277⟩,⟨Z1518,(R Z5569 u93 93),Z1518,Z1518⟩,⟨(R u79 Z2440 79),(R Z7113 u10 10),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3583⟩,⟨⟨(R u68 Z587 68),(R Z5094 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u53 Z1879 53),(R (R Z5767 u106 106) u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),Z7420,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3875⟩,⟨⟨(R u114 Z899 114),(R Z5261 u87 87),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z2061,Z6520,Z2061,Z2061⟩,(R u121 Z2934 121),Z4281⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4728 u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1271 121),(R (R Z5463 u91 91) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2349,Z7010,Z2349,Z2349⟩,Z3337⟩,⟨⟨(R u4 Z346 4),(R Z4850 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u1 Z1663 1),(R Z5670 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2476,(R Z7154 u10 10),Z2476,Z2476⟩,Z3684⟩,⟨⟨Z661,Z5131,Z661,Z661⟩,⟨Z1948,(R Z5801 u127 127),Z1948,Z1948⟩,⟨(R u56 (R u53 Z2755 53) 56),Z7470,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,(R (R Z3984 u78 78) u87 87)⟩,⟨⟨(R u4 Z978 4),(R Z5290 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u121 Z2126 121),(R Z6735 u10 10),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2976 121),(R (R Z4368 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4767 u78 78) u127 127),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1340,(R (R Z5508 u91 91) u127 127),Z1340,Z1340⟩,⟨Z2365,(R Z7056 u10 10),Z2365,Z2365⟩,Z3451⟩,⟨⟨(R u65 Z418 65),(R Z4873 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1792,(R Z5692 u127 127),Z1792,Z1792⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7216,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3741⟩,⟨⟨(R u95 (R u79 Z743 79) 95),Z5167,(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨Z1974,(R Z5846 u127 127),Z1974,Z1974⟩,⟨(R u56 (R u53 Z2810 53) 56),Z7567,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5330 u93 93) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2219,Z6783,Z2219,Z2219⟩,(R u121 Z3028 121),Z4481⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4790 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1438 96),(R (R Z5546 u93 93) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2404,(R Z7078 u10 10),Z2404,Z2404⟩,Z3534⟩,⟨⟨(R Z518 u15 15),(R (R Z4902 u78 78) u127 127),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u4 Z1831 4),Z5736,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2661 u113 113),Z7332,(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3823⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z5214 u87 87) u91 91),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2022,(R Z6104 u10 10),Z2022,Z2022⟩,⟨(R u64 (R u56 Z2877 56) 64),Z7723,(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩,(R Z4186 u127 127)⟩,⟨⟨Z1105,(R (R Z5381 u106 106) u127 127),Z1105,Z1105⟩,⟨Z2254,Z6878,Z2254,Z2254⟩,(R Z3100 u128 128),(R Z4577 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4672 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1182,(R (R Z5424 u91 91) u93 93),Z1182,Z1182⟩,⟨Z2319,Z6940,Z2319,Z2319⟩,(R u64 Z3217 64)⟩,⟨⟨(R Z302 u15 15),(R (R Z4823 u78 78) u93 93),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1539 96),(R Z5579 u93 93),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2454,(R Z7118 u10 10),Z2454,Z2454⟩,Z3593⟩,⟨⟨Z595,(R (R Z5101 u91 91) u127 127),Z595,Z595⟩,⟨(R u117 Z1905 117),(R (R Z5773 u106 106) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2735 53),Z7429,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3879⟩,⟨⟨Z911,(R (R Z5269 u87 87) u106 106),Z911,Z911⟩,⟨(R Z2077 u120 120),Z6677,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u121 Z2940 121),Z4305⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4751 u78 78) u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1311 u10 10),(R Z5479 u91 91),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2353,Z7031,Z2353,Z2353⟩,Z3353⟩,⟨⟨(R u4 Z353 4),(R Z4857 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u65 Z1698 65),Z5675,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,(R Z7161 u10 10),Z2489,Z2489⟩,Z3712⟩,⟨⟨Z668,Z5146,Z668,Z668⟩,⟨Z1954,(R Z5815 u127 127),Z1954,Z1954⟩,⟨(R u53 Z2762 53),Z7475,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4001 u78 78)⟩,⟨⟨(R u4 Z987 4),(R (R Z5297 u87 87) u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2159 u10 10),(R Z6741 u10 10),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z2999,(R Z4389 u93 93)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4773 u78 78) u87 87),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1364 u31 31),(R Z5525 u93 93),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2376,(R Z7062 u10 10),Z2376,Z2376⟩,Z3469⟩,⟨⟨(R u65 Z428 65),(R Z4878 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1802,(R Z5706 u127 127),Z1802,Z1802⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7232,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3760⟩,⟨⟨(R u95 (R u79 Z748 79) 95),Z5175,(R u95 (R u79 Z748 79) 95),(R u95 (R u79 Z748 79) 95)⟩,⟨Z1986,Z5866,Z1986,Z1986⟩,⟨(R u53 Z2820 53),Z7635,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4130 u91 91)⟩,⟨⟨(R u53 Z1038 53),(R Z5335 u93 93),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2224,Z6806,Z2224,Z2224⟩,Z3062,Z4506⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4797 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1470 u31 31),(R Z5551 u93 93),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2412,(R Z7087 u10 10),Z2412,Z2412⟩,Z3543⟩,⟨⟨(R Z543 u91 91),(R Z5071 u87 87),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u68 Z1848 68),(R Z5746 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 Z2671 56),Z7349,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3833⟩,⟨⟨(R u65 Z840 65),(R (R Z5227 u87 87) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2028,(R Z6161 u10 10),Z2028,Z2028⟩,⟨(R u57 Z2916 57),Z7755,(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4245 u87 87)⟩,⟨⟨Z1115,(R Z5389 u127 127),Z1115,Z1115⟩,⟨Z2273,(R Z6888 u10 10),Z2273,Z2273⟩,(R Z3104 u128 128),(R (R Z4586 u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4705 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1219 96),(R (R (R Z5430 u91 91) u93 93) u127 127),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2328,Z6944,Z2328,Z2328⟩,(R u64 Z3270 64)⟩,⟨⟨(R u79 Z322 79),(R Z4840 u78 78),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z5586 u93 93) u127 127),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u64 Z2462 64),(R Z7125 u10 10),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3613⟩,⟨⟨Z619,(R Z5107 u93 93),Z619,Z619⟩,⟨(R u117 Z1913 117),(R (R Z5787 u106 106) u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2740 117),Z7438,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3884⟩,⟨⟨Z947,(R (R (R Z5276 u87 87) u106 106) u127 127),Z947,Z947⟩,⟨(R Z2082 u120 120),Z6714,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u57 Z2947 57),(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4757 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1319,(R Z5489 u91 91),Z1319,Z1319⟩,⟨Z2357,(R Z7041 u10 10),Z2357,Z2357⟩,Z3384⟩,⟨⟨(R u68 Z372 68),(R (R Z4861 u78 78) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1723,Z5680,Z1723,Z1723⟩,⟨(R Z2501 u128 128),(R Z7168 u10 10),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3725⟩,⟨⟨(R Z677 u10 10),(R Z5154 u106 106),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1964,Z5821,Z1964,Z1964⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7480,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩,(R Z4029 u78 78)⟩,⟨⟨(R u68 Z1002 68),(R (R Z5311 u87 87) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2189,(R Z6745 u10 10),Z2189,Z2189⟩,(R u57 Z3003 57),(R Z4413 u93 93)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4777 u78 78) u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1398,(R (R Z5531 u93 93) u127 127),Z1398,Z1398⟩,⟨(R Z2395 u106 106),(R Z7066 u10 10),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3475⟩,⟨⟨(R Z487 u78 78),(R Z4884 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1813,(R Z5715 u106 106),Z1813,Z1813⟩,⟨Z2634,Z7251,Z2634,Z2634⟩,Z3789⟩,⟨⟨Z758,(R Z5186 u127 127),Z758,Z758⟩,⟨Z1998,(R Z5957 u10 10),Z1998,Z1998⟩,⟨(R (R (R Z2857 u87 87) u120 120) u127 127),Z7660,(R (R (R Z2857 u87 87) u120 120) u127 127),(R (R (R Z2857 u87 87) u120 120) u127 127)⟩,(R Z4149 u106 106)⟩,⟨⟨(R (R Z1070 u87 87) u93 93),Z5354,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2238,Z6823,Z2238,Z2238⟩,Z3086,Z4528⟩⟩,⟨⟨⟨Z248,(R (R Z4804 u78 78) u91 91),Z248,Z248⟩,⟨Z1500,(R Z5557 u93 93),Z1500,Z1500⟩,⟨(R Z2423 u15 15),(R Z7097 u10 10),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3566⟩,⟨⟨(R u4 Z563 4),Z5076,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u68 Z1857 68),(R Z5754 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2701,Z7383,Z2701,Z2701⟩,Z3840⟩,⟨⟨(R u65 Z854 65),(R (R Z5233 u87 87) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u56 Z2033 56),Z6220,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z2922 57),Z7833,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4249 u87 87) u127 127)⟩,⟨⟨Z1120,(R Z5396 u127 127),Z1120,Z1120⟩,⟨Z2278,(R Z6893 u10 10),Z2278,Z2278⟩,(R u57 (R u53 Z3123 53) 57),(R Z4617 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4645 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1127,Z5410,Z1127,Z1127⟩,⟨(R Z2291 u106 106),Z6902,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3201⟩,⟨⟨Z270,(R (R (R Z4812 u78 78) u91 91) u127 127),Z270,Z270⟩,⟨Z1509,(R Z5564 u93 93),Z1509,Z1509⟩,⟨(R u79 Z2434 79),(R Z7108 u10 10),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3575⟩,⟨⟨(R u68 Z581 68),(R Z5087 u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1864 68),(R Z5761 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z7417,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3866⟩,⟨⟨Z891,(R Z5255 u87 87),Z891,Z891⟩,⟨Z2057,Z6344,Z2057,Z2057⟩,⟨(R u121 Z2930 121),Z7843,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4265⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4724,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1242 57),(R Z5452 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2346,Z6976,Z2346,Z2346⟩,(R u64 (R Z3287 u32 32) 64)⟩,⟨⟨(R u4 Z340 4),(R Z4847 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z5664 u106 106),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2472,(R Z7135 u10 10),Z2472,Z2472⟩,Z3675⟩,⟨⟨Z655,(R (R Z5114 u93 93) u127 127),Z655,Z655⟩,⟨Z1939,(R Z5795 u127 127),Z1939,Z1939⟩,⟨(R u117 Z2749 117),Z7449,(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z3970 u127 127)⟩,⟨⟨Z970,(R (R Z5284 u87 87) u127 127),Z970,Z970⟩,⟨(R u121 Z2121 121),(R Z6732 u10 10),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2956 57),(R Z4361 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4763 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1336,(R (R Z5502 u91 91) u127 127),Z1336,Z1336⟩,⟨Z2362,(R Z7051 u10 10),Z2362,Z2362⟩,Z3425⟩,⟨⟨Z387,(R Z4868 u78 78),Z387,Z387⟩,⟨Z1773,Z5688,Z1773,Z1773⟩,⟨(R Z2506 u128 128),Z7197,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3737⟩,⟨⟨(R u95 (R u79 Z739 79) 95),Z5163,(R u95 (R u79 Z739 79) 95),(R u95 (R u79 Z739 79) 95)⟩,⟨Z1971,(R Z5836 u127 127),Z1971,Z1971⟩,⟨(R u56 (R u53 Z2807 53) 56),Z7540,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩,(R (R Z4045 u78 78) u127 127)⟩,⟨⟨(R u68 Z1012 68),(R Z5325 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2215,Z6769,Z2215,Z2215⟩,(R u57 Z3014 57),(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4784 u78 78) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1433 96),(R (R Z5542 u93 93) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2401,(R Z7075 u10 10),Z2401,Z2401⟩,Z3530⟩,⟨⟨Z493,(R Z4896 u78 78),Z493,Z493⟩,⟨(R u4 Z1822 4),Z5729,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2649,Z7303,Z2649,Z2649⟩,Z3806⟩,⟨⟨(R u79 Z791 79),(R Z5206 u87 87),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2010,Z6017,Z2010,Z2010⟩,⟨(R u64 (R u56 Z2873 56) 64),Z7685,(R u64 (R u56 Z2873 56) 64),(R u64 (R u56 Z2873 56) 64)⟩,Z4178⟩,⟨⟨Z1101,(R Z5373 u106 106),Z1101,Z1101⟩,⟨Z2243,Z6866,Z2243,Z2243⟩,Z3094,(R Z4557 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4665,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1151 u31 31),(R (R Z5419 u91 91) u93 93),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2310,Z6928,Z2310,Z2310⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z279 u78 78),(R (R Z4818 u78 78) u93 93),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1519,(R Z5570 u93 93),Z1519,Z1519⟩,⟨(R u79 Z2442 79),(R Z7114 u10 10),(R u79 Z2442 79),(R u79 Z2442 79)⟩,Z3586⟩,⟨⟨(R u68 Z589 68),(R Z5095 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u53 Z1885 53),(R Z5769 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2729 53),Z7423,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3876⟩,⟨⟨(R u114 Z903 114),(R Z5265 u87 87),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z2065,Z6549,Z2065,Z2065⟩,(R u121 Z2935 121),Z4285⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4729 u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z5465 u91 91) u106 106),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2350,Z7018,Z2350,Z2350⟩,Z3339⟩,⟨⟨(R u4 Z347 4),(R Z4851 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u65 Z1689 65),(R (R Z5671 u106 106) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2481,(R Z7155 u10 10),Z2481,Z2481⟩,Z3707⟩,⟨⟨Z662,(R Z5137 u127 127),Z662,Z662⟩,⟨Z1949,Z5809,Z1949,Z1949⟩,⟨(R u56 (R u53 Z2756 53) 56),Z7471,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,(R Z3985 u78 78)⟩,⟨⟨(R u4 Z980 4),(R (R Z5291 u87 87) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2128 121),(R Z6736 u10 10),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u114 Z2977 114) 121),(R Z4373 u93 93)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4768 u78 78) u87 87),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1349,(R (R Z5522 u93 93) u106 106),Z1349,Z1349⟩,⟨Z2366,(R Z7057 u10 10),Z2366,Z2366⟩,Z3454⟩,⟨⟨(R u65 Z421 65),(R Z4874 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1796,Z5700,Z1796,Z1796⟩,⟨(R u114 Z2602 114),Z7221,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3750⟩,⟨⟨(R u95 (R u79 Z745 79) 95),Z5169,(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨Z1976,Z5850,Z1976,Z1976⟩,⟨(R u53 Z2817 53),Z7576,(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4122 u87 87)⟩,⟨⟨Z1018,(R Z5331 u93 93),Z1018,Z1018⟩,⟨Z2220,Z6787,Z2220,Z2220⟩,(R u121 Z3039 121),Z4485⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4791 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1439 96),(R (R Z5548 u93 93) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2406,(R Z7079 u10 10),Z2406,Z2406⟩,Z3538⟩,⟨⟨Z523,(R (R Z4903 u78 78) u127 127),Z523,Z523⟩,⟨(R u4 Z1833 4),(R Z5737 u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2663 u113 113),Z7337,(R Z2663 u113 113),(R Z2663 u113 113)⟩,Z3829⟩,⟨⟨(R u96 Z804 96),(R (R Z5220 u87 87) u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2024,(R Z6125 u10 10),Z2024,Z2024⟩,⟨(R u56 Z2878 56),Z7727,(R u56 Z2878 56),(R u56 Z2878 56)⟩,(R Z4189 u87 87)⟩,⟨⟨Z1107,Z5382,Z1107,Z1107⟩,⟨Z2258,Z6879,Z2258,Z2258⟩,(R Z3101 u128 128),(R Z4581 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4701,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u56 Z1186 56),(R (R Z5426 u91 91) u93 93),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2320,Z6941,Z2320,Z2320⟩,(R Z3237 u31 31)⟩,⟨⟨(R Z303 u15 15),(R (R Z4824 u78 78) u93 93),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1541 96),(R (R Z5580 u93 93) u127 127),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u64 Z2457 64),(R Z7122 u10 10),(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3594⟩,⟨⟨Z599,(R Z5104 u93 93),Z599,Z599⟩,⟨(R u117 Z1907 117),(R Z5781 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2736 53),Z7430,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3881⟩,⟨⟨Z917,(R (R Z5270 u87 87) u106 106),Z917,Z917⟩,⟨(R Z2079 u120 120),Z6679,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z2944 121),Z4306⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4752 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1312 u10 10),(R (R Z5480 u91 91) u127 127),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2354,(R Z7037 u10 10),Z2354,Z2354⟩,Z3355⟩,⟨⟨(R u68 Z361 68),(R (R Z4858 u78 78) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u65 Z1700 65),Z5677,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2491,(R Z7163 u10 10),Z2491,Z2491⟩,Z3713⟩,⟨⟨Z672,(R Z5148 u106 106),Z672,Z672⟩,⟨Z1959,(R Z5816 u127 127),Z1959,Z1959⟩,⟨(R u53 Z2763 53),Z7476,(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z4009 u78 78) u106 106)⟩,⟨⟨(R u4 Z989 4),(R Z5305 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2160 u10 10),(R Z6742 u10 10),(R Z2160 u10 10),(R Z2160 u10 10)⟩,(R u57 Z3000 57),(R Z4393 u93 93)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4774 u78 78) u87 87) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1367 u31 31),(R Z5527 u93 93),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2377,(R Z7063 u10 10),Z2377,Z2377⟩,Z3470⟩,⟨⟨(R u65 Z430 65),(R Z4880 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1803,(R Z5707 u127 127),Z1803,Z1803⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7242,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3763⟩,⟨⟨(R u95 (R u79 Z750 79) 95),Z5176,(R u95 (R u79 Z750 79) 95),(R u95 (R u79 Z750 79) 95)⟩,⟨Z1988,(R Z5867 u127 127),Z1988,Z1988⟩,⟨(R u53 Z2821 53),Z7636,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4133 u93 93)⟩,⟨⟨(R u53 Z1043 53),(R Z5338 u93 93),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2225,Z6813,Z2225,Z2225⟩,(R u64 Z3070 64),Z4508⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4798 u78 78) u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1471 u31 31),(R Z5552 u93 93),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2413,(R Z7091 u10 10),Z2413,Z2413⟩,Z3548⟩,⟨⟨(R u4 Z551 4),(R (R Z5072 u87 87) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u68 Z1851 68),Z5750,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u56 Z2673 56),Z7358,(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3835⟩,⟨⟨(R u65 Z845 65),(R (R Z5228 u87 87) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2029,(R Z6163 u10 10),Z2029,Z2029⟩,⟨(R u57 Z2917 57),Z7756,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4246 u87 87)⟩,⟨⟨Z1116,Z5390,Z1116,Z1116⟩,⟨Z2274,(R Z6889 u10 10),Z2274,Z2274⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4588 u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4708 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1222 96),(R (R Z5444 u91 91) u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2330,Z6951,Z2330,Z2330⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R Z330 u87 87),(R Z4841 u78 78),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5653 u106 106),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u64 Z2464 64),(R Z7131 u10 10),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3620⟩,⟨⟨(R u79 Z638 79),(R Z5108 u93 93),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u117 Z1914 117),(R (R Z5788 u106 106) u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2741 117),Z7439,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3885⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5277 u87 87),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2083,Z6716,Z2083,Z2083⟩,(R u57 Z2949 57),(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4758 u78 78) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1326,(R Z5491 u91 91),Z1326,Z1326⟩,⟨Z2358,(R Z7042 u10 10),Z2358,Z2358⟩,Z3385⟩,⟨⟨(R u68 Z373 68),(R (R Z4863 u78 78) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u114 Z1744 114),Z5682,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2502,Z7184,Z2502,Z2502⟩,Z3727⟩,⟨⟨(R Z678 u10 10),(R (R Z5156 u106 106) u127 127),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1965,(R Z5822 u127 127),Z1965,Z1965⟩,⟨(R u117 Z2787 117),Z7483,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4040 u78 78)⟩,⟨⟨(R u68 Z1004 68),(R (R Z5312 u87 87) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2196,(R Z6746 u10 10),Z2196,Z2196⟩,(R u57 Z3010 57),(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4779 u78 78) u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1419 u32 32),(R Z5535 u93 93),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z7069 u10 10),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3489⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4886 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1814,(R (R Z5716 u106 106) u127 127),Z1814,Z1814⟩,⟨Z2635,Z7278,Z2635,Z2635⟩,Z3792⟩,⟨⟨Z773,Z5190,Z773,Z773⟩,⟨Z2003,Z5961,Z2003,Z2003⟩,⟨(R u64 (R u56 Z2868 56) 64),Z7674,(R u64 (R u56 Z2868 56) 64),(R u64 (R u56 Z2868 56) 64)⟩,Z4157⟩,⟨⟨Z1076,Z5355,Z1076,Z1076⟩,⟨Z2239,Z6827,Z2239,Z2239⟩,Z3087,Z4545⟩⟩,⟨⟨⟨Z249,(R (R Z4805 u78 78) u91 91),Z249,Z249⟩,⟨Z1505,(R (R Z5558 u93 93) u127 127),Z1505,Z1505⟩,⟨Z2428,(R Z7101 u10 10),Z2428,Z2428⟩,Z3568⟩,⟨⟨(R u4 Z564 4),Z5079,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u68 Z1859 68),(R Z5756 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u114 Z2706 114),Z7386,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3841⟩,⟨⟨(R Z859 u113 113),(R (R (R Z5234 u87 87) u93 93) u127 127),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u56 Z2036 56),Z6300,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z2926 57),Z7834,(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4250 u87 87) u127 127)⟩,⟨⟨Z1122,Z5398,Z1122,Z1122⟩,⟨Z2285,(R Z6896 u10 10),Z2285,Z2285⟩,(R u121 (R u117 Z3136 117) 121),Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4646 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1128,Z5415,Z1128,Z1128⟩,⟨(R Z2292 u106 106),Z6905,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3203⟩,⟨⟨(R Z275 u78 78),(R (R Z4814 u78 78) u93 93),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1510,(R (R Z5565 u93 93) u127 127),Z1510,Z1510⟩,⟨(R u79 Z2436 79),(R Z7111 u10 10),(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3577⟩,⟨⟨(R u68 Z583 68),(R (R Z5088 u91 91) u93 93),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1871,(R Z5765 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2725 53),Z7418,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3868⟩,⟨⟨Z892,(R Z5256 u87 87),Z892,Z892⟩,⟨Z2058,Z6436,Z2058,Z2058⟩,(R u121 Z2931 121),(R Z4273 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4725 u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u57 Z1248 57),(R (R Z5453 u91 91) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2347,Z6977,Z2347,Z2347⟩,Z3323⟩,⟨⟨(R u4 Z341 4),(R (R Z4848 u78 78) u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1643 96),(R Z5665 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u64 Z2473 64),(R Z7148 u10 10),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3677⟩,⟨⟨Z656,(R Z5128 u106 106),Z656,Z656⟩,⟨Z1945,Z5797,Z1945,Z1945⟩,⟨(R u117 Z2751 117),Z7450,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z3977 u78 78)⟩,⟨⟨(R u4 Z973 4),(R Z5287 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2123 121),(R Z6733 u10 10),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2973 121),(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4765 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1337,(R Z5506 u91 91),Z1337,Z1337⟩,⟨Z2363,(R Z7053 u10 10),Z2363,Z2363⟩,Z3427⟩,⟨⟨(R u1 Z398 1),(R Z4869 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1782,Z5690,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7198,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3738⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R Z5164 u127 127),(R u95 (R u79 Z741 79) 95),(R u95 (R u79 Z741 79) 95)⟩,⟨Z1972,(R Z5837 u127 127),Z1972,Z1972⟩,⟨(R u56 (R u53 Z2808 53) 56),Z7553,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,(R (R Z4046 u78 78) u127 127)⟩,⟨⟨(R u68 Z1013 68),(R (R Z5326 u91 91) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2216,Z6775,Z2216,Z2216⟩,(R u57 Z3015 57),(R Z4473 u106 106)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4785 u78 78) u93 93),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1435,(R (R Z5543 u93 93) u106 106),Z1435,Z1435⟩,⟨Z2402,(R Z7076 u10 10),Z2402,Z2402⟩,Z3531⟩,⟨⟨(R Z514 u15 15),(R (R Z4897 u78 78) u127 127),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u4 Z1825 4),Z5730,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2658,Z7327,Z2658,Z2658⟩,Z3808⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z5207 u87 87) u127 127),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2013,Z6044,Z2013,Z2013⟩,⟨(R u64 (R u56 Z2874 56) 64),Z7718,(R u64 (R u56 Z2874 56) 64),(R u64 (R u56 Z2874 56) 64)⟩,Z4181⟩,⟨⟨Z1102,(R Z5374 u106 106),Z1102,Z1102⟩,⟨Z2245,Z6869,Z2245,Z2245⟩,Z3098,(R Z4561 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4668,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1153 u31 31),(R (R Z5422 u91 91) u93 93),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2316,Z6934,Z2316,Z2316⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z280 u78 78),(R (R Z4819 u78 78) u93 93),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1520,(R (R Z5571 u93 93) u127 127),Z1520,Z1520⟩,⟨(R u79 Z2445 79),(R Z7115 u10 10),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3589⟩,⟨⟨(R u68 Z590 68),(R Z5097 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u117 Z1900 117),(R Z5771 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2731 53),Z7427,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3877⟩,⟨⟨(R u114 Z905 114),(R Z5266 u87 87),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z2067,Z6660,Z2067,Z2067⟩,(R u121 Z2937 121),Z4293⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4730 u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1288,(R (R Z5471 u91 91) u106 106),Z1288,Z1288⟩,⟨Z2351,Z7022,Z2351,Z2351⟩,Z3341⟩,⟨⟨(R u4 Z351 4),(R Z4852 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u65 Z1692 65),Z5672,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,(R Z7158 u10 10),Z2482,Z2482⟩,Z3708⟩,⟨⟨Z666,Z5141,Z666,Z666⟩,⟨Z1950,(R Z5810 u127 127),Z1950,Z1950⟩,⟨(R u56 (R u53 Z2757 53) 56),Z7472,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,(R (R Z3993 u78 78) u93 93)⟩,⟨⟨(R u4 Z982 4),(R Z5295 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2157,(R Z6737 u10 10),Z2157,Z2157⟩,(R u121 Z2979 121),(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4770 u78 78) u87 87) u93 93),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1355,(R Z5523 u93 93),Z1355,Z1355⟩,⟨Z2367,(R Z7058 u10 10),Z2367,Z2367⟩,Z3456⟩,⟨⟨(R u65 Z422 65),(R (R Z4875 u78 78) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1797,(R Z5701 u127 127),Z1797,Z1797⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7227,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3756⟩,⟨⟨(R u79 Z746 79),(R Z5171 u127 127),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,(R Z5851 u127 127),Z1977,Z1977⟩,⟨(R u53 Z2818 53),Z7586,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4125⟩,⟨⟨(R u53 Z1027 53),(R Z5332 u93 93),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2221,Z6789,Z2221,Z2221⟩,(R (R Z3050 u91 91) u127 127),Z4501⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4792 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1444 u91 91),(R (R Z5549 u93 93) u106 106),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2407,(R Z7080 u10 10),Z2407,Z2407⟩,Z3539⟩,⟨⟨(R u79 Z526 79),(R Z5065 u87 87),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u4 Z1836 4),Z5744,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2665 u113 113),Z7339,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3830⟩,⟨⟨Z811,(R (R (R Z5221 u87 87) u91 91) u127 127),Z811,Z811⟩,⟨Z2025,(R Z6129 u10 10),Z2025,Z2025⟩,⟨(R u64 (R u56 Z2879 56) 64),Z7751,(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩,(R (R Z4197 u87 87) u93 93)⟩,⟨⟨Z1110,Z5383,Z1110,Z1110⟩,⟨Z2264,(R Z6884 u10 10),Z2264,Z2264⟩,Z3102,(R Z4584 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4703,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u56 Z1192 56),(R (R Z5428 u91 91) u93 93),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2321,Z6942,Z2321,Z2321⟩,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨(R Z306 u15 15),(R (R (R Z4825 u78 78) u93 93) u127 127),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1544,(R Z5584 u93 93),Z1544,Z1544⟩,⟨(R u64 Z2460 64),(R Z7123 u10 10),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3595⟩,⟨⟨Z609,(R (R Z5105 u93 93) u106 106),Z609,Z609⟩,⟨(R u117 Z1909 117),(R (R Z5782 u106 106) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2737 117),Z7431,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3882⟩,⟨⟨Z935,(R (R Z5274 u87 87) u106 106),Z935,Z935⟩,⟨(R Z2080 u120 120),Z6689,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 (R Z2945 u113 113) 121),Z4308⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4754 u78 78) u93 93),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1313 u10 10),(R Z5486 u91 91),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2355,(R Z7038 u10 10),Z2355,Z2355⟩,Z3373⟩,⟨⟨(R u68 Z367 68),(R (R Z4859 u78 78) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1706 u113 113),Z5678,(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2495,(R Z7165 u10 10),Z2495,Z2495⟩,Z3715⟩,⟨⟨(R Z675 u10 10),(R Z5149 u106 106),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1961,Z5818,Z1961,Z1961⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7477,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩,(R Z4017 u78 78)⟩,⟨⟨(R u4 Z990 4),(R (R Z5306 u87 87) u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2161 u10 10),(R Z6743 u10 10),(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R u57 Z3001 57),(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4775 u78 78) u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1394,(R Z5529 u93 93),Z1394,Z1394⟩,⟨Z2382,(R Z7064 u10 10),Z2382,Z2382⟩,Z3471⟩,⟨⟨(R u65 Z431 65),(R Z4881 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1805,(R Z5709 u106 106),Z1805,Z1805⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7244,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3786⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R Z5177 u127 127),(R u95 (R u79 Z751 79) 95),(R u95 (R u79 Z751 79) 95)⟩,⟨Z1992,(R Z5868 u127 127),Z1992,Z1992⟩,⟨(R u53 Z2822 53),Z7637,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4134 u93 93)⟩,⟨⟨(R u117 Z1056 117),(R (R Z5339 u93 93) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2236,Z6814,Z2236,Z2236⟩,(R u64 Z3071 64),(R Z4509 u127 127)⟩⟩,⟨⟨⟨Z225,(R (R (R Z4799 u78 78) u91 91) u93 93),Z225,Z225⟩,⟨Z1472,(R Z5554 u93 93),Z1472,Z1472⟩,⟨Z2415,(R Z7092 u10 10),Z2415,Z2415⟩,Z3550⟩,⟨⟨(R u4 Z554 4),(R Z5073 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u68 Z1853 68),(R Z5751 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u114 Z2694 114),Z7360,(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3837⟩,⟨⟨(R u65 Z849 65),(R (R Z5230 u87 87) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2030,Z6176,Z2030,Z2030⟩,⟨(R u57 Z2918 57),Z7759,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4247 u87 87)⟩,⟨⟨Z1118,Z5394,Z1118,Z1118⟩,⟨Z2275,(R Z6890 u10 10),Z2275,Z2275⟩,(R u57 (R u53 Z3116 53) 57),Z4613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1231 u87 87) u120 120),(R Z5445 u91 91),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2342,Z6964,Z2342,Z2342⟩,(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨Z334,(R Z4842 u78 78),Z334,Z334⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5656,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u64 Z2466 64),(R Z7132 u10 10),(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3651⟩,⟨⟨(R u79 Z640 79),(R Z5110 u93 93),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u117 Z1917 117),Z5789,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2743 117),Z7441,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3886⟩,⟨⟨(R Z967 u91 91),(R Z5278 u87 87),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u57 Z2086 57),Z6719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2950 57),(R (R Z4313 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4759 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1329,(R Z5492 u91 91),Z1329,Z1329⟩,⟨Z2359,(R Z7043 u10 10),Z2359,Z2359⟩,Z3388⟩,⟨⟨(R u68 Z378 68),(R (R Z4865 u78 78) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u114 Z1750 114),Z5684,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R Z2503 u128 128),Z7189,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3729⟩,⟨⟨(R u79 Z732 79),Z5157,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1966,Z5830,Z1966,Z1966⟩,⟨(R u117 Z2788 117),Z7484,(R u117 Z2788 117),(R u117 Z2788 117)⟩,(R Z4041 u78 78)⟩,⟨⟨(R u68 Z1006 68),(R Z5315 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2207,Z6751,Z2207,Z2207⟩,(R u57 Z3011 57),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4781 u78 78) u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1420 u32 32),(R Z5539 u93 93),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z7070 u10 10),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3501⟩,⟨⟨(R Z490 u106 106),(R Z4887 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1815,Z5722,Z1815,Z1815⟩,⟨Z2639,Z7279,Z2639,Z2639⟩,Z3801⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z5191 u127 127),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z2004,Z5981,Z2004,Z2004⟩,⟨(R u56 Z2869 56),Z7675,(R u56 Z2869 56),(R u56 Z2869 56)⟩,Z4161⟩,⟨⟨Z1097,Z5356,Z1097,Z1097⟩,⟨Z2240,Z6844,Z2240,Z2240⟩,Z3088,(R Z4549 u127 127)⟩⟩,⟨⟨⟨Z250,(R (R Z4806 u78 78) u91 91),Z250,Z250⟩,⟨Z1506,(R Z5559 u93 93),Z1506,Z1506⟩,⟨Z2429,(R Z7103 u10 10),Z2429,Z2429⟩,Z3569⟩,⟨⟨(R u4 Z566 4),Z5080,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u68 Z1860 68),(R Z5758 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u114 Z2707 114),Z7407,(R u114 Z2707 114),(R u114 Z2707 114)⟩,Z3854⟩,⟨⟨Z864,(R (R Z5248 u87 87) u106 106),Z864,Z864⟩,⟨(R u56 Z2038 56),Z6304,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z2927 57),Z7837,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R (R Z4252 u87 87) u127 127)⟩,⟨⟨Z1123,Z5400,Z1123,Z1123⟩,⟨Z2287,(R Z6897 u10 10),Z2287,Z2287⟩,(R u121 (R u117 Z3148 117) 121),Z4629⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4648 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1132,(R Z5416 u127 127),Z1132,Z1132⟩,⟨(R Z2294 u106 106),Z6907,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3204⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4816 u78 78) u93 93) u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1517,(R Z5567 u93 93),Z1517,Z1517⟩,⟨Z2438,(R Z7112 u10 10),Z2438,Z2438⟩,Z3579⟩,⟨⟨(R u68 Z586 68),(R Z5093 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u53 Z1874 53),(R Z5766 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),Z7419,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3873⟩,⟨⟨(R u114 Z897 114),(R (R Z5257 u87 87) u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z2060,Z6480,Z2060,Z2060⟩,(R u121 Z2933 121),Z4277⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4726 u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1270 121),(R Z5462 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2348,Z6978,Z2348,Z2348⟩,Z3331⟩,⟨⟨(R u4 Z345 4),(R (R Z4849 u78 78) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5669 u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u64 Z2474 64),(R Z7152 u10 10),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3682⟩,⟨⟨Z660,Z5129,Z660,Z660⟩,⟨Z1946,Z5800,Z1946,Z1946⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7451,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩,(R (R Z3982 u78 78) u87 87)⟩,⟨⟨(R u4 Z976 4),(R Z5289 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2125 121),(R Z6734 u10 10),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u114 Z2974 114) 121),(R (R Z4365 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4766 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1338,(R (R Z5507 u91 91) u127 127),Z1338,Z1338⟩,⟨Z2364,(R Z7055 u10 10),Z2364,Z2364⟩,Z3428⟩,⟨⟨(R u65 Z415 65),(R Z4871 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1787,Z5691,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7199,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3739⟩,⟨⟨(R u79 Z742 79),Z5165,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1973,Z5845,Z1973,Z1973⟩,⟨(R u56 (R u53 Z2809 53) 56),Z7557,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,(R (R Z4047 u78 78) u127 127)⟩,⟨⟨(R u68 Z1015 68),(R Z5328 u93 93),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2217,Z6781,Z2217,Z2217⟩,(R u121 Z3027 121),(R Z4476 u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4789 u78 78) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1436,(R (R Z5544 u93 93) u106 106),Z1436,Z1436⟩,⟨Z2403,(R Z7077 u10 10),Z2403,Z2403⟩,Z3533⟩,⟨⟨(R Z515 u15 15),(R Z4901 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u4 Z1827 4),(R Z5731 u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2660 u113 113),Z7328,(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3809⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5208 u87 87) u91 91) u93 93),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2016,Z6088,Z2016,Z2016⟩,⟨(R u64 (R u56 Z2876 56) 64),Z7719,(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩,Z4182⟩,⟨⟨Z1103,(R Z5375 u106 106),Z1103,Z1103⟩,⟨Z2248,Z6872,Z2248,Z2248⟩,(R Z3099 u128 128),(R Z4569 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4670 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1155 u31 31),(R (R Z5423 u91 91) u93 93),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2318,Z6935,Z2318,Z2318⟩,(R Z3208 u128 128)⟩,⟨⟨Z281,(R (R Z4821 u78 78) u93 93),Z281,Z281⟩,⟨(R u96 Z1537 96),(R Z5578 u93 93),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2448 u127 127),(R Z7116 u10 10),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3591⟩,⟨⟨(R u68 Z592 68),(R Z5100 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u117 Z1903 117),(R Z5772 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),Z7428,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3878⟩,⟨⟨(R u114 Z908 114),(R (R Z5267 u87 87) u127 127),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z2071,Z6661,Z2071,Z2071⟩,(R u121 Z2938 121),Z4301⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4732 u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1310,(R (R (R Z5472 u91 91) u106 106) u127 127),Z1310,Z1310⟩,⟨Z2352,Z7023,Z2352,Z2352⟩,Z3352⟩,⟨⟨(R u4 Z352 4),(R Z4856 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u65 Z1694 65),Z5673,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2484,(R Z7159 u10 10),Z2484,Z2484⟩,Z3710⟩,⟨⟨Z667,Z5145,Z667,Z667⟩,⟨Z1952,Z5814,Z1952,Z1952⟩,⟨(R u53 Z2761 53),Z7474,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R Z3994 u78 78) u93 93)⟩,⟨⟨(R u4 Z984 4),(R Z5296 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2158 u10 10),(R Z6738 u10 10),(R Z2158 u10 10),(R Z2158 u10 10)⟩,(R u121 (R u114 Z2981 114) 121),(R (R Z4381 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4772 u78 78) u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1363 u31 31),(R Z5524 u93 93),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2368,(R Z7061 u10 10),Z2368,Z2368⟩,Z3458⟩,⟨⟨(R u65 Z427 65),(R Z4876 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1799,Z5705,Z1799,Z1799⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7230,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3757⟩,⟨⟨(R u95 (R u79 Z747 79) 95),Z5173,(R u95 (R u79 Z747 79) 95),(R u95 (R u79 Z747 79) 95)⟩,⟨Z1984,(R Z5852 u127 127),Z1984,Z1984⟩,⟨(R u53 Z2819 53),Z7619,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4126⟩,⟨⟨(R u53 Z1032 53),(R Z5333 u93 93),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2223,Z6802,Z2223,Z2223⟩,Z3052,Z4505⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4796 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1469 u31 31),(R (R (R Z5550 u93 93) u106 106) u127 127),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2409,(R Z7084 u10 10),Z2409,Z2409⟩,Z3540⟩,⟨⟨(R u79 Z532 79),(R Z5070 u87 87),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u4 Z1838 4),Z5745,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2666,Z7341,Z2666,Z2666⟩,Z3832⟩,⟨⟨(R u1 Z814 1),(R (R Z5226 u87 87) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2027,(R Z6149 u10 10),Z2027,Z2027⟩,⟨(R u56 Z2882 56),Z7754,(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R (R Z4198 u87 87) u93 93)⟩,⟨⟨Z1114,Z5388,Z1114,Z1114⟩,⟨Z2267,(R Z6886 u10 10),Z2267,Z2267⟩,(R Z3103 u128 128),(R (R Z4585 u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4704,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1203 u32 32),(R (R Z5429 u91 91) u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2325,Z6943,Z2325,Z2325⟩,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨(R u79 Z316 79),(R (R Z4839 u78 78) u106 106),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R (R Z1551 u78 78) u93 93),(R (R Z5585 u93 93) u127 127),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨Z2461,(R Z7124 u10 10),Z2461,Z2461⟩,Z3596⟩,⟨⟨Z618,(R Z5106 u93 93),Z618,Z618⟩,⟨(R u117 Z1911 117),(R Z5786 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2739 117),Z7432,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3883⟩,⟨⟨Z938,(R (R Z5275 u87 87) u106 106),Z938,Z938⟩,⟨(R Z2081 u120 120),Z6692,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z2946,(R Z4309 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4756 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1316,(R (R Z5487 u91 91) u127 127),Z1316,Z1316⟩,⟨Z2356,(R Z7040 u10 10),Z2356,Z2356⟩,Z3382⟩,⟨⟨(R u68 Z371 68),(R (R Z4860 u78 78) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1712,(R Z5679 u127 127),Z1712,Z1712⟩,⟨Z2498,(R Z7167 u10 10),Z2498,Z2498⟩,Z3719⟩,⟨⟨Z676,(R Z5150 u106 106),Z676,Z676⟩,⟨Z1963,Z5820,Z1963,Z1963⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7479,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩,(R Z4021 u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z5310 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2162 u10 10),(R Z6744 u10 10),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u57 Z3002 57),(R Z4410 u93 93)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4776 u78 78) u87 87),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1396,(R Z5530 u93 93),Z1396,Z1396⟩,⟨Z2388,(R Z7065 u10 10),Z2388,Z2388⟩,Z3472⟩,⟨⟨Z436,(R (R Z4882 u78 78) u127 127),Z436,Z436⟩,⟨Z1808,(R Z5710 u106 106),Z1808,Z1808⟩,⟨Z2623,Z7246,Z2623,Z2623⟩,Z3787⟩,⟨⟨(R u79 Z753 79),Z5185,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1995,(R Z5872 u127 127),Z1995,Z1995⟩,⟨(R u117 Z2844 117),Z7641,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4141⟩,⟨⟨(R u117 Z1059 117),(R Z5353 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2237,Z6821,Z2237,Z2237⟩,Z3076,(R Z4510 u127 127)⟩⟩,⟨⟨⟨Z243,(R (R Z4801 u78 78) u91 91),Z243,Z243⟩,⟨(R Z1473 u31 31),(R Z5556 u93 93),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2418,(R Z7095 u10 10),Z2418,Z2418⟩,Z3563⟩,⟨⟨(R u4 Z555 4),(R Z5074 u93 93),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u68 Z1854 68),(R Z5752 u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2700,Z7380,Z2700,Z2700⟩,Z3839⟩,⟨⟨(R u65 Z851 65),(R (R Z5232 u87 87) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2032,Z6193,Z2032,Z2032⟩,⟨(R u57 Z2920 57),Z7827,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4248 u87 87)⟩,⟨⟨Z1119,Z5395,Z1119,Z1119⟩,⟨Z2276,(R Z6891 u10 10),Z2276,Z2276⟩,(R u57 (R u53 Z3122 53) 57),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,(R Z5446 u91 91),Z1235,Z1235⟩,⟨Z2344,Z6971,Z2344,Z2344⟩,(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨(R u4 Z335 4),(R Z4844 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5662 u127 127),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u64 Z2470 64),(R Z7133 u10 10),(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3671⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5112 u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1924,Z5793,Z1924,Z1924⟩,⟨(R u117 Z2744 117),Z7447,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3888⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5282 u87 87),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u57 Z2089 57),Z6721,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2952 57),(R (R Z4314 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4760 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1331,(R (R Z5493 u91 91) u127 127),Z1331,Z1331⟩,⟨Z2360,(R Z7049 u10 10),Z2360,Z2360⟩,Z3390⟩,⟨⟨(R u68 Z379 68),(R (R Z4866 u78 78) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1760 u106 106),Z5685,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2504 u128 128),Z7190,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3733⟩,⟨⟨(R u95 (R u79 Z734 79) 95),Z5158,(R u95 (R u79 Z734 79) 95),(R u95 (R u79 Z734 79) 95)⟩,⟨Z1968,(R Z5831 u127 127),Z1968,Z1968⟩,⟨(R u117 Z2789 117),Z7486,(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4042 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R Z5319 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2210,Z6761,Z2210,Z2210⟩,(R u57 Z3012 57),(R (R Z4417 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4782 u78 78) u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1431 96),(R Z5540 u93 93),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z7071 u10 10),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3503⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4888 u78 78) u127 127),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1816,Z5723,Z1816,Z1816⟩,⟨Z2645,Z7295,Z2645,Z2645⟩,Z3803⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5192 u127 127),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z2008,Z6009,Z2008,Z2008⟩,⟨(R u64 (R u56 Z2870 56) 64),Z7682,(R u64 (R u56 Z2870 56) 64),(R u64 (R u56 Z2870 56) 64)⟩,Z4169⟩,⟨⟨Z1098,(R Z5362 u127 127),Z1098,Z1098⟩,⟨Z2241,Z6859,Z2241,Z2241⟩,Z3092,(R Z4550 u127 127)⟩⟩,⟨⟨⟨Z251,(R (R Z4810 u78 78) u91 91),Z251,Z251⟩,⟨Z1507,(R Z5561 u93 93),Z1507,Z1507⟩,⟨(R u79 Z2431 79),(R Z7104 u10 10),(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3570⟩,⟨⟨(R u68 Z574 68),Z5081,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u68 Z1862 68),(R Z5759 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2717 u120 120),Z7411,(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3859⟩,⟨⟨(R Z887 u50 50),(R Z5250 u87 87),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u56 Z2040 56),Z6308,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u57 Z2928 57),Z7838,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4253 u91 91)⟩,⟨⟨Z1124,Z5401,Z1124,Z1124⟩,⟨(R Z2289 u106 106),(R Z6898 u10 10),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3158,Z4637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22056 ok22056)
