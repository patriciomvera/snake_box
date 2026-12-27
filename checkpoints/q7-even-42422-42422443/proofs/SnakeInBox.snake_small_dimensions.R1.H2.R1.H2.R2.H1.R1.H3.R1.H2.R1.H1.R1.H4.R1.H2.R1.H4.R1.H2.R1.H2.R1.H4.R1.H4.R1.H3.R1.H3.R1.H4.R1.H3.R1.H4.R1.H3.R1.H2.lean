import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s34590 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 16980549845) (lf 6936651393026784149524) (lf 548869)) (node (lf 11208532131) (lf 918828890909671468) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311925) (lf 8486367059599694495788) (lf 68723839311925) (lf 68723839311925)) (node (lf 52232641470487) (lf 138001326563388) (lf 52232641470487) (lf 52232641470487))) (node (node (lf 1646737) (lf 3260685) (lf 990874387568328726) (lf 1646737)) (node (lf 15637881001) (lf 1026919680147488820) (lf 15637881001) (lf 15637881001)) (node (lf 96716463925156082222497824) (lf 1135023662652096558) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1826911) (lf 1022421579084578838) (lf 1826911) (lf 1826911))) (node (node (lf 10403094675) (lf 3195197) (lf 7231916401692590342182) (lf 10403094675)) (node (lf 1080969475564863632) (lf 981890280943468608) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 7047028805) (lf 7822338321638029361206) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 1022439173015715888) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14698111115) (lf 3309929) (lf 14698111115) (lf 14698111115)) (node (lf 101717107859607) (lf 1026940570734198874) (lf 101717107859607) (lf 101717107859607)) (node (lf 1071978770662473870) (lf 9298113881832055013440) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 15906480301) (lf 7010510422517748121612) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1335431) (lf 16577781943) (lf 8191210134026410508308) (lf 1335431)) (node (lf 125905692565667) (lf 1135001673023848492) (lf 125905692565667) (lf 125905692565667)) (node (lf 12953559213) (lf 9298122878036193493036) (lf 12953559213) (lf 12953559213)) (node (lf 1108007568553853078) (lf 1022425976460066828) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 13624270987) (lf 3408159) (lf 7674737332057157451802) (lf 13624270987)) (node (lf 59926403915789) (lf 963870384741597238) (lf 59926403915789) (lf 59926403915789)) (node (lf 4765294659) (lf 7084387492795500675124) (lf 4765294659) (lf 4765294659)) (node (lf 122060556337312) (lf 1022421579353014298) (lf 122060556337312) (lf 122060556337312))) (node (node (lf 12147925139) (lf 3211591) (lf 8117414165925346115632) (lf 12147925139)) (node (lf 12282388643) (lf 954875280114745420) (lf 12282388643) (lf 12282388643)) (node (lf 13758980291) (lf 8855464076158700388406) (lf 13758980291) (lf 13758980291)) (node (lf 16175145129) (lf 138001326473276) (lf 16175145129) (lf 16175145129))) (node (node (lf 12684894349) (lf 3424627) (lf 12684894349) (lf 12684894349)) (node (lf 31339772813353) (lf 1135032458745249797) (lf 31339772813353) (lf 31339772813353)) (node (lf 132505178579089) (lf 8412670172889455689804) (lf 132505178579089) (lf 132505178579089)) (node (lf 7583965233) (lf 5682272792713718054926) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1351813) (lf 8389500989) (lf 8117261029244364079126) (lf 1351813)) (node (lf 56628540203047) (lf 117656670355502) (lf 56628540203047) (lf 56628540203047)) (node (lf 4362592303) (lf 1135006070465789998) (lf 4362592303) (lf 4362592303)) (node (lf 121510733439131) (lf 1130507969604599822) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 7527046280383705464964) (lf 3326247) (lf 7674692299359418548256) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 864793387331960837) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 97926681115941660810297348) (lf 9298023803242437673012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678058756990325784612) (lf 1022431475360464928) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 118209782145171) (lf 3473749) (lf 882809986475393086) (lf 118209782145171)) (node (lf 93091568025196665124454420) (lf 1135019265344110668) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51132727140365) (lf 8486421110491804434490) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941707) (lf 1022431477776384068) (lf 1941707) (lf 1941707))) (node (node (lf 6375612443) (lf 3383707) (lf 6375612443) (lf 6375612443)) (node (lf 106115288703129) (lf 918828887084220460) (lf 106115288703129) (lf 106115288703129)) (node (lf 14698569923) (lf 9298239989218691383372) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 7674539167076483022862) (lf 974899) (lf 974899)))) (node (node (node (lf 598033) (lf 3195139) (lf 6936768487716607623190) (lf 598033)) (node (lf 7046766631) (lf 138547525812270) (lf 7046766631) (lf 7046766631)) (node (lf 12886466746) (lf 918839882200645678) (lf 12886466746) (lf 12886466746)) (node (lf 121510733455565) (lf 1022421578950361108) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 5436219409) (lf 3359031) (lf 7305658340891777351716) (lf 5436219409)) (node (lf 62125695688749) (lf 1135009369605242938) (lf 62125695688749) (lf 62125695688749)) (node (lf 12027664485213765386246) (lf 9298185932829023305780) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108203214782563847118798918) (lf 124805576327204) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5973155865) (lf 3318163) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424645268) (lf 981902372551442437) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8707854109071898083468) (lf 9298185936127558189114) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194605) (lf 1022439175968505948) (lf 7584194605) (lf 7584194605))) (node (node (lf 10551960982613844508694) (lf 119855827861509) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 11584834533905444192282) (lf 7822239236948668891180) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 121510330785989) (lf 9298140915524447191126) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859795) (lf 6936768483318561112078) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 155659) (lf 16443416757) (lf 7674566191972782178324) (lf 155659)) (node (lf 12013887651) (lf 963864887183458348) (lf 12013887651) (lf 12013887651)) (node (lf 11658900736126696767532) (lf 7896125292435443646508) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 103367511432038389123694614) (lf 1022401787203895308) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 7379454317793767374980) (lf 3211535) (lf 6789122479731647971354) (lf 7379454317793767374980)) (node (lf 3959808043) (lf 1080962875541815348) (lf 3959808043) (lf 3959808043)) (node (lf 106115691389105) (lf 1035947767908483118) (lf 106115691389105) (lf 106115691389105)) (node (lf 778327) (lf 1022431474689376278) (lf 778327) (lf 778327))) (node (node (lf 12013723795) (lf 3440961) (lf 7231970444888118886438) (lf 12013723795)) (node (lf 3691421747) (lf 1026926277217255488) (lf 3691421747) (lf 3691421747)) (node (lf 13490512069) (lf 8855355989767643299894) (lf 13490512069) (lf 13490512069)) (node (lf 13282160193960214593576) (lf 1130507972691607612) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10805797005) (lf 3441003) (lf 10805797005) (lf 10805797005)) (node (lf 100617327796375) (lf 1080983764853276677) (lf 100617327796375) (lf 100617327796375)) (node (lf 1513271052884082704) (lf 8412697187890150195264) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 7584210991) (lf 7231916387398939181068) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 1597579) (lf 16510779624) (lf 8117450179329202356244) (lf 1597579)) (node (lf 125906229469349) (lf 100064484048942) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091061) (lf 8486529189186280128556) (lf 16980091061) (lf 16980091061)) (node (lf 12691760790363645214744) (lf 1022439170599796748) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 1155085) (lf 3211553) (lf 6493992592248802672672) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 1026920779524898870) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14161584323) (lf 8043618184630142189620) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 124804905238554) (lf 843875) (lf 843875))) (node (node (lf 14295441557) (lf 3342663) (lf 855780692129726512) (lf 14295441557)) (node (lf 1482805) (lf 981896874993221637) (lf 1482805) (lf 1482805)) (node (lf 1794251) (lf 9298239977124063477814) (lf 1794251) (lf 1794251)) (node (lf 893003) (lf 1044938474623098940) (lf 893003) (lf 893003))) (node (node (lf 14832279693) (lf 3252619) (lf 14832279693) (lf 14832279693)) (node (lf 11511025036863824265240) (lf 1080990363332509798) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5839167571) (lf 8043744298613848326220) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856689) (lf 6789077437138304417806) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 319495) (lf 1139548161054703804) (lf 7010483406417541988374) (lf 319495)) (node (lf 88859811120685952419553286) (lf 125353251864622) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4228341815) (lf 981884780365135918) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 1130517865209397262) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 9961448974183116652550) (lf 3522861) (lf 8117423164328507850784) (lf 9961448974183116652550)) (node (lf 8707709976289488437388) (lf 918836587491065914) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 117111747322053) (lf 8855355988668131672116) (lf 117111747322053) (lf 117111747322053)) (node (lf 134705812644037) (lf 1130525562998865952) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 963870386017198214) (lf 3178841) (lf 8560226106682844512324) (lf 963870386017198214)) (node (lf 99517816152213) (lf 981901275925528660) (lf 99517816152213) (lf 99517816152213)) (node (lf 100344827939107644646129676) (lf 8412670162993851039802) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958091) (lf 1022439174357893188) (lf 1958091) (lf 1958091))) (node (node (lf 4228128783) (lf 3506559) (lf 4228128783) (lf 4228128783)) (node (lf 12953526441) (lf 1080958476085477420) (lf 12953526441) (lf 12953526441)) (node (lf 48933972369429) (lf 8855401042256591503444) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023669) (lf 6789122473134578204686) (lf 2023669) (lf 2023669)))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 8117396137233185439766) (lf 79791760605869320014184452)) (node (lf 3825606697) (lf 864790088797028357) (lf 3825606697) (lf 3825606697)) (node (lf 35738356260913) (lf 1080969471201902638) (lf 35738356260913) (lf 35738356260913)) (node (lf 14832853197) (lf 1022425976996937748) (lf 14832853197) (lf 14832853197))) (node (node (lf 14026940559) (lf 3522871) (lf 7010555471708161441828) (lf 14026940559)) (node (lf 62125695672337) (lf 918839886025949248) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430052551) (lf 7084387493895012302902) (lf 14430052551) (lf 14430052551)) (node (lf 131407277777063) (lf 1022424878693253158) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805780629) (lf 3424613) (lf 10805780629) (lf 10805780629)) (node (lf 65424767508503) (lf 1026938371845161046) (lf 65424767508503) (lf 65424767508503)) (node (lf 16040730823) (lf 7822338327135587500096) (lf 16040730823) (lf 16040730823)) (node (lf 8389501005) (lf 5903624713299868942348) (lf 8389501005) (lf 8389501005))) (node (node (lf 4362346521) (lf 138547525812229) (lf 4362346521) (lf 4362346521)) (node (lf 9224227824150620029082) (lf 7527109346167288709164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705007206549) (lf 8855473100950141190230) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 7231970431693979353102) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 548899) (lf 974903) (lf 7010501419716539875348) (lf 548899)) (node (lf 55528894275619) (lf 1026915281966759980) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472891) (lf 9298077842039919706156) (lf 139101174472891) (lf 139101174472891)) (node (lf 135804653068487) (lf 1022408384273760268) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 5033271307) (lf 3277077) (lf 8117288053041151606810) (lf 5033271307)) (node (lf 12550758563) (lf 1135006070465789959) (lf 12550758563) (lf 12550758563)) (node (lf 106115557171361) (lf 1080989262411497518) (lf 106115557171361) (lf 106115557171361)) (node (lf 14967070935) (lf 1022438071759241238) (lf 14967070935) (lf 14967070935))) (node (node (lf 7748434236364146507923) (lf 3457347) (lf 8117450189224807006246) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 1080969471201902597) (lf 3959873587) (lf 3959873587)) (node (lf 15638012101) (lf 8855392018564662329398) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404873) (lf 891816086956720188) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12684845205) (lf 3285391) (lf 12684845205) (lf 12684845205)) (node (lf 7010591510958326464662) (lf 1135026961791287386) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16174948557) (lf 8486529200181396406336) (lf 16174948557) (lf 16174948557)) (node (lf 16175194343) (lf 7231979437793722482700) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 7158066364012550996100) (lf 16510681272) (lf 990873288056700948) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 105557411610629) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356244535) (lf 9298239971626505338924) (lf 35738356244535) (lf 35738356244535)) (node (lf 52233044189211) (lf 1022401787338113038) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 9887797105876965343236) (lf 3178789) (lf 7010510433512864399392) (lf 9887797105876965343236)) (node (lf 103915728511147) (lf 1080963973643681797) (lf 103915728511147) (lf 103915728511147)) (node (lf 1613893) (lf 9297996781644673400884) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 1022413883174158368) (lf 1892579) (lf 1892579))) (node (node (lf 5838675991) (lf 3490125) (lf 8117450194722365145136) (lf 5838675991)) (node (lf 33538930286613) (lf 1035940071326973957) (lf 33538930286613) (lf 33538930286613)) (node (lf 1679437) (lf 8043645209526441345082) (lf 1679437) (lf 1679437)) (node (lf 909355) (lf 1130517868430622782) (lf 909355) (lf 909355))) (node (node (lf 990879889287708812) (lf 3375485) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 101717107974313) (lf 1135033558995271782) (lf 101717107974313) (lf 101717107974313)) (node (lf 6107586627) (lf 9298122895628379537484) (lf 6107586627) (lf 6107586627)) (node (lf 1085498367919390896) (lf 675618015336906766) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1368199) (lf 778303) (lf 8191075027137100775446) (lf 1368199)) (node (lf 819747502366670982) (lf 126450682675207) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4228309039) (lf 864793387331960878) (lf 4228309039) (lf 4228309039)) (node (lf 51133398294605) (lf 1022399588717477908) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 2214731791) (lf 3457327) (lf 990879885126467616) (lf 2214731791)) (node (lf 91277957943850287122169894) (lf 1026922978548154426) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7822338331541218279556) (lf 8855392017465150701620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134705543946405) (lf 846766896543399972) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 2214797335) (lf 3293529) (lf 8191345269503022563398) (lf 2214797335)) (node (lf 134702591025317) (lf 1035944469373550597) (lf 134702591025317) (lf 134702591025317)) (node (lf 130306155323589) (lf 8412679170193105797178) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056395) (lf 138001997561926) (lf 2056395) (lf 2056395))) (node (node (lf 4228079639) (lf 9060073477) (lf 4228079639) (lf 4228079639)) (node (lf 34638710399003) (lf 7527082324569524437036) (lf 34638710399003) (lf 34638710399003)) (node (lf 51133264076821) (lf 8855419056655101018196) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007219) (lf 720654011610693646) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1384583) (lf 3211529) (lf 846759199223808022) (lf 1384583)) (node (lf 11879653543) (lf 918833288956182580) (lf 11879653543) (lf 11879653543)) (node (lf 4362592305) (lf 981896874993221678) (lf 4362592305) (lf 4362592305)) (node (lf 1810645) (lf 1022401787874983958) (lf 1810645) (lf 1810645))) (node (node (lf 11879587985) (lf 3309881) (lf 7010609514903689986084) (lf 11879587985)) (node (lf 106114751766673) (lf 954868679756480519) (lf 106114751766673) (lf 106114751766673)) (node (lf 15503909063) (lf 8855274924974350483510) (lf 15503909063) (lf 15503909063)) (node (lf 135805189808295) (lf 846773493613166640) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1269787) (lf 3359079) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407757334) (lf 1080981565829988357) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14966939847) (lf 8486421113790339317824) (lf 14966939847) (lf 14966939847)) (node (lf 16980517101) (lf 7674512144379207122956) (lf 16980517101) (lf 16980517101))) (node (node (lf 1319065) (lf 810742499852582956) (lf 1319065) (lf 1319065)) (node (lf 1548349) (lf 8412553061706957799468) (lf 1548349) (lf 1548349)) (node (lf 1098999269653364884) (lf 8855464095949909688410) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852564565) (lf 8117423154432903200782) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 1335429) (lf 2023655) (lf 7231871355800711905300) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 1080958476085460997) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685107373) (lf 8855392013067104190508) (lf 12685107373) (lf 12685107373)) (node (lf 1108007568553951430) (lf 1022421578413490188) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 11476770955) (lf 3211543) (lf 7674638252865355120666) (lf 11476770955)) (node (lf 33538393350181) (lf 864791192939266102) (lf 33538393350181) (lf 33538393350181)) (node (lf 869299194305118368) (lf 1135039055815114798) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 14832771233) (lf 1130491477735243802) (lf 14832771233) (lf 14832771233))) (node (node (lf 10182836929063844724740) (lf 3260741) (lf 7231970450385677025328) (lf 10182836929063844724740)) (node (lf 12550840499) (lf 1135012668140126272) (lf 12550840499) (lf 12550840499)) (node (lf 6107537483) (lf 9298122883533751631926) (lf 6107537483) (lf 6107537483)) (node (lf 132506789388489) (lf 1022431477239513148) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14832607387) (lf 3457393) (lf 14832607387) (lf 14832607387)) (node (lf 9076653869361651826838) (lf 1035953267681312868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1712273) (lf 9298194946625347829824) (lf 1712273) (lf 1712273)) (node (lf 62129856913457) (lf 5903624714399380570126) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 303109) (lf 2056379) (lf 6789095455934860443670) (lf 303109)) (node (lf 25841275035683) (lf 112159112134702) (lf 25841275035683) (lf 25841275035683)) (node (lf 35738356211759) (lf 918833285130780718) (lf 35738356211759) (lf 35738356211759)) (node (lf 12765570287955624935450) (lf 1022413881966198798) (lf 12765570287955624935450) (lf 12765570287955624935450))) (node (node (lf 13758472331) (lf 3309861) (lf 7674638256163890004000) (lf 13758472331)) (node (lf 130304007577765) (lf 1135007169977434117) (lf 130304007577765) (lf 130304007577765)) (node (lf 55531042054213) (lf 8043645206227906461748) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 1130506871300915232) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 84023517546404981246148614) (lf 3260753) (lf 8191210156016643063868) (lf 84023517546404981246148614)) (node (lf 33538661720085) (lf 1080976069681348684) (lf 33538661720085) (lf 33538661720085)) (node (lf 42336231399437) (lf 9298023806540972556346) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164704931299370) (lf 1130524465500487742) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 990895282853150860) (lf 3473789) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12953526455) (lf 1135039056553410672) (lf 12953526455) (lf 12953526455)) (node (lf 14295916691) (lf 8855464088253328293964) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 6493947546356924235790) (lf 958547) (lf 958547)))) (node (node (node (lf 335877) (lf 925761) (lf 7010501420816051503126) (lf 335877)) (node (lf 1384489) (lf 131950455947310) (lf 1384489) (lf 1384489)) (node (lf 106115691405495) (lf 981886979388424238) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832853205) (lf 1022413882368851988) (lf 14832853205) (lf 14832853205))) (node (node (lf 3288473613) (lf 3424565) (lf 6789149506826970382372) (lf 3288473613)) (node (lf 1450033) (lf 1080966172666970117) (lf 1450033) (lf 1450033)) (node (lf 8412670172896167501956) (lf 8855419039062914973748) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9003056068993060733092) (lf 1022424878559035428) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 3825410069) (lf 3440987) (lf 3825410069) (lf 3825410069)) (node (lf 9002857885867424759972) (lf 1080980467862077524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117504253868195217548) (lf 8855419042361449857082) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 1022438075651555408) (lf 1941613) (lf 1941613))) (node (node (lf 6375858203) (lf 100064484048903) (lf 6375858203) (lf 6375858203)) (node (lf 11584834534455804051498) (lf 8412526040109193527340) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 102762974726248130400632900) (lf 8855473099850629562452) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023603) (lf 6936714440123032567822) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1384581) (lf 3326217) (lf 8117423158830949711894) (lf 1384581)) (node (lf 12416524453) (lf 981883680853491717) (lf 12416524453) (lf 12416524453)) (node (lf 35737953509409) (lf 963886874261880878) (lf 35737953509409) (lf 35737953509409)) (node (lf 139103053717709) (lf 1022413882503069718) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 1543675923) (lf 3440955) (lf 990882084149723172) (lf 1543675923)) (node (lf 132504104607889) (lf 963875882433953856) (lf 132504104607889) (lf 132504104607889)) (node (lf 5436416071) (lf 8043645207327418089526) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 1022424879364341808) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10404369013426299748362) (lf 3539303) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 101717107957911) (lf 1135024762163740677) (lf 101717107957911) (lf 101717107957911)) (node (lf 999913480043151502) (lf 8043735284817523802176) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15906676941) (lf 6936696424625011425292) (lf 15906676941) (lf 15906676941))) (node (node (lf 12953329817) (lf 864785690750451717) (lf 12953329817) (lf 12953329817)) (node (lf 33539064504365) (lf 7527136367765052981292) (lf 33539064504365) (lf 33539064504365)) (node (lf 1761367) (lf 9298239996915272777818) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 999877188910776334) (lf 2007269) (lf 2007269)))))) (node (node (node (node (node (lf 90119) (lf 16980549813) (lf 8191029990041315360788) (lf 90119)) (node (lf 11476967587) (lf 918828891043889196) (lf 11476967587) (lf 11476967587)) (node (lf 68723839311917) (lf 8855301941074556616748) (lf 68723839311917) (lf 68723839311917)) (node (lf 52232641372183) (lf 1022395190134030348) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 1384601) (lf 3293453) (lf 999881586957287446) (lf 1384601)) (node (lf 1400875) (lf 1035926877187244037) (lf 1400875) (lf 1400875)) (node (lf 106115691421881) (lf 1080981565829988398) (lf 106115691421881) (lf 106115691421881)) (node (lf 6376087639) (lf 1130507970141470742) (lf 6376087639) (lf 6376087639))) (node (node (lf 12013707411) (lf 3326269) (lf 7010591501604692099110) (lf 12013707411)) (node (lf 1080969475564830864) (lf 1026926274868150277) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 5973352521) (lf 7896125297933001785398) (lf 5973352521) (lf 5973352521)) (node (lf 108807456308923179341512744) (lf 846777891659677752) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14698373275) (lf 3342697) (lf 14698373275) (lf 14698373275)) (node (lf 135802102669479) (lf 1026940570868416602) (lf 135802102669479) (lf 135802102669479)) (node (lf 1712209) (lf 8486466149786613104704) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 7231871351402665394188) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 1597575) (lf 16577650871) (lf 7305793440084505690132) (lf 1597575)) (node (lf 125906229436579) (lf 1135001672419213319) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472877) (lf 8412697176895033917484) (lf 139101174472877) (lf 139101174472877)) (node (lf 9076798001593970114710) (lf 1022431474018287628) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 11476885643) (lf 3490079) (lf 8191291202118238208026) (lf 11476885643)) (node (lf 90671650296583557193433100) (lf 981884780365135877) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 97322144410151951708749891) (lf 7527109350565335220276) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14899871904) (lf 1130507970409906202) (lf 14899871904) (lf 14899871904))) (node (node (lf 14295408787) (lf 3227975) (lf 8191201142220318539824) (lf 14295408787)) (node (lf 12282388627) (lf 963882476215304197) (lf 12282388627) (lf 12282388627)) (node (lf 14698520779) (lf 9298185933928534933558) (lf 14698520779) (lf 14698520779)) (node (lf 8855486620552901755048) (lf 990895278759051324) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14832377997) (lf 3473779) (lf 14832377997) (lf 14832377997)) (node (lf 35737953542185) (lf 1135032459349426276) (lf 35737953542185) (lf 35737953542185)) (node (lf 16174948553) (lf 8486457149184428113996) (lf 16174948553) (lf 16174948553)) (node (lf 111225344864161882050265136) (lf 5903633721598635327502) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 1613957) (lf 8389369917) (lf 8191048005539336503318) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 117656804573230) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 532543) (lf 837769590141796398) (lf 532543) (lf 532543)) (node (lf 122610245066907) (lf 1022424877082640398) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 1171471) (lf 3375405) (lf 8117414157129253093408) (lf 1171471)) (node (lf 8707655931444491223180) (lf 864793391962521658) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 117111747289283) (lf 7822338320538517733428) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076771388835266596) (lf 1130517866417356832) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 819738705199775878) (lf 3490133) (lf 8191237178713918963774) (lf 819738705199775878)) (node (lf 93091568025198314593222676) (lf 963886874261880837) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51132458639373) (lf 8855355991966666555450) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941675) (lf 124807723810884) (lf 1941675) (lf 1941675))) (node (node (lf 2214780943) (lf 3408255) (lf 2214780943) (lf 2214780943)) (node (lf 12953526453) (lf 954857684640055340) (lf 12953526453) (lf 12953526453)) (node (lf 14698569875) (lf 8043744303011894837332) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 8117261024846317568014) (lf 811059) (lf 811059)))) (node (node (node (lf 335897) (lf 3260675) (lf 7010555464011580047382) (lf 335897)) (node (lf 3288670245) (lf 819754097153851444) (lf 3288670245) (lf 3288670245)) (node (lf 12886466742) (lf 954868679756480558) (lf 12886466742) (lf 12886466742)) (node (lf 139103053766869) (lf 1130507970007253012) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 9731956877) (lf 3408183) (lf 8117315080136474017828) (lf 9731956877)) (node (lf 62126769446959) (lf 1135009369000722439) (lf 62126769446959) (lf 62126769446959)) (node (lf 12027736542807803314182) (lf 8855473082258443518004) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108203214782563847118798886) (lf 846767996055027750) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10268893333) (lf 3514795) (lf 10268893333) (lf 10268893333)) (node (lf 1499191) (lf 981902375571374166) (lf 1499191) (lf 1499191)) (node (lf 14027415751) (lf 8855473085556978401338) (lf 14027415751) (lf 14027415751)) (node (lf 8389501029) (lf 6124958620587021942796) (lf 8389501029) (lf 8389501029))) (node (node (lf 10551960982613844508686) (lf 126452897726469) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 105016045559963) (lf 8412535047308448284716) (lf 105016045559963) (lf 105016045559963)) (node (lf 117112149942421) (lf 8486529212276024311894) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 7010555459613533536270) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 548875) (lf 2023543) (lf 8191075026037589147668) (lf 548875)) (node (lf 8338730055520019054755) (lf 963864887317676076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557187765) (lf 8043699245025388494892) (lf 106115557187765) (lf 106115557187765)) (node (lf 122609976631495) (lf 1022405085738827788) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 1006739467) (lf 3178773) (lf 6936696432321592819738) (lf 1006739467)) (node (lf 11611234467) (lf 1080962875676033076) (lf 11611234467) (lf 11611234467)) (node (lf 106115691389089) (lf 1080983764853276718) (lf 106115691389089) (lf 106115691389089)) (node (lf 14967070935) (lf 1130517865746268182) (lf 14967070935) (lf 14967070935))) (node (node (lf 14161207443) (lf 3522881) (lf 7231979452087373643814) (lf 14161207443)) (node (lf 3959857203) (lf 1035933474257108997) (lf 3959857203) (lf 3959857203)) (node (lf 14027399367) (lf 9298077847537477845046) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404901) (lf 882808887701962812) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12684894363) (lf 3457387) (lf 12684894363) (lf 12684894363)) (node (lf 105015642742935) (lf 1080983766262743130) (lf 105015642742935) (lf 105015642742935)) (node (lf 1513271052884049936) (lf 8486484164185122619456) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 909415) (lf 7674638245168773726220) (lf 909415) (lf 909415)))) (node (node (node (lf 1335443) (lf 135256306679992) (lf 8191237155624174780436) (lf 1335443)) (node (lf 125906229502117) (lf 100064618266670) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 8855464070661142249516) (lf 16980091053) (lf 16980091053)) (node (lf 1549287205854838808) (lf 1044959917515800588) (lf 1549287205854838808) (lf 1549287205854838808))) (node (node (lf 42334217674763) (lf 3244321) (lf 6936714450018637217824) (lf 42334217674763)) (node (lf 90673421238057828838834188) (lf 1026920779659116598) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13624729795) (lf 8412553066105004310580) (lf 13624729795) (lf 13624729795)) (node (lf 811075) (lf 1022438072027676698) (lf 811075) (lf 811075))) (node (node (lf 14295670933) (lf 3375437) (lf 8117423173124600873008) (lf 14295670933)) (node (lf 33538661834773) (lf 981896877879017548) (lf 33538661834773) (lf 33538661834773)) (node (lf 1663115) (lf 7527136375461634375738) (lf 1663115) (lf 1663115)) (node (lf 892971) (lf 1130531062436134972) (lf 892971) (lf 892971))) (node (node (lf 14832607381) (lf 3449251) (lf 14832607381) (lf 14832607381)) (node (lf 11511056563710617518104) (lf 1135033558256893957) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6107603027) (lf 8412679180088710447180) (lf 6107603027) (lf 6107603027)) (node (lf 132506789224625) (lf 6936651389728249266190) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 581639) (lf 1139548161054572732) (lf 7674566193072293806102) (lf 581639)) (node (lf 88859811120685952352403462) (lf 125353386082350) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228341807) (lf 1035927976698888238) (lf 4228341807) (lf 4228341807)) (node (lf 9224362949183415074970) (lf 124804099932174) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 79174434898054) (lf 3359023) (lf 8191210140623480274976) (lf 79174434898054)) (node (lf 34637904994343) (lf 954865381221548037) (lf 34637904994343) (lf 34637904994343)) (node (lf 125907840344261) (lf 9298077846437966217268) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705812644005) (lf 1044959918857977888) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 963870385950048390) (lf 3211609) (lf 1044942872669519940) (lf 963870385950048390)) (node (lf 103916265447589) (lf 981901276059746388) (lf 103916265447589) (lf 103916265447589)) (node (lf 100344827939109294114897932) (lf 8486457139288823463994) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958059) (lf 1044959921273897028) (lf 1958059) (lf 1958059))) (node (node (lf 6375612431) (lf 3539327) (lf 6375612431) (lf 6375612431)) (node (lf 12953526425) (lf 1135001672419229740) (lf 12953526425) (lf 12953526425)) (node (lf 51132995625029) (lf 9298122900026426048596) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056437) (lf 6936696425724523053070) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1106053) (lf 3547567) (lf 7231970436092025864214) (lf 1106053)) (node (lf 7046832169) (lf 864790093427638324) (lf 7046832169) (lf 7046832169)) (node (lf 35738356228145) (lf 1135012667535654958) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980353243) (lf 124804502585364) (lf 16980353243) (lf 16980353243))) (node (node (lf 10805715085) (lf 3211577) (lf 7231916400593078714404) (lf 10805715085)) (node (lf 91882494649641645491159056) (lf 918839886160166976) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15503794375) (lf 7527109351664846848054) (lf 15503794375) (lf 15503794375)) (node (lf 135805324288199) (lf 1022425978204897318) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 12416393365) (lf 3457381) (lf 12416393365) (lf 12416393365)) (node (lf 34638307581975) (lf 1035945568885194757) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027382927) (lf 7896125303430559924288) (lf 14027382927) (lf 14027382927)) (node (lf 8389500973) (lf 6051198665889813790732) (lf 8389500973) (lf 8389500973))) (node (node (lf 4362346513) (lf 138547391594503) (lf 4362346513) (lf 4362346513)) (node (lf 9224227824150619963546) (lf 7822257251347178405932) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 134704470204565) (lf 9298194958719975735382) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566565) (lf 846754801177296910) (lf 8389566565) (lf 8389566565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7986798679) (lf 8191093040436098662420) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 1026915282100977708) (lf 55528357437477) (lf 55528357437477)) (node (lf 103916399665325) (lf 8043735273822407524396) (lf 103916399665325) (lf 103916399665325)) (node (lf 122609976533143) (lf 1022413881831981068) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 1812062219) (lf 3293461) (lf 8191075029336124031002) (lf 1812062219)) (node (lf 12550758539) (lf 1135006071204577332) (lf 12550758539) (lf 12550758539)) (node (lf 106115557105825) (lf 1135032458745249838) (lf 106115557105825) (lf 106115557105825)) (node (lf 14967087313) (lf 1022439171270885398) (lf 14967087313) (lf 14967087313))) (node (node (lf 1220629) (lf 3178821) (lf 8191345251910836518950) (lf 1220629)) (node (lf 3959840803) (lf 1080969472611582016) (lf 3959840803) (lf 3959840803)) (node (lf 15638077641) (lf 9298113876334496874550) (lf 15638077641) (lf 15638077641)) (node (lf 15638257865) (lf 1022425979681292348) (lf 15638257865) (lf 15638257865))) (node (node (lf 14832328853) (lf 3375473) (lf 14832328853) (lf 14832328853)) (node (lf 9076653869361651925158) (lf 1135026961925505114) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1712329) (lf 8855464081656258527296) (lf 1712329) (lf 1712329)) (node (lf 1974511) (lf 8117450174931155845132) (lf 1974511) (lf 1974511)))) (node (node (node (lf 1089541) (lf 16376463544) (lf 8191345242015231868948) (lf 1089541)) (node (lf 8412526040113556504708) (lf 105562042269742) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738356244527) (lf 819754091852234798) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909840411) (lf 1022405085873045518) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 9887797121270128132100) (lf 3195173) (lf 7231871362397781671968) (lf 9887797121270128132100)) (node (lf 97318390292621) (lf 1080963975053443126) (lf 97318390292621) (lf 97318390292621)) (node (lf 55530236715075) (lf 7527136372163099492404) (lf 55530236715075) (lf 55530236715075)) (node (lf 1859779) (lf 1130500274231050272) (lf 1859779) (lf 1859779))) (node (node (lf 3691175955) (lf 3539277) (lf 8117504237917893689392) (lf 3691175955)) (node (lf 64325524332597) (lf 1035940073407561804) (lf 64325524332597) (lf 64325524332597)) (node (lf 44535388921925) (lf 8412580091001303466042) (lf 44535388921925) (lf 44535388921925)) (node (lf 811083) (lf 124807321157694) (lf 811083) (lf 811083))) (node (node (lf 990895282853200020) (lf 3391869) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 101717107974297) (lf 1135039055815114757) (lf 101717107974297) (lf 101717107974297)) (node (lf 14430150867) (lf 8486484170782192386124) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367650955440) (lf 8117243010447808053262) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1630343) (lf 1720439936224313406) (lf 6125057705276382412822) (lf 1630343)) (node (lf 1035920284480454790) (lf 126452897726510) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4228309039) (lf 918836583665713198) (lf 4228309039) (lf 4228309039)) (node (lf 68725718605909) (lf 1022405086275698708) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 3288473615) (lf 3211569) (lf 999887084515426336) (lf 3288473615)) (node (lf 91277957943850287122169870) (lf 1026922978682372154) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8412634141899923931268) (lf 9298113875234985246772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229124) (lf 1022420480512458788) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 3825410071) (lf 3342681) (lf 1044949469739286608) (lf 3825410071)) (node (lf 134702591025301) (lf 1035944471454072916) (lf 134702591025301) (lf 134702591025301)) (node (lf 114912724033677) (lf 8855401027962940342330) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056363) (lf 1022439174492110918) (lf 2056363) (lf 2056363))) (node (node (lf 6375563287) (lf 98965106622469) (lf 6375563287) (lf 6375563287)) (node (lf 33539064422427) (lf 7822230229749414133804) (lf 33539064422427) (lf 33539064422427)) (node (lf 48933972254741) (lf 9298140914424935563348) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056439) (lf 8117288046444081840142) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1646727) (lf 3227913) (lf 8117414151631694954518) (lf 1646727)) (node (lf 12416524455) (lf 954862082686615557) (lf 12416524455) (lf 12416524455)) (node (lf 4362592289) (lf 1035940071326973998) (lf 4362592289) (lf 4362592289)) (node (lf 16980353229) (lf 1022405086409916438) (lf 16980353229) (lf 16980353229))) (node (node (lf 14027071633) (lf 3326265) (lf 7231979450987862016036) (lf 14027071633)) (node (lf 132504104607917) (lf 954868683179196480) (lf 132504104607917) (lf 132504104607917)) (node (lf 8486466154191170060422) (lf 9297996782744185028662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 1022420481317765168) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 6107127827) (lf 3408231) (lf 6107127827) (lf 6107127827)) (node (lf 93696104730988573316399126) (lf 1080981567239487574) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16040845511) (lf 8855355995265201438784) (lf 16040845511) (lf 16040845511)) (node (lf 16175177933) (lf 8117234002149041668108) (lf 16175177933) (lf 16175177933))) (node (node (lf 12953329809) (lf 810742499986800684) (lf 12953329809) (lf 12953329809)) (node (lf 35738222026805) (lf 8486340038001930223660) (lf 35738222026805) (lf 35738222026805)) (node (lf 1098995421161226388) (lf 9298185953719744233562) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852564533) (lf 8191210130727875624974) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1597573) (lf 2023639) (lf 6936768486617095995412) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1080958477495304236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091067) (lf 9298113870836938735660) (lf 16980091067) (lf 16980091067)) (node (lf 999917328870719638) (lf 1130507969470382092) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 13624254603) (lf 3277079) (lf 8191201130125690634266) (lf 13624254603)) (node (lf 26941055082509) (lf 918834384642424837) (lf 26941055082509) (lf 26941055082509)) (node (lf 869299194305052832) (lf 8043600170231632674868) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 14899970256) (lf 1022413882771505178) (lf 14899970256) (lf 14899970256))) (node (node (lf 10182981044251920580612) (lf 3293509) (lf 7305757426680649449520) (lf 10182981044251920580612)) (node (lf 12148170915) (lf 1135012667535654919) (lf 12148170915) (lf 12148170915)) (node (lf 6107521091) (lf 8412697182392592056374) (lf 6107521091) (lf 6107521091)) (node (lf 15638241481) (lf 1130517868296405052) (lf 15638241481) (lf 15638241481))) (node (node (lf 10805747853) (lf 3482023) (lf 10805747853) (lf 10805747853)) (node (lf 9076653868811560468630) (lf 1080989262411497477) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14027432137) (lf 9298239982621621616704) (lf 14027432137) (lf 14027432137)) (node (lf 7584161873) (lf 6051198666989325418510) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 565253) (lf 2072701) (lf 6936669408524805292054) (lf 565253)) (node (lf 56628003282983) (lf 112159246352430) (lf 56628003282983) (lf 56628003282983)) (node (lf 4362592311) (lf 981883680853491758) (lf 4362592311) (lf 4362592311)) (node (lf 12765561280206010400794) (lf 846754801915494414) (lf 12765561280206010400794) (lf 12765561280206010400794))) (node (node (lf 11611021453) (lf 3162407) (lf 6936804522011184791584) (lf 11611021453)) (node (lf 103915728511117) (lf 1135007170581987382) (lf 103915728511117) (lf 103915728511117)) (node (lf 55531042086981) (lf 8412580087702768582708) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280644) (lf 1130507970812559392) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 100615582834835) (lf 3342673) (lf 8117450201319434911804) (lf 100615582834835)) (node (lf 93089501971846011145191444) (lf 1080976069815566412) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 51132458688525) (lf 7822338323837052616762) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958125) (lf 999903577525436478) (lf 1958125) (lf 1958125))) (node (node (lf 2214813719) (lf 3506557) (lf 2214813719) (lf 2214813719)) (node (lf 12416639145) (lf 810742494416715820) (lf 12416639145) (lf 12416639145)) (node (lf 14698602707) (lf 9298185946023162839116) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 6789095451536813932558) (lf 958515) (lf 958515)))) (node (node (node (lf 598021) (lf 8389533761) (lf 8117306065240637866006) (lf 598021)) (node (lf 2751782949) (lf 138546786975749) (lf 2751782949) (lf 2751782949)) (node (lf 105565935583414) (lf 1035930175722176558) (lf 105565935583414) (lf 105565935583414)) (node (lf 14832853197) (lf 846758100450377748) (lf 14832853197) (lf 14832853197))) (node (node (lf 5435957261) (lf 3473717) (lf 6936723459416915230756) (lf 5435957261)) (node (lf 26941189365801) (lf 1080966174076698682) (lf 26941189365801) (lf 26941189365801)) (node (lf 1630279) (lf 9298140896832749518900) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 1130511269615927332) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5972893717) (lf 3473755) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424759956) (lf 1135023662652096517) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8707800064226900869260) (lf 9298140900131284402234) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584194661) (lf 124809334456408) (lf 7584194661) (lf 7584194661))) (node (node (lf 4228046863) (lf 102263507337223) (lf 4228046863) (lf 4228046863)) (node (lf 11584834534455804051482) (lf 8855247897879028072492) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 102762974708232082422267924) (lf 9298194957620464107604) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056419) (lf 7010501416418004992014) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1646725) (lf 3178765) (lf 8191210135125922136086) (lf 1646725)) (node (lf 15637749925) (lf 981883683739484212) (lf 15637749925) (lf 15637749925)) (node (lf 4362543153) (lf 981901273039798318) (lf 4362543153) (lf 4362543153)) (node (lf 14832804045) (lf 846759199962005526) (lf 14832804045) (lf 14832804045))) (node (node (lf 1812111379) (lf 3473723) (lf 8191345250811324891172) (lf 1812111379)) (node (lf 864788446778294416) (lf 981890277923356677) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5973286983) (lf 8412580088802280210486) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 1022425978875985968) (lf 1908841) (lf 1908841))) (node (node (lf 12550627475) (lf 3178857) (lf 12550627475) (lf 12550627475)) (node (lf 105015777091751) (lf 1135024762163740679) (lf 105015777091751) (lf 105015777091751)) (node (lf 1071971074081079438) (lf 8412670166292385923136) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 15906676909) (lf 6125057699778824273932) (lf 15906676909) (lf 15906676909))) (node (node (lf 12953329809) (lf 864785695381127212) (lf 12953329809) (lf 12953329809)) (node (lf 68723570860085) (lf 7822284272944942678060) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232775721031) (lf 9298194966416557129828) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007253) (lf 8191345238716696985614) (lf 2007253) (lf 2007253)))))) (node (node (node (node (node (lf 155655) (lf 16443547861) (lf 6125039689778361270292) (lf 155655)) (node (lf 12013838499) (lf 954857684640038917) (lf 12013838499) (lf 12013838499)) (node (lf 68723570810925) (lf 9298023798844391161900) (lf 68723570810925) (lf 68723570810925)) (node (lf 103367511432038939215151174) (lf 1022398488668962828) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 1646745) (lf 3326221) (lf 8191345243114743496726) (lf 1646745)) (node (lf 3154485291) (lf 1035926879268028468) (lf 3154485291) (lf 3154485291)) (node (lf 106115691421873) (lf 1135024762163740718) (lf 106115691421873) (lf 106115691421873)) (node (lf 6376087639) (lf 1022424877619511318) (lf 6376087639) (lf 6376087639))) (node (node (lf 14161191059) (lf 3350935) (lf 7231952430489609371686) (lf 14161191059)) (node (lf 8855301943827363070096) (lf 1026926277083037760) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 7047094345) (lf 8043699250522946633782) (lf 7047094345) (lf 7047094345)) (node (lf 13282128667113555558440) (lf 1022424879901212728) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 981886983751221386) (lf 3359083) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 135802102669463) (lf 1035947767908483077) (lf 135802102669463) (lf 135802102669463)) (node (lf 1513271052884082760) (lf 8855401031261475225664) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 7584211047) (lf 6936768482219049484300) (lf 7584211047) (lf 7584211047)))) (node (node (node (lf 1204363) (lf 16577798329) (lf 7674728321559367811092) (lf 1204363)) (node (lf 99517413531813) (lf 1135001673158066220) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980123837) (lf 8855419034664868462636) (lf 16980123837) (lf 16980123837)) (node (lf 12691760790363645214744) (lf 124803965714444) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 13624369291) (lf 3522847) (lf 990876586591584282) (lf 13624369291)) (node (lf 90673421238059478307651620) (lf 981884783251111990) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13356277955) (lf 7822257255745224917044) (lf 13356277955) (lf 13356277955)) (node (lf 14765654176) (lf 1022424877887946778) (lf 14765654176) (lf 14765654176))) (node (node (lf 117110136283283) (lf 3260743) (lf 8560136023695180660784) (lf 117110136283283)) (node (lf 12550824099) (lf 963882479369502796) (lf 12550824099) (lf 12550824099)) (node (lf 13758980235) (lf 8855473083357955145782) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 1022438074309378108) (lf 909421) (lf 909421))) (node (node (lf 14832607393) (lf 3506547) (lf 14832607393) (lf 14832607393)) (node (lf 35737953542169) (lf 1135032459483644004) (lf 35737953542169) (lf 35737953542169)) (node (lf 16174948497) (lf 8855392030659290234956) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074449) (lf 6051207674188580175886) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 122887) (lf 14020088509751603462204) (lf 6789122477532624715798) (lf 122887)) (node (lf 88859811084653856798556166) (lf 119852807602181) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576148527) (lf 918834384642424878) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029675210) (lf 1022425976594284558) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 3154255887) (lf 3440941) (lf 8191201133424225517600) (lf 3154255887)) (node (lf 8707709976289488486540) (lf 864793392096739386) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 125907840311491) (lf 7896125296833490157620) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132933) (lf 124805307891744) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 963853893275631750) (lf 3539285) (lf 8191246189211708604484) (lf 963853893275631750)) (node (lf 101716973740197) (lf 963886877550231636) (lf 101716973740197) (lf 101716973740197)) (node (lf 100344827939109294114947140) (lf 9298077849736501100602) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958115) (lf 138001863344196) (lf 1958115) (lf 1958115))) (node (node (lf 4228128791) (lf 3441023) (lf 4228128791) (lf 4228128791)) (node (lf 12416622761) (lf 981879282806931500) (lf 12416622761) (lf 12416622761)) (node (lf 8043744303020015894674) (lf 8412679184486756958292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 8191048001141289992206) (lf 679987) (lf 679987)))) (node (node (node (lf 598041) (lf 3293443) (lf 6936804516513626652694) (lf 598041)) (node (lf 3825541157) (lf 837768495663366196) (lf 3825541157) (lf 3825541157)) (node (lf 12819316918) (lf 981890277923356718) (lf 12819316918) (lf 12819316918)) (node (lf 14832853205) (lf 1022424877485293588) (lf 14832853205) (lf 14832853205))) (node (node (lf 10805715087) (lf 3424567) (lf 6789194542823244169252) (lf 10805715087)) (node (lf 62125695672361) (lf 1135009369739460666) (lf 62125695672361) (lf 62125695672361)) (node (lf 98531217821732469624815622) (lf 9298194940028278063156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563297027211302) (lf 1130506871703568422) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805780631) (lf 3375461) (lf 10805780631) (lf 10805780631)) (node (lf 31339772796951) (lf 1026938369496236037) (lf 31339772796951) (lf 31339772796951)) (node (lf 14966989003) (lf 9298194943326812946490) (lf 14966989003) (lf 14966989003)) (node (lf 7315693645) (lf 6936615359831718608908) (lf 7315693645) (lf 7315693645))) (node (node (lf 10551960982613441822734) (lf 131950455947269) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 105015911211163) (lf 8855256905078282829868) (lf 105015911211163) (lf 105015911211163)) (node (lf 134705007206597) (lf 8855464093750886432854) (lf 134705007206597) (lf 134705007206597)) (node (lf 1728691) (lf 7674638246268285353998) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 286739) (lf 974951) (lf 6125057704176870785044) (lf 286739)) (node (lf 1351717) (lf 981879285692973100) (lf 1351717) (lf 1351717)) (node (lf 106115557187757) (lf 8412634126500250615852) (lf 106115557187757) (lf 106115557187757)) (node (lf 122609976631447) (lf 1130491476795719692) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 1812045835) (lf 3195157) (lf 7010483408616565243930) (lf 1812045835)) (node (lf 12550774955) (lf 1135006070465789957) (lf 12550774955) (lf 12550774955)) (node (lf 106115691323553) (lf 1135026961187029038) (lf 106115691323553) (lf 106115691323553)) (node (lf 1827035) (lf 124804636803094) (lf 1827035) (lf 1827035))) (node (node (lf 12013756563) (lf 3547567) (lf 7674701309857208188966) (lf 12013756563)) (node (lf 3557187619) (lf 1035933476337795136) (lf 3557187619) (lf 3557187619)) (node (lf 15638012103) (lf 7896161326730020814902) (lf 15638012103) (lf 15638012103)) (node (lf 15638257893) (lf 1022424880169648188) (lf 15638257893) (lf 15638257893))) (node (node (lf 14832378011) (lf 3506539) (lf 14832378011) (lf 14832378011)) (node (lf 135802505322647) (lf 1080983766396960858) (lf 135802505322647) (lf 135802505322647)) (node (lf 12396716465226405969936) (lf 8855419045659984740416) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7449927727) (lf 8117360102938608271372) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 1597587) (lf 16510779576) (lf 8560172037099036901396) (lf 1597587)) (node (lf 6641602578041397330052) (lf 102263507337262) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808194401697964) (lf 9298185928430976794668) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1549287205720621080) (lf 1022398488803180558) (lf 1549287205720621080) (lf 1549287205720621080))) (node (node (lf 42334217707533) (lf 3277089) (lf 7231862355198526914592) (lf 42334217707533)) (node (lf 90673421238059478307602444) (lf 1035927976698888197) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14161600707) (lf 8486340042399976734772) (lf 14161600707) (lf 14161600707)) (node (lf 811043) (lf 1022407286104293408) (lf 811043) (lf 811043))) (node (node (lf 7822230218758660702340) (lf 3440973) (lf 8191210149419573297200) (lf 7822230218758660702340)) (node (lf 29140480991253) (lf 1026932871938015237) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698504387) (lf 7822284280641524072506) (lf 14698504387) (lf 14698504387)) (node (lf 909411) (lf 1022424880303865918) (lf 909411) (lf 909411))) (node (node (lf 14832607373) (lf 3187075) (lf 14832607373) (lf 14832607373)) (node (lf 11511056563710483300376) (lf 1135033558861054054) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6107619411) (lf 8486466156383682871372) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919587536) (lf 7010438366023221690382) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1171591) (lf 1139548160517701820) (lf 720658409657204758) (lf 1171591)) (node (lf 127005875314855) (lf 126450682675205) (lf 127005875314855) (lf 127005875314855)) (node (lf 4228341807) (lf 1080963973643681838) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956382669815962) (lf 137998239465486) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1187857) (lf 3408175) (lf 8191237162221244547104) (lf 1187857)) (node (lf 26941189316623) (lf 954865384510095418) (lf 26941189316623) (lf 26941189316623)) (node (lf 125908377215173) (lf 8043735278220454035508) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108474179749) (lf 1022408385884373028) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1253401) (lf 3227993) (lf 8191345268403510935620) (lf 1253401)) (node (lf 103916265447573) (lf 1026937269984591877) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912724082885) (lf 8855392020763685584954) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859787) (lf 1022431477910601798) (lf 1859787) (lf 1859787))) (node (node (lf 6375858209) (lf 3309953) (lf 6375858209) (lf 6375858209)) (node (lf 7084382990303170461848) (lf 6862999537914772619308) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 46734814781461) (lf 8412697198885266473044) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007267) (lf 7010483402019495477262) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1187975) (lf 3383707) (lf 7305757412386998288406) (lf 1187975)) (node (lf 7046897705) (lf 864790093561856052) (lf 7046897705) (lf 7046897705)) (node (lf 35738356228129) (lf 954875276826345518) (lf 35738356228129) (lf 35738356228129)) (node (lf 14832804045) (lf 1022438071625023508) (lf 14832804045) (lf 14832804045))) (node (node (lf 11879456909) (lf 3227961) (lf 7010591500505180471332) (lf 11879456909)) (node (lf 91882494649641645356941328) (lf 954868679756480517) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 127008023060679) (lf 8043618185729653817398) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805324288167) (lf 1022431475763118118) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 12416458905) (lf 3506533) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123407855654) (lf 1035945570965700694) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16040845521) (lf 8043699256020504772672) (lf 16040845521) (lf 16040845521)) (node (lf 7315497005) (lf 6493920523659648335884) (lf 7315497005) (lf 7315497005))) (node (node (lf 1297071879269580816) (lf 94566925844524) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 9224218816401005428890) (lf 7896044227642150830124) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1098999269653364932) (lf 9298239994716249522262) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566549) (lf 8117414147233648443406) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 1138821) (lf 7986798647) (lf 6789149498030877360148) (lf 1138821)) (node (lf 55528894308389) (lf 1035922479140667397) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685107381) (lf 8412670155297269645356) (lf 12685107381) (lf 12685107381)) (node (lf 135804653068439) (lf 846753702403866636) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 9597722763) (lf 3326229) (lf 6936768489915630878746) (lf 9597722763)) (node (lf 1417261) (lf 837769595174993974) (lf 1417261) (lf 1417261)) (node (lf 106115288670369) (lf 1080990361923141678) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967087265) (lf 1044959918186889238) (lf 14967087265) (lf 14967087265))) (node (node (lf 46732801122323) (lf 3195205) (lf 6936804530807277813808) (lf 46732801122323)) (node (lf 3959840787) (lf 1080969472745799744) (lf 3959840787) (lf 3959840787)) (node (lf 1663051) (lf 8486466144289054965814) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 1130512370738184252) (lf 15638257833) (lf 15638257833))) (node (node (lf 12684845197) (lf 3408241) (lf 12684845197) (lf 12684845197)) (node (lf 9076653869361651925142) (lf 1035953265466703877) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16174948553) (lf 9298185939426093072448) (lf 16174948553) (lf 16174948553)) (node (lf 1958119) (lf 8191237151226128269324) (lf 1958119) (lf 1958119)))) (node (node (node (lf 106501) (lf 2072827) (lf 5903651740395191353366) (lf 106501)) (node (lf 8412526040113757855876) (lf 105562176487470) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4362592315) (lf 837768490630152238) (lf 4362592315) (lf 4362592315)) (node (lf 12765570287955625001034) (lf 1130491476929937422) (lf 12765570287955625001034) (lf 12765570287955625001034))) (node (node (lf 9887797121270329483268) (lf 3227941) (lf 6936768493214165762080) (lf 9887797121270329483268)) (node (lf 103915728511141) (lf 1080963973643681799) (lf 103915728511141) (lf 103915728511141)) (node (lf 55531042021443) (lf 7822284277342989189172) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859747) (lf 846764697520144416) (lf 1859747) (lf 1859747))) (node (node (lf 5838659603) (lf 3178833) (lf 8117450199120411656248) (lf 5838659603)) (node (lf 31339638464533) (lf 1035940073541779532) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388921869) (lf 8486367067296275890234) (lf 44535388921869) (lf 44535388921869)) (node (lf 811051) (lf 138001460691006) (lf 811051) (lf 811051))) (node (node (lf 990895282853200012) (lf 3416479) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12416639157) (lf 1135039056419192944) (lf 12416639157) (lf 12416639157)) (node (lf 14698586323) (lf 8855419052257054507084) (lf 14698586323) (lf 14698586323)) (node (lf 1085497268139327664) (lf 8191029986742780477454) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 139269) (lf 1024113) (lf 6493992586751244533782) (lf 139269)) (node (lf 8486322021408760414342) (lf 131948911902725) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 516151) (lf 954865381221548078) (lf 516151) (lf 516151)) (node (lf 68725718605901) (lf 1022407285298987028) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 5435957263) (lf 3309873) (lf 8191345248612301635616) (lf 5435957263)) (node (lf 91277957943850287122137102) (lf 1035930177802911802) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8412670170696942895236) (lf 8855401024664405458996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041039229092) (lf 1130506871569350692) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5972893719) (lf 3359067) (lf 999920069864292440) (lf 5972893719)) (node (lf 134702322458773) (lf 1080980466318344197) (lf 134702322458773) (lf 134702322458773)) (node (lf 121509793800333) (lf 9298122885732774887482) (lf 121509793800333) (lf 121509793800333)) (node (lf 1663147) (lf 1044959921408114758) (lf 1663147) (lf 1663147))) (node (node (lf 4228079631) (lf 98964972404743) (lf 4228079631) (lf 4228079631)) (node (lf 34638576115739) (lf 7896017206044386557996) (lf 34638576115739) (lf 34638576115739)) (node (lf 64327403610133) (lf 8855464092651374805076) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023651) (lf 8191075022739054264334) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1187973) (lf 3260681) (lf 8191201127926667378710) (lf 1187973)) (node (lf 15637749927) (lf 954862085975212084) (lf 15637749927) (lf 15637749927)) (node (lf 4362575921) (lf 1080976068271767598) (lf 4362575921) (lf 4362575921)) (node (lf 1810637) (lf 1022407285433204758) (lf 1810637) (lf 1810637))) (node (node (lf 14027202705) (lf 3359035) (lf 8117450188125295378468) (lf 14027202705)) (node (lf 132503030833297) (lf 963875879145439237) (lf 132503030833297) (lf 132503030833297)) (node (lf 1646665) (lf 7527136373262611120182) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1130506872374657072) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 6107127819) (lf 3424615) (lf 6107127819) (lf 6107127819)) (node (lf 105015777091763) (lf 1080981565829988359) (lf 105015777091763) (lf 105015777091763)) (node (lf 14966907023) (lf 9298077853035035983936) (lf 14966907023) (lf 14966907023)) (node (lf 16175177901) (lf 6124994649384040972300) (lf 16175177901) (lf 16175177901))) (node (node (lf 1319057) (lf 819749699107340332) (lf 1319057) (lf 1319057)) (node (lf 35738222026797) (lf 8855274919476792344620) (lf 35738222026797) (lf 35738222026797)) (node (lf 9003002017000365523092) (lf 8855473103149164445786) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852433461) (lf 8191237152325639897102) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1138823) (lf 2023607) (lf 7010555462912068419604) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 1080958477629521964) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115557138605) (lf 8412679162496524402732) (lf 106115557138605) (lf 106115557138605)) (node (lf 1108007568553951382) (lf 1022424876948422668) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 10403045515) (lf 3326231) (lf 8191210137324945391642) (lf 10403045515)) (node (lf 33538393350157) (lf 918834388467810358) (lf 33538393350157) (lf 33538393350157)) (node (lf 869299194036617376) (lf 8855256909476329340980) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 122060556337312) (lf 846761398985261082) (lf 122060556337312) (lf 122060556337312))) (node (node (lf 83418980840614172431630340) (lf 3342661) (lf 7674692308155511570480) (lf 83418980840614172431630340)) (node (lf 12148170899) (lf 1135012668274344000) (lf 12148170899) (lf 12148170899)) (node (lf 6107521035) (lf 8855419040162426601526) (lf 6107521035) (lf 6107521035)) (node (lf 15638241449) (lf 103360737509436) (lf 15638241449) (lf 15638241449))) (node (node (lf 12684894357) (lf 3359091) (lf 12684894357) (lf 12684894357)) (node (lf 1515577) (lf 1080989263820882020) (lf 1515577) (lf 1515577)) (node (lf 16174948557) (lf 7896161338824648720460) (lf 16174948557) (lf 16174948557)) (node (lf 7584161841) (lf 6124985643284297842702) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1155205) (lf 8389566557) (lf 7010456384819777716246) (lf 1155205)) (node (lf 56628540153895) (lf 116553870065669) (lf 56628540153895) (lf 56628540153895)) (node (lf 4362592311) (lf 1035926877187244078) (lf 4362592311) (lf 4362592311)) (node (lf 12765570287405265141786) (lf 1022420479036063758) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 13758505101) (lf 3211559) (lf 828750298272432160) (lf 13758505101)) (node (lf 130304007577741) (lf 1135007169977434119) (lf 130304007577741) (lf 130304007577741)) (node (lf 97926090784102505085681668) (lf 8486367063997741006900) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280612) (lf 1022424878290599968) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 118207768879251) (lf 3375445) (lf 8191345264005464424508) (lf 118207768879251)) (node (lf 93091568025198314593337380) (lf 1135019264605519877) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132727140421) (lf 7896125300132025040954) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941731) (lf 1130525565012131902) (lf 1941731) (lf 1941731))) (node (node (lf 2214813711) (lf 3539325) (lf 2214813711) (lf 2214813711)) (node (lf 12416639129) (lf 837764092583591980) (lf 12416639129) (lf 12416639129)) (node (lf 14430134467) (lf 8855473095452583051340) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 6936669404126758780942) (lf 974947) (lf 974947)))) (node (node (node (lf 204817) (lf 211114554949696) (lf 7231871356900223533078) (lf 204817)) (node (lf 3288670247) (lf 138547391594542) (lf 3288670247) (lf 3288670247)) (node (lf 105565935583414) (lf 1080966172666970158) (lf 105565935583414) (lf 105565935583414)) (node (lf 16980353243) (lf 1022420479438716948) (lf 16980353243) (lf 16980353243))) (node (node (lf 3288604689) (lf 3506485) (lf 7010510435711887654948) (lf 3288604689)) (node (lf 35737416622125) (lf 1080966174210916410) (lf 35737416622125) (lf 35737416622125)) (node (lf 56630687899719) (lf 8486529193584326639668) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 1022425978070679588) (lf 1892455) (lf 1892455))) (node (node (lf 3825475609) (lf 3490139) (lf 3825475609) (lf 3825475609)) (node (lf 9002839869819446395028) (lf 1135023663256404052) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8707854109071898132620) (lf 8486529196882861523002) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389533805) (lf 124809468690520) (lf 8389533805) (lf 8389533805))) (node (node (lf 6375530511) (lf 105562176487429) (lf 6375530511) (lf 6375530511)) (node (lf 11584834534455803985946) (lf 9297969755648862617644) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 102762974726246480931749908) (lf 9298239993616737894484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056403) (lf 7231862345302922264590) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1253521) (lf 3195149) (lf 8191237156723686408214) (lf 1253521)) (node (lf 12416589993) (lf 1026919677798285317) (lf 12416589993) (lf 12416589993)) (node (lf 4362543137) (lf 1035944469373550638) (lf 4362543137) (lf 4362543137)) (node (lf 16980353237) (lf 1022420479572934678) (lf 16980353237) (lf 16980353237))) (node (node (lf 1812127763) (lf 3506491) (lf 6936768496512700645414) (lf 1812127763)) (node (lf 1080969475564863656) (lf 981890280809250880) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5436416069) (lf 8855301946572114755638) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243941) (lf 1022431476434206768) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14698111123) (lf 3211625) (lf 14698111123) (lf 14698111123)) (node (lf 105015777091735) (lf 1135024762902249558) (lf 105015777091735) (lf 105015777091735)) (node (lf 1071978771065159822) (lf 8486457142587358347328) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16980484301) (lf 6936714439023520940044) (lf 16980484301) (lf 16980484301))) (node (node (lf 1335331) (lf 864785695515344940) (lf 1335331) (lf 1335331)) (node (lf 68723570860077) (lf 8043645201829859950636) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232775720983) (lf 9298240002412830916708) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007221) (lf 5903633724897170210836) (lf 2007221) (lf 2007221)))))) (node (node (node (node (node (lf 548871) (lf 16443547829) (lf 7231844334202947633172) (lf 548871)) (node (lf 11476983971) (lf 954857687928700972) (lf 11476983971) (lf 11476983971)) (node (lf 11658630518499585720364) (lf 7822338316140471222316) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 103367511432038939215151126) (lf 1022399588180606988) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 1646761) (lf 3162383) (lf 8560289131788860375062) (lf 1646761)) (node (lf 3959791659) (lf 1080962874132037637) (lf 3959791659) (lf 3959791659)) (node (lf 106115691421857) (lf 1026940568519524398) (lf 106115691421857) (lf 106115691421857)) (node (lf 778331) (lf 1022425977131155478) (lf 778331) (lf 778331))) (node (node (lf 10403111059) (lf 3375425) (lf 7010609516003201613862) (lf 10403111059)) (node (lf 1466419) (lf 1026926274868150279) (lf 1466419) (lf 1466419)) (node (lf 7047159881) (lf 8486421108292781178934) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960348811304) (lf 855787289937690684) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10805797013) (lf 3391851) (lf 10805797013) (lf 10805797013)) (node (lf 105015642841239) (lf 1035947770123173978) (lf 105015642841239) (lf 105015642841239)) (node (lf 1513254010118275088) (lf 9298122889031309770816) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 925807) (lf 7010555458514021908492) (lf 925807) (lf 925807)))) (node (node (node (lf 1335435) (lf 16443580601) (lf 882786896731209748) (lf 1335435)) (node (lf 125905692598437) (lf 98964972404782) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058221) (lf 9298140892434703007788) (lf 12685058221) (lf 12685058221)) (node (lf 1549287205854937112) (lf 1022438071088152588) (lf 1549287205854937112) (lf 1549287205854937112))) (node (node (lf 7453250302387237781643) (lf 3178785) (lf 6125057710773940551712) (lf 7453250302387237781643)) (node (lf 90673421184014633310388236) (lf 1026920777309929477) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13624713411) (lf 7896044232040197341236) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 1022431474957811738) (lf 827491) (lf 827491))) (node (node (lf 12147957909) (lf 3293511) (lf 7231979457584931782704) (lf 12147957909)) (node (lf 12550824083) (lf 963882479503720524) (lf 12550824083) (lf 12550824083)) (node (lf 1663171) (lf 9298194941127789690934) (lf 1663171) (lf 1663171)) (node (lf 893027) (lf 999902478013808700) (lf 893027) (lf 893027))) (node (node (lf 12684796045) (lf 3539315) (lf 12684796045) (lf 12684796045)) (node (lf 94298575369917379513745432) (lf 1080990361923141637) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1728595) (lf 9298113888429124780108) (lf 1728595) (lf 1728595)) (node (lf 132507192074417) (lf 6493929531958414721038) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 188423) (lf 1139548161054703836) (lf 6936696430122569564182) (lf 188423)) (node (lf 88859811120682653817520134) (lf 125351036829701) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228341815) (lf 954863182198259758) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675162) (lf 1022431474152505358) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 3154239499) (lf 3457325) (lf 7231979448788838760480) (lf 3154239499)) (node (lf 8707709974640019669132) (lf 918836583665713157) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 125908377182403) (lf 8486421107193269551156) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307766132901) (lf 1130524463487221792) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7896026202252887867526) (lf 3424599) (lf 936856480538820676) (lf 7896026202252887867526)) (node (lf 101716973740181) (lf 981901273039798277) (lf 101716973740181) (lf 101716973740181)) (node (lf 100344237589254090412032012) (lf 8043735281518988918842) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056431) (lf 1022438074846249028) (lf 2056431) (lf 2056431))) (node (node (lf 6375612439) (lf 3473791) (lf 6375612439) (lf 6375612439)) (node (lf 12416622745) (lf 1026915279751725100) (lf 12416622745) (lf 12416622745)) (node (lf 1744981) (lf 8486466160781729382484) (lf 1744981) (lf 1744981)) (node (lf 13651122103079349665842) (lf 6493974567954688507918) (lf 13651122103079349665842) (lf 13651122103079349665842)))) (node (node (node (lf 598057) (lf 3416479) (lf 828744800714293270) (lf 598057)) (node (lf 7046766629) (lf 837768495797583924) (lf 7046766629) (lf 7046766629)) (node (lf 1581121) (lf 1026926274868150318) (lf 1581121) (lf 1581121)) (node (lf 139103053766861) (lf 1130511268542185492) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 11879456911) (lf 3473719) (lf 6936768495413189017636) (lf 11879456911)) (node (lf 62126769446957) (lf 918839882200645637) (lf 62126769446957) (lf 62126769446957)) (node (lf 12027736550504451858438) (lf 9298239976024551850036) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 131407277777095) (lf 1130507971215212582) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12416393367) (lf 3391845) (lf 12416393367) (lf 12416393367)) (node (lf 31339772698647) (lf 1026938371710943318) (lf 31339772698647) (lf 31339772698647)) (node (lf 14966988999) (lf 9298239979323086733370) (lf 14966988999) (lf 14966988999)) (node (lf 7315693613) (lf 8117206980551277395980) (lf 7315693613) (lf 7315693613))) (node (node (lf 1318945) (lf 131950321729543) (lf 1318945) (lf 1318945)) (node (lf 9224227824150620029098) (lf 7084387488397454164012) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510330671253) (lf 9298185951520720978006) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056518695862450) (lf 6936804512115580141582) (lf 9224480056518695862450) (lf 9224480056518695862450))))) (node (node (node (node (lf 548883) (lf 974935) (lf 6493992585651732906004) (lf 548883)) (node (lf 29140078338083) (lf 1026915279751708677) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953559227) (lf 8855355984270085161004) (lf 12953559227) (lf 12953559227)) (node (lf 118211661586583) (lf 1022407284762116108) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 2885787659) (lf 3227925) (lf 7674566195271317061658) (lf 2885787659)) (node (lf 11611234443) (lf 1135006071070359604) (lf 11611234443) (lf 11611234443)) (node (lf 106115557171377) (lf 1035953265466703918) (lf 106115557171377) (lf 106115557171377)) (node (lf 1827031) (lf 990874388038123542) (lf 1827031) (lf 1827031))) (node (node (lf 14161240211) (lf 3424579) (lf 855775194571587622) (lf 14161240211)) (node (lf 3557187603) (lf 1035933476472012864) (lf 3557187603) (lf 3557187603)) (node (lf 14027399365) (lf 8043735279319965663286) (lf 14027399365) (lf 14027399365)) (node (lf 16175145191) (lf 1130511271226540092) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403094669) (lf 3539307) (lf 10403094669) (lf 10403094669)) (node (lf 135801968320663) (lf 1135026961187028997) (lf 135801968320663) (lf 135801968320663)) (node (lf 1712333) (lf 9298140903429819285568) (lf 1712333) (lf 1712333)) (node (lf 909359) (lf 7010609501709550452748) (lf 909359) (lf 909359)))) (node (node (node (lf 1597603) (lf 135256306679992) (lf 8117459186528457113620) (lf 1597603)) (node (lf 8412490009117514285188) (lf 102263641554990) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 9298194935630231552044) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 1022399588314824718) (lf 1794139) (lf 1794139))) (node (node (lf 9887652990688889487364) (lf 3293473) (lf 6936723457217891975200) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 1035927978779656246) (lf 97318390292645) (lf 97318390292645)) (node (lf 14161633475) (lf 8855274923874838855732) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 1022408385615937568) (lf 1876195) (lf 1876195))) (node (node (lf 1237015) (lf 3457357) (lf 7674728336952530599984) (lf 1237015)) (node (lf 33538930286629) (lf 1026932874152804428) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698504331) (lf 7896071256936496496698) (lf 14698504331) (lf 14698504331)) (node (lf 909387) (lf 1130511271360757822) (lf 909387) (lf 909387))) (node (node (lf 846764701211852940) (lf 3219847) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 106115288719541) (lf 1135033558256893959) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839151171) (lf 8855401037858544992332) (lf 5839151171) (lf 5839151171)) (node (lf 1085498367919587504) (lf 7674521152677973508110) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1237127) (lf 9335178535360133824700) (lf 8117288050842128351254) (lf 1237127)) (node (lf 127005875298467) (lf 126452763508782) (lf 127005875298467) (lf 127005875298467)) (node (lf 516155) (lf 1135007169977434158) (lf 516155) (lf 516155)) (node (lf 1810525) (lf 1022438071222370318) (lf 1810525) (lf 1810525))) (node (node (lf 1140973581) (lf 3440943) (lf 8117459193125526880288) (lf 1140973581)) (node (lf 34637770711055) (lf 1026922976333217797) (lf 34637770711055) (lf 34637770711055)) (node (lf 125908377247941) (lf 8412670159695316156468) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497435301) (lf 792723701014855716) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1677910037) (lf 3277145) (lf 8560289157077627813956) (lf 1677910037)) (node (lf 101716973625493) (lf 1026937272199315540) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510062301381) (lf 9298113878533520130106) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859755) (lf 124807858028614) (lf 1859755) (lf 1859755))) (node (node (lf 1812127759) (lf 3342721) (lf 1812127759) (lf 1812127759)) (node (lf 1531963) (lf 7084360466799689891884) (lf 1531963) (lf 1531963)) (node (lf 51133264076869) (lf 8486484175180238897236) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007251) (lf 7674566188674247294990) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1253511) (lf 3178761) (lf 7674692293861860409366) (lf 1253511)) (node (lf 11342766245) (lf 918833285130780677) (lf 11342766245) (lf 11342766245)) (node (lf 4362592313) (lf 963882476215304238) (lf 4362592313) (lf 4362592313)) (node (lf 16980353237) (lf 1044959918052671508) (lf 16980353237) (lf 16980353237))) (node (node (lf 14026940557) (lf 3277113) (lf 7231952429390097743908) (lf 14026940557)) (node (lf 106114751766697) (lf 954868683044978752) (lf 106114751766697) (lf 106114751766697)) (node (lf 127008023044291) (lf 8486340043499488362550) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 124805710544934) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 828750302635278484) (lf 3539301) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 93696104730989123407855638) (lf 1035945571099918422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14966988943) (lf 8412634137495366893632) (lf 14966988943) (lf 14966988943)) (node (lf 16175177957) (lf 7231790286609372577804) (lf 16175177957) (lf 16175177957))) (node (node (lf 12953329817) (lf 94567060062252) (lf 12953329817) (lf 12953329817)) (node (lf 9224227823600260169882) (lf 8043618180232095678508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 990909030104334484) (lf 8486529214475047567450) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389566517) (lf 8191201123528620867598) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 1204357) (lf 7986667575) (lf 7010510426915794632724) (lf 1204357)) (node (lf 55528894341157) (lf 1035922481221517356) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021045) (lf 8486457131592242069548) (lf 139100906021045) (lf 139100906021045)) (node (lf 135804116066455) (lf 1022420478901846028) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 10403029131) (lf 3162391) (lf 7010555466210603302938) (lf 10403029131)) (node (lf 24741897609229) (lf 864791188308672517) (lf 24741897609229) (lf 24741897609229)) (node (lf 7121298999747529801888) (lf 1135033558256893998) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 14966988961) (lf 1022405086678351898) (lf 14966988961) (lf 14966988961))) (node (node (lf 46732801155093) (lf 3227973) (lf 7010609521500759752752) (lf 46732801155093)) (node (lf 12282405043) (lf 1135012667535654917) (lf 12282405043) (lf 12282405043)) (node (lf 5167996995) (lf 8855401025763917086774) (lf 5167996995) (lf 5167996995)) (node (lf 16175145189) (lf 936852083230507068) (lf 16175145189) (lf 16175145189))) (node (node (lf 14832328845) (lf 3441009) (lf 14832328845) (lf 14832328845)) (node (lf 9076626847213796245654) (lf 1035953267547095140) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1974481) (lf 8855473088855513284672) (lf 1974481) (lf 1974481)) (node (lf 1974385) (lf 8191345237617185357836) (lf 1974385) (lf 1974385)))) (node (node (node (lf 172037) (lf 2056411) (lf 6493947550754970746902) (lf 172037)) (node (lf 1368103) (lf 112155286683653) (lf 1368103) (lf 1368103)) (node (lf 4362592315) (lf 864790088797028398) (lf 4362592315) (lf 4362592315)) (node (lf 12765570287955625000986) (lf 1022407284896333838) (lf 12765570287955625000986) (lf 12765570287955625000986))) (node (node (lf 11610988683) (lf 3260709) (lf 7010555469509138186272) (lf 11610988683)) (node (lf 97318390243469) (lf 1080963975187660854) (lf 97318390243469) (lf 97318390243469)) (node (lf 55530505183301) (lf 7896071253637961613364) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 1022420480244023328) (lf 1876069) (lf 1876069))) (node (node (lf 5838921751) (lf 3244369) (lf 8117459206319666413624) (lf 5838921751)) (node (lf 64325255864357) (lf 1080976068271767557) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132458688581) (lf 8855301948771138011194) (lf 51132458688581) (lf 51132458688581)) (node (lf 614443) (lf 1022438074443595838) (lf 614443) (lf 614443))) (node (node (lf 990895282450497676) (lf 3441021) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 106115288719513) (lf 1135039055815114759) (lf 106115288719513) (lf 106115288719513)) (node (lf 14295916739) (lf 9298140910026889052236) (lf 14295916739) (lf 14295916739)) (node (lf 974965) (lf 5903651735997144842254) (lf 974965) (lf 974965)))) (node (node (node (lf 204805) (lf 1024065) (lf 6936714444521079078934) (lf 204805)) (node (lf 1035927981128999046) (lf 131950321729582) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 516143) (lf 963872580610506798) (lf 516143) (lf 516143)) (node (lf 68725718556749) (lf 1022408384810631188) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 2214731789) (lf 3375413) (lf 6494001601647080685604) (lf 2214731789)) (node (lf 91277957943849737030778894) (lf 1035930177937129530) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8412670172895966150788) (lf 9298122882434240004148) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8707908163813707907236) (lf 1130507971080994852) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 2214797333) (lf 3391835) (lf 2214797333) (lf 2214797333)) (node (lf 6936804533563976614036) (lf 1080980467727859796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8707854109071898132676) (lf 8412697184591615311930) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023323630321834) (lf 124808529117264) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 6375563279) (lf 100064618266629) (lf 6375563279) (lf 6375563279)) (node (lf 32439015923739) (lf 8043591158634331406380) (lf 32439015923739) (lf 32439015923739)) (node (lf 51132995510293) (lf 9298185950421209350228) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023635) (lf 6125057700878335901710) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1253509) (lf 3293449) (lf 8560136009401529499670) (lf 1253509)) (node (lf 11879653541) (lf 954862086109429812) (lf 11879653541) (lf 11879653541)) (node (lf 4362575905) (lf 1135019264605519918) (lf 4362575905) (lf 4362575905)) (node (lf 2072797) (lf 1022408384944848918) (lf 2072797) (lf 2072797))) (node (node (lf 1204243) (lf 3391803) (lf 8117459195324550135844) (lf 1204243)) (node (lf 132504104607913) (lf 963875882299736128) (lf 132504104607913) (lf 132504104607913)) (node (lf 4899528773) (lf 7822284278442500816950) (lf 4899528773) (lf 4899528773)) (node (lf 9076843046387410583718) (lf 1130507971886301232) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 6107389979) (lf 3457383) (lf 6107389979) (lf 6107389979)) (node (lf 101717107957927) (lf 1080981567373705302) (lf 101717107957927) (lf 101717107957927)) (node (lf 1071978771065159878) (lf 7896161332227578953792) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16980484325) (lf 6936651388628737638412) (lf 16980484325) (lf 16980484325))) (node (node (lf 1581217) (lf 837764097616855084) (lf 1581217) (lf 1581217)) (node (lf 68723839311931) (lf 9297996777246626889772) (lf 68723839311931) (lf 68723839311931)) (node (lf 1098999269653250196) (lf 9298194960918998990938) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2072821) (lf 990869989521817614) (lf 2072821) (lf 2072821))))) (node (node (node (node (lf 1204359) (lf 16577781975) (lf 7231979442191768993812) (lf 1204359)) (node (lf 99517413499043) (lf 1135001672419213317) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953559221) (lf 8855401020266358947884) (lf 12953559221) (lf 12953559221)) (node (lf 1108003719927611542) (lf 1130511268005314572) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 11476787339) (lf 3162395) (lf 7674728324857902694426) (lf 11476787339)) (node (lf 33538124849165) (lf 954863182198259717) (lf 33538124849165) (lf 33538124849165)) (node (lf 869298094524989600) (lf 9297978767246163886132) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 14899970208) (lf 1022420479841370138) (lf 14899970208) (lf 14899970208))) (node (node (lf 10182981059645284720644) (lf 3162439) (lf 846773492874969136) (lf 10182981059645284720644)) (node (lf 12550856883) (lf 954875276826345477) (lf 12550856883) (lf 12550856883)) (node (lf 1679563) (lf 9298140897932261146678) (lf 1679563) (lf 1679563)) (node (lf 16175145161) (lf 124807186939964) (lf 16175145161) (lf 16175145161))) (node (node (lf 14832378005) (lf 3391859) (lf 14832378005) (lf 14832378005)) (node (lf 35737953558581) (lf 1080989263955099748) (lf 35737953558581) (lf 35737953558581)) (node (lf 14027432081) (lf 8043735291414593568844) (lf 14027432081) (lf 14027432081)) (node (lf 62129454063665) (lf 8191020979543525720078) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1220741) (lf 8389566525) (lf 7674539171474529533974) (lf 1220741)) (node (lf 56628003266595) (lf 116557158711342) (lf 56628003266595) (lf 56628003266595)) (node (lf 4362592303) (lf 1080962874132037678) (lf 4362592303) (lf 4362592303)) (node (lf 122610379350171) (lf 1130506870092955662) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 13758734477) (lf 3309863) (lf 7231970441589584003104) (lf 13758734477)) (node (lf 6936768500368374268044) (lf 1135007170716205110) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 97926681079912863791333380) (lf 8855301945472603127860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598382910851810972958756) (lf 1022425977802244128) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 118209782161559) (lf 3424597) (lf 7674728344649111994430) (lf 118209782161559)) (node (lf 93091568007182266614972436) (lf 1135019265209892940) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 44535388872717) (lf 8043699252721969889338) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056429) (lf 1022425980218163268) (lf 2056429) (lf 2056429))) (node (node (lf 4228128795) (lf 3359103) (lf 4228128795) (lf 4228128795)) (node (lf 106115288703145) (lf 864785690750468140) (lf 106115288703145) (lf 106115288703145)) (node (lf 14430134419) (lf 9298194953222417596492) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 7010456380421731205134) (lf 974931) (lf 974931)))) (node (node (node (lf 335889) (lf 3162371) (lf 8191102048734865047574) (lf 335889)) (node (lf 3825541159) (lf 138546786975751) (lf 3825541159) (lf 3825541159)) (node (lf 105565935583414) (lf 1135009369000722478) (lf 105565935583414) (lf 105565935583414)) (node (lf 1810651) (lf 1130506870495608852) (lf 1810651) (lf 1810651))) (node (node (lf 5436088337) (lf 3522869) (lf 7231871364596804927524) (lf 5436088337)) (node (lf 26941189365777) (lf 1135009369000722437) (lf 26941189365777) (lf 26941189365777)) (node (lf 56630687883331) (lf 8855464075059188760628) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273252903) (lf 1022431475628900388) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5972959257) (lf 3539291) (lf 5972959257) (lf 5972959257)) (node (lf 9002857884217955877012) (lf 1135023663390621780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8707854107422429315212) (lf 8855464078357723643962) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 127558583386200) (lf 7584194637) (lf 7584194637))) (node (node (lf 6375858191) (lf 112159112134663) (lf 6375858191) (lf 6375858191)) (node (lf 11584825526706189451290) (lf 7084369473998944649260) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 102762974726248130400518164) (lf 8855419057754612645974) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056371) (lf 6936723447322287325198) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1384593) (lf 3244301) (lf 8191246163922941165590) (lf 1384593)) (node (lf 15637815465) (lf 1026919680013271092) (lf 15637815465) (lf 15637815465)) (node (lf 4362477601) (lf 1080980466318344238) (lf 4362477601) (lf 4362477601)) (node (lf 16980353229) (lf 1130506870629826582) (lf 16980353229) (lf 16980353229))) (node (node (lf 10134659219) (lf 3522875) (lf 7010555472807673069606) (lf 10134659219)) (node (lf 1080961228892078224) (lf 981890277923356679) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5973286981) (lf 9298023804341949300790) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 124806381633584) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12550627467) (lf 3260777) (lf 12550627467) (lf 12550627467)) (node (lf 135802505339063) (lf 1026940568519524357) (lf 135802505339063) (lf 135802505339063)) (node (lf 1071978771065127054) (lf 8855392024062220468288) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16980484269) (lf 7010501415318493364236) (lf 16980484269) (lf 16980484269))) (node (node (lf 2617548835) (lf 918828887084204037) (lf 2617548835) (lf 2617548835)) (node (lf 35738221977645) (lf 8412580083304722071596) (lf 35738221977645) (lf 35738221977645)) (node (lf 48934106488855) (lf 9298240003512342544486) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 6124994653782087483412) (lf 16980549861) (lf 16980549861)))))))
set_option maxRecDepth 524288 in
private def p34590 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bda951d28d25163ce43a392a3255f165c3d84ef788ba3bda759d2ad08e211cc75952ad907234cc2248cfaa557095c77352a590ae2c142d292a0a5471c3c38f82811072123c3d592a5085a0ed41e382d910ae2c1495080f125454a9616c82f5254a4aa695092a790ae2c12952c16d077a4a8e41c88571a66364467d8c670d461e2c4068449047a0a2434091eea543022442b8b08a53f20e48cf8ad3089a292a94ec4fb253718b443ac06910ea253a949d29310e54a5e2c6894d252726a449b529185ea0222946c7d30f9620a245ac9a911694a2e3ed87d30e8e20e43e5871725161ebc41586d5091e0ad42164f3987e220dc3e9875110721f2c6f98d6125221a1c0bb9297032a066479c882b0e1e37ec3c5880d0b2e214c2ae89c31b7626d428c895711ee18f43e283da9e734a5c0ca88391ac24a445d18f39083e1084241848f079208d46168e1b1dee0a6c76b4f39a52e06640ca818b107235849488d9525323aec70d8f3908fe3bdc94692931b76150479852999072118294bc8391ac24a4441b8df302ee3a8c3a385970f62121423052958b4a0222949c7d30f961eac4145291889a324a4aec80f0d0616b431b895d12c623f44e483dd251f1cc4429528d8ea216742ae81a10d494a2e3ed87d30ffa1c5c415834b0da94a2617c82f701114a1e14383fd07b94a160a981610c0d4a0e41a867d22bd17de1cd8393020e059c0a245ef8bde1f3c2fb5281a4d2192c3ab85c30b820a3c93fc28b006149f625684a50bd90fae20c83eaa4f70c9c1928520a4f30c440bb91810c6e49de47f890d12bd499e40b9266a3f720d48fd49479356251a331c5b50cc549d648688fea4e7239c938c99b12ed47fe39c91ff11f549be16e82d2a4db0c4422383d8a4d713c437951fda32a26c2218c43123f949a63a687e10c95499e09b83728987130c01852658ee22122931c5910af5498618f8462a4bf147c2ab525d8a22022292dc5230b6a1984325521f907245641f6915b064a0c9c90f489f935a227a92cc8ad24af21d4034515990721d54148829322b123b64d488eca4ab2544478c96111e1494e1f881b2a4a316b4303524f83ee1a7a436c86d118549364c58738a4731dd42949238a43b197442587cf0c8926ce41c87e5064a0c9c90e864c90cf219c4d9524b899e155a91bd237128d49262d9861ca48b1e049225247851a1064922c0bf0589490e4e08954a4831e3c8ce523f900219f4425523d883620e48c1523b8f26471a310c10702950c062db85b900610bf6180807f05f9186e31087d70c3548e63c98756a46f26ac4e245278a56149c01852358d521b92919c6b10f2a13c440f86f8a463147c909522f84ea09bc36a522d8d621ad4129522b90da261439c52298e720b444c389b51199489e4228739136227044c2522584e20bea8aec95d22ba4672434c86912b9488e05f82c6a44326d44ab521f8a5e487629680308a4314942908030a327464c4ab521b8dfa1b8a90cd2071389485e35986b5006124be4cd892ea30719cc8c15215a2c6264a909c781238d48462d586510c69483e061857aa41b1abc3bd91c6a3eb47d44df5203850a480a905c6e32413233c903c9ab12e9481614282e105a145a68b48738a407110416e91ef90a647bc16852018e72256c8ffc99b131547f618883d8a3f719bc4008846a3f325544e0892aa16f42dc83181bb212d47de4aa91f5938226c28f9c99b11a147c6144844d05ae214c8f7c8d11336271a8f6c0ff025947ae0288250a3d311ac1d351e7875601a44778875932221d28f2c0510dd2094a8f1c04104de0804118436186fa0f321abc3570fa20d828f0c05104e209428efc5bb0c8d040e08281030fcd477618c83e6a3b7050c4118144a3b30c5c1ca51d78f42162a8eac03f02d602228e9c201045e08b4403835aa3a3080411751cf8ffa0d6a8e6c35b10121b2426a51cb80a20a2c12951c98d5e1acc26951c790720a343ab51c580a209cc04446118a461d5a305c6110c161f9a8e1c0530a1a02228e0c70d046146fe24782bb060946f61e691bb8ffa0d7a8dcc18703160d7a8dbc19b03420d7a459c9af116546c602891b0a36b0f1c38b8cbaa367122c24a8491222d46c612a8019011146be028827104ad247e4d6891ea35b166c04451aba34e18e41ed89550f7646a643689b11089469e47a88fd10da21a44d8895d0c6e18e43dc87291089469614682c7032e0fb28d1c8350eee1ffc42451a1906a19dc21287f71095467e1e483cb01114676408845510a5466e2898088a333466442289b110da23d44ce83d90e6a1f1a8ccc7270e561f1c1ec9197934226ac47c46598b6a19648bcc8370d1a45e28cac9c111e9464e43389c2a2af455c326516f8d4e1fcc3b3916ea3230c641af518f906a1dfc21587f71091463635786d2a317208c3f3518985b20a928c3c8370a46192a8c2c83722d5460e3be884c92170f0c1ad486b90d6242a8c0c17707c145fe09b81e0a2fb07bc1128088a2f720dc2dd869122f314a43225177906e16ec34885290c9945d64e19173936a23da8b8c30b07b145be10b86c287d70a341f5516d82ee0a2431b87c507c145ae29485bb0c9945a64da8986a2cf16ac3298634a2cb05dc1ee5163938226fa8b0c3c302560d6a8afc801109d457643489c8a2b7192c3f283eca2b3192c8abc5c10b8600c2331c6630c89) (ReplayFast.packedGroup 6 0x2aac390870f19f64acc3e987cb105a2c2407388391c9207242308f30961302242398e6302ce3a2c58481c51e61398e044814d0f2e037c7208939132222b40f64e418b16162428184f909fa14c47a88f45094a134a584c3bd10721172239c47708e620e43cb8b0901ce02248ea82fb029a0ef422e92ab1e6a3c247988e630092140c15a80df006e162c76b893704b638fe4d4887300d12c2641c8b090112059c1de845d1c82070c7414b09907201f417a8e3f1daa3cc45848f1a9dab011417a807d10723b540e181bd1e123a0c751842d020e0ed40a14e3f85ea01f441c8e3f1c822c2621683b516113b5617a80cd00fa20e43cb8b09076a0dec11a842d1dca3c8476a825b0a06057c01c92938b164a4c03452b792d226ac4db52b582ce0222959c59719f61d1c3d888d50fa61f2c958c2f9233e20b243ec87d0c554ab6583882ca553252444bc9ad112d2c1e0b68b06a54b215c6b452a1936a267c3e34be790ae2be25e7d29f17ce0fec5e7529f87fa1014650528d81ba07b2945c03b0ba646d408d9259929622364d7888ca36b13fc31651b1973221c279cc8ab03d90bb63a382ed255d3cbe1858311193d3cae1b789c51e2b26ac4724f0f8fe63bde4d58e1b93421f1a4a6c9a9129921f64a689a911550bb6555870f0e4202ec46a87d310721f2c3d5882d05da01bc03e814d078e05b40b583cb02ce0ef478a82fb08ba4aac79a8f311d763a0c731850301be03e443e82b51e1211dc6cc8c6b048233fa43ece63006e012414a86b71dae3bdc12d82bb00d2386c43889af10fa223405a8f0f02353c5678a8d39089233fa78ac437087a33ca77bcebb1dae398c78484770672330272fc80d0f16187c72f861c9d9320343c5857d0af6397e34084db10a648643704b0f8d021a8a176c70f0fa61f2c4168839161e0ee42449289235e2b945d88a61157e11341764b0f8e421c3c3e987cb105a1eac41c8e5f076a46bc77b8b0f1aca34e462f8cf308823b22587d1af1dee022407380f101da033478a8b0f1b3233fc2268ec89e2b20e422e83290d6e10dc9558f351e623aec70d8e410092140c23b815f006a022c784834b069a3b5c731825b00d221c44d7887d111a02c408f8f0f8a6212ec2e384d91e5d3bde41c845d1762298458e8abf08820bb272fc7ab0ea21d1c72f8089238601342bd4ee7a4e223ea72fc6b710720bd4078842d046a397c69c8bf71962085c1ff8ed49cbf20e42168ee7180a33041fc8e5e9dcf20e421684371dce30bc5e58bdd0f16203414483f306160f6447f890d0d46272c34088529dcf10dc41c928c9cbf085c76a4cfb8ea21d1c655c04d00a615ea5ccc9af10f92c3e9448c6a96134a2422e4b0781e20222569c449089a313a555c7471503165c3d64a4b87fa0fec4f842ed84823b9a05dc8d50fb61f4c3a388390f960bb479c80bb0e2e1ebc3d686d310561b5413e80f5008602248e2802100a61bd45558a8110ae2b145878a4b07fa0fec4fe822b14d92a063a387db0fa61bd4029883917622b9458e8a8114952aae13e83c305e608b2540c3f507e628941158a9294973cac77286df1e2902ee46a87471dee02ec13e87210f5d23563e987cb0e3e20a205dcef71e720bb494f80bb236a1f4c41c87cb149620a438787ab1502235467d8489089a3c22540cf211e36140c16c8839160a34cc5838b032542364406682f501e21a8c3c5880d17fe3ae46338681050e057c22691ef03da08ec92c4a4b95020be417a8aaa81774a7c77b8f3905da1d4c3a388390f621ebc38792ad14962a0407782c515560f0c05d928b195502ee1fd80ba955734cc1fe8bfe95032a045828b0901112a061e18a81233e2b441fd8a7e95032b4c1fd8a8094974a941dc85a523623b9472f8b99155609045254e5f9e421f743e5919f23aa010c72f8f0f0be6174c5a7529f9e721d1c94f87b125524ab65d18ba525294aa623392a4a54703cc044529f90ae119c79c82ed107235845d18ba5086e022417a8c2d251b0fd42308f08a36b2e8c5d292891b2902ee5408ce114fe32ec1fe808925122f6405d82c49e734a3438b82ed0e8e165c3d68f391dee0ef41e5816d107211749598ebb1e1211dc8da83fb1a654a2e2028bf09e731f4c3e5882d1072358417683c707960ef46708d9507e610dc22f8f089def1f4c3e5882c85db1f4c3e582ed10593ace2d287b097032e0c5c0808899f7292c524928891ab2b4c568928885db4a2c79c8747251a0a0438f870f05da23540f38eb3254a33ec3d84ec984824aaa67dc2d9254a20e442b8b051a66364435192a10f16203434082f518ce10b4144844d076a47bc1208cfa9d671d1c24792ae91ab4a3438f928b1e721d1c46a84830922123c75987b091ab3b24176928d0e3e0a049458f390e8e20e4952842d0f620ed442b8839160a4ab495080f111a93b26176928d0e3e0a049458f390e8e3b243d8848f05ea4aa2764c42125493ace75d883710a23b242ce85a50d264a7c7638b810caa2cba176d2a3251a1c3c140928b1e7220e43cb806f029a0f1c0b683cb077a10b414a92b11d663bdc17688d588ba3aea176c0dd08fe0bb446a81ed12c222ba955c83908ba4aaa958c29510721eac15d82b508ba095c9598f3525623b9a959c85725594ac60248f311c363b5c281803501b607fc034821b116621c277bc83907960ef40b6928b1d66)) (q (ReplayFast.packedGroup 6 0x439270dc041008642b4875847921dd0f4e02182ed174602ec52e8b1908820b5403c806b11aa1c3c00c8253175a01d43d582fb052a3ae470d83d31632010402190ad21be11f411d8ed721dd386e70d8e629d7323543d5881d00f201ac387801904a61f444138eb9072d0b5646a870f175a29743c686fb00860bb45d186a7007e010416a8f31151e1ff41e18e8306ae0d7455d83f1083a102c18388150482288457086e3050a11147734f3180860bb45d1821714423c861798f1a9dcf3b9c1ec4f1b808200f4784c421059123367848ec714420b744664f0994ba01d401e804100f20b6417d82d105060a24163841315c13b0e184839f06d93aee3a587b087a724241e9804305da386c5d147a585120c2c8ff83d887a73a0c54780c314ba2c6422088d50e1e2eb43c686fb00860bb45d186a7007a01043d287ab1d8e0b0c16488fb0eaa0fc44cd8977101a0f4c584868109b6160216ac59700860bb45d18e1b05a939368f988fa9c371a9433a8671167e12ec5ae490980860bb45d187fb16ba232e25d8b3f008600f474542d58176297458c844100f201ac46a870f0032094c5d6804305da2e8c16a8ebb11963b0c52e807500f20b6417d8e1b1d0624243f98a8e9c372c640218abb1c9a090454790b308ee109c8844909852a2c64353803f008620747418a8f042a3b6c76b9007218e3924196837512121f9c40689ab0b4e386a76dc81d10593b5e741881d13d600fc0218edb06ea1f9c76b8ee58ce217ba76dc0d1007e00f40198043227e407c7c8914102ae022c05785031d313b5e03b807906c2005c00d80430396070c83e868d0d1e171276ad1970f8d232e75d8b1900f201ac46a870f0032094c52e8bad00860bb45d187ab1daa090455d8e83151e1fcc4654ed5a16611fc88048cb8086297458c82ed1746085c4658a209d772c6403c806b11aa1c3c00c825314ba2eb402182ed17461f243e887e90ffa209c54782171c9a28841cb88cb1d7301dc00b806b028a383634786a29197110446a86fb00860bb45d186a7007a01043d58eb885ab297458c844100f201ac46a870f0032094c5d686fb00860bb45d186a711962d743fd82d515763a0c54787f3042e383476182d914421fec02186a70df62eb452e807900d6006412982d515763a0c54787f31d750b5612082d508fe42ca741c03f00823a0a465ca5d1632110446a870f0df6010c1768ba30fe238344658ec38f261ec2741c3171d850b563c688150482482c16a48cb80ea01e417d82d9175a29743c6803d0086232c7414e4d86522c6403b804300f22aec1e68241073e4412465c7f10d4e1d9435d89651382232c7264ebb807a010c75d88cb1382259435d87651d073a0c59f4ebb8f1a393672682d29c1b297422088d50e1e2eb43c686fb00860bb45d187ab1d7638343538ec714421d9c16e82850d760b4c4b289c111953b1e01f803d00820b0c1648283051a0fc4570843107b22aec183830b151e3b0e1da835c9c1b1a9c7064ebb91aa1eac52e86fb00860bb45d186a7007a01043fe8441151e085c5108eb985860b24141828d07e22b8418583d91c1b23d44e089650d761d947064e99a36201a2745c59d1d0719d42b04e6780d246c405a4e6380ea005403580410086032c7ee4e4d807a010414182891c820b1a724c33506721202720c41915c138d61dc84590725387e1468419058d38362ce8b3e99f716443d64b49807e010c80c90230dbe40b2555c03d00821ebc3a582c295031e445404987a4ea0f624aac7910de923563c98a80919b0a1416848878b6a19942fa46d3903620a21ebc3b9103a20aa176c6af05d90f4e141828d15c21134429830b138645cc1ec42ed8ff21c5c36940bb81762aac37d870f05da0f4c5d6880d0f16165c41c8ae1106e2e4401f803d00861a9c3ee87510f96156c59f87650a3217cc5ae87f10b5612ec32886bb12ca27044aa8985133a18ec39c83d70f8d0f4e42b859707a51f4e1e1835c88e7266c4b543d385da00fc01e804315561c3c37d80bb0d4e20dc3ee87510e8e20e43e587b10ab611cc3b187eb07a60bcc3e985f3159a281c5908b5316920ff4143878b0a32195491347d38fd600fc02088370fbe20e43e587d316662b245008b2b147220341fe86530b5611348cc831106162a7453883b906b91f4e3f58763007e00f402080430d4e1f7c3e584bb0cae1aec70f8e671db625a44d589b7108a0fc414f833906be27c21e9c7eb0ec600fc02186a7106e1f7441c87cb15fa2b0c5868ae90f16146432a85f315de12ec2d586bb12ca25a44e089ab12aa26144db863b0e720f4c422447385b21a9c5c88ae1175a2c6459f880d0f160bcc3b2851914422974143844d0e7226244c389ab136a25d44668b0905a6136c90742ed91aa1f4c3a387cb0b2e1ec467d92b108e62aac390859701760bb467d86b710ae1f2c3e988d50e8e1ec4956888701ce022494c8ebb0fa620e43e5882d077a33a6227845519d1221e46a87470f621f2c3e992ad1d8620e43cb8e3501aa390423089351d7626b44438e490116024c7068e99032e065476388431d713926022845701912c263c586e088e74acc3e587d311aa2aac39087470b2e1ec405d8cfb0e1e1adc41c8797105a11cc58480cd01ce39247208939132222b47318e4d0392118479a4e6382be07b2724c7470b2e1ec446a80bb0d6e) (q (ReplayFast.packedGroup 6 0x1b94550c8451542193c2f78a068dcb0c2435389b9136e266c4d5897711ca1b94371836d09b61bec35c833516912a863f58763108a193c32b88cf14010f96020803d1d8e005c03b806b0286005403a80cb1552298c51489f5155e1d8c3f5878f080a0a1410b880d0f2610bc0208eb907ca270473a8e37137e26160ee885287cb1a9c2178eb9138226144df873910a6145434086890d0e1d5c5508aa507ca45aa4cfc6b1133d3b5e86d90531fae121c0e190a69d8f0bcc14682c29503207418f8e3504a61c3c5404eb98d4e259446186bd054a3a0e37d82d90f5d23de19e82a511b6239e4cd88c6919f00f4021859d0ac1233616a804305da00fc02088e70f9a1ac43f188cd119e215c5828a3315862c3447b8a6b0ec61fac724835f06ba2a641f8839d088a0c441208815108a0db478a89b691ef1d343f087cd007e00f4021864f0abe17d4574865715dd239e16a804305da00fc0358019008201e44678e8310ae2c145198ac314d61a9c3c78289089a39241288a9908ba267c4088311161a090488590dd0d721b8c4b98977136a266c47b88e724da0db41f8839d06ad3a0e42b8a6b1c83105401f80411c3f1ff48c849eb851245c24cfc70f10322552467c2d500860bb446692a705aa215c3b186a70fde00f40218a3315861e3c22683fb05120c2c1ec88f511f627044cd89b11316211439c864f0a2a157c574853b0a6e11847c848cd9c3e01d403c82fb0fa71e4c95745338e1e1e443d7447d8b5a1a0c31b43a58ace187216ac2d50f9a1f8c1d285cd151e23543878bad00d60064020807914ba094c299847d1576233c1208ecc8b9b00fc02087d28a6701e403588d50e1e00641298a5d074a0b543e689eb1d062a3c23ecf3108f90e9658c82d511aa1c3c5d686fb00860bb45d186a714ba11044668a8f074a288410b8eb8874b29743c6874d0e9e1bec01e804100860b0c16387ab07e2156c59f8e410eca1fcc353828906160f6447a88fb1382266c4b2898b0d761ce429c85331c450b5616a88d50e1e2eb437d804305da2e8c353803f00d60064020807914ba094c3c683a5119e27ac55d88150482437c80686e312e626d44cf85cd0ffa0f0c1ab835d0632121c570844521b917363878bad1576205402182ed17461a9c01f8a8f0fe60c243e385a70b9a2d74761c7fb0be527ae4f58a8f1c931ff474149eb8772207452e807900d62354387801904a6233c37d804305da2e8c35387f313d60e4c183831f15c20a247908a210ece0fe435e8965138223d422583d893d7297403a803d002a01ac020848d08b2121c57082c9019628841fc90db21ce0b347ec48cf91aa1c3c5d6878d0df6010c1768ba30d4e00fc02088cf1576205412086e312e626d447b89eb151e1ff41e1835706ba0c641f8830715c225d6144897493d700f402082170612288417982c305920a0c14683f115c225d622283d8919f010c1768ba3007a010440e83b9119e0e4c18b8a8f042e2884484c2f31e11233e01f803d0082123424382c906ae288410b8a8e874b0b541d2804305da2e8c46a86fb14ba2c64353870f175a11044668a8f1d7228843f9803d0082387c570828906160fcc1ec88f51382259435e8765167e233c16182c90eaa06942af48cf8086235401e80410f56156c2b08755034a0b1a1d2c04305da2e8c35388d50df61c3c5d68a5d163211041d288cd963229743c687fd1d062aec40a82410dc625cc4ba89b5135623dc46788cc874b297458c844111aa1c3c5d6878d0df6010c1768ba30d4e2a3c1d28abb102a09043718907a4e63b0a1d2c04305da2e8c547821714421fcc52e8b19088223543878bad0f1a0b5437d86a7007e00f40208e1f15c20a2418583f307b223d447d89c1133625944c583a505860b243aa81a50abe2cfc3b286bb0e7212ec28c8b5d17221fec2da85f4874b297458c844115c20a2454783f306160f6447d899b11a223d44e0890700860bb45d18217042a23543878bad0f1a0b540f382d90f5639241698481073a0e9476d8a5d163211045708289151e0fcc18583d911ea27044b2804305da2e8c3f988d50df61a9c4f5803f007a00cc48486bb204e3dbc81287650a06033c7334e1f807a010470f4e1b807e01044654987867a10c64b5899b11b50f4e14383f508610b5646a870f007e01ac00c804100f2297412982d507a611f454788cb8786107c1ab447d91aa1c3c5d6878d0df6010c1768ba30d4e00fc02087f308fa2aec40a82410612437c80686e312e225cc4e089b512ca267c35e87c70eca169c2e68b3f16ba1fec33d85f488fb010c1768ba30fe6235437d86a7077211f478d849f093a28841f8842f08b21d9c1428ae10d7a0c2c4c3896e88fb1fcc35382d905e628843b382850d7a25a44d588c5054a0fc41fc849908b22b821e9c2d500f201ac46a870f0032094c52e8bad00ea010458c83d3151e1ff47418abb0482429c23b847f21b6435c21382fa87a72c6416a807900d62354387801904a629745d6807700820ca41e98abb079a09041cf90d887a7010c1768ba311aa1bec52e82d516323ae451087f3088201041e988cb1c360e7423d847c9d731fcc353876705ba0a141ff86bd054a398e4b489ab1189386e01e804105860b24763828d07e223d457089c10616235c19e48cb80860bb45d18b1911aa1fec4138b5d1196386a23ed0a908fa) (ReplayFast.packedGroup 6 0xb7c5148a2d07720c2c22788c7945a0a1c3b583d911ea07dc4e0849d1186462216fc457050a085c35382d50ed61fbc4668b5308ce00fc01e80330082010c7bf901121e6231c18589eb11ea27044b288c311ae26c475c86bd054a0cf4422874904d6140416f81590c9e150c8f3855f13bd231e10b82850ed61fbc54a83b916da07dc422849d13720b644cd88c7054914ce02182ed0a663c8450845338fde0f9401e806b0032010403c86a70ec614cc1b1830904a2267c46889ed145a293c1798aab058611243c586fb05061d2c1ec87b111ea23ec4e0899b12ca26c44c5859d0d76211439c85371471234622989be8a6700f4020807911a227b451482f3058620741dc853323960e4c3e8882c91a3115c4df487385aa233405d83e516a6010c176806b003201e4217890906c609444cf8873144e29fc5328a850d4e0a2418888d107b121ce0358079003202ec16a88cd07ca2d4c484836304a2267c217804305da2a044398a4915a22e5c14289eb0d52234612088150f1a23ec4cd88d112ee1e4c1688e830dc521ce16a80bb119a0f945a9890915021dac18487ef00d601e400c836304a2267c217803f00861a9c10b8873145a293c14383d9102a23d447c89c1135626c455289a1108a28fc3e3864f0ff6169c2fa487381760b5446683e516a62424540821700321dac3f7806b00f20d8c128842f050a21cc4f588f513821e4c75c4873842e267c21782d5119a2d4c233803f007a00cc020804313b62b5412090db201a437c7bd8487090a429c86b815701ae0b6c0f68b6d1156438c4d4867110e62b3425c80689daf09043714b53807a01041f8896b1496299420289f692d70bcc1644909885e0f9402182ed007e24243b5896b144e29fc53282850fd6276447a89c113622d4a4ecc03f007a0f748b2817114f6197c0fb81b092d71dac217846700860bb401987ef12d62a5455489d914520a2418589eb0d4e085c47a89c112ca230c46b86bd0d860a9419e834104d6140416f898582b2479a4b5c7ef0ed610bc02182ed007e25ac5248ad113d623d44e089b1130925ae40e87ef0ed610bc10b896b145a0c2c14383d911ea27045528ee70ff628fa4b5c2170d4e10bc3f7876b0f1e0a145b68845137226c44cd89c112d6231c4c588f50d7a1b0c15282ab0e7227ac37d85391592167416c87b496db0a1410b86a70fde1dac32788cf15422d2418589eb11ea27044b288c3154a1b0c155854316412d26564865715992a8601f80430bdd21b643688f4921300f40208a81121227c2540c42f137f0f9401e804112121fbc02182ed007e27b44fb8a1113d61d8c47a89c113622a82472c7cf10590f961f286e58ffa0c642e643e580d601e400c8a8104a2267c020803d1d8e010c17683e50dca23944df8405144e2a14229824121ba0a7c7c049bf807e01044f689f1142e114c12090dd0672405a472c06b00f20064128803d0082010c4728811137e289c53f8a850f1e0a1422986a70482442c86e8f810d720a6c371920905a126fe03580790032094401f803d008226fc5248b9708a6090486e91071f02405c14d833521fe123c88149bf90221dac03580790032094403b8075002e005410b80cb0286115418487ef008243c486e8fdb20b20d9c19e90ed0b96123c16690e88b971a9c01f804311b6237c4cd890d12d626f44d386c3108a1f1c32785a70b9628fc3fd85f491cb27b450b84530482103c88346e5808200f4763806b00f200641288075002a2aa45318a2913ea1d8c10b878f050a101437282a50196115c86e82cd1fb51b9620282170fd61d8c35388c5119226ac4868969137a263c36188450e72193c29b88cf15390f960358079003201dc5408251133e010401e8ec700860bb403a8017002a10bc065814307ca204437288e5080a289c542878f050a09044df90531fae3dec0ee829d23dd26fe142878f05320a7c8f78f7503ba3d8a472c01500ea01ac065803f008227b44f88a17048223948298fd7038607dc85348e5865e0ce480a8f9d1ffe122c0e190048dcb010c1768079003201ac5408041007a3b1c128899f085e00fc3728a4914fe28445cb82850fde0c243b5824111ca26164228a410c9e17bc5a748e58f1e20444dc89b71362266c4d589c111a223944df82d7130a0dca520c76b0fde21143278657119e2cba372c04300f2006403580771502010401e8ec704a2267c40880170286005403a80cb085e00fc3b187eb0dca29045138a850f1e090476b8b49133626e45a9c845155e193c2f78a7496930a14353803d008623444bb82d10dc60a6c35c8f82955f21143278657119e29c2520c811002a01d403580cb085e010418482171dae2904527878f155e206c5b6813720ae3e9424282cd20a92abe3f587630d4e2d2477389c1133a26fc3e388530b4e1a043448aae96931fac35387cf0ff62d4c55289c1133a26fc3e388530b521a04557c61d16d929061848811085e01043c58241155e206c5208137081e415a557c7eb0ec61a9c5a48ee7138226744df87c710a6169c3408689155d3b9e353896511ae1af419e86fb073a20aa5a4c7eb0d4e1f3c3fd8a3f154a27044ce89bf0f8e214c2d48681155f18745204aa58fd61d8c353896511ae26c436183410bae2112372c7eb0ec6204400a807500d6032c217899f007e010402189ed13e2285c3c782411dae)))) (q (q (ReplayFast.packedGroup 6 0x41563fb84571a2e1a2452089c32442271c3c686a920461d043ac877d0efe34245f282851332146468e90550df620ac3eb868d20b31974322505588ae1a2452089c724e2204c3c686e109b61a342bb502d826204d4813c85f10c5409662684571a2e1a246928a4113864884784873b1a2e1a243fb9023908e19cc8fd865d1a12344468e901f8a324842300c80f0c013b9e3f98ee68143012c0504e67806a399a80bc8372501405602191cc9daf09e48e04ec79072469271ac44b22d92c261438ed6813f013404f49df8d5e277a465c44724f117de46585f6960f20dc8ab49d98082474a4e7c837243927363c79202938309a48f449b58f1e47c24d7c50323ad26b641c915a9357206c4ec49a988064a7a472c7d711c9234641b88d0934f1aa4584496b8eea25aa4d2c7751d8d268e13e8b06933b0c7c71a499b9036187a1b0c16706c126463c4920492ff1e04911497181da46fa35dc6a70d75046601b81188dc31aa4370421b8072086a10ec0390439086601c8218897f00ec25f44bd807612f2260c03b098102ce01a80b2815f00d405740b1806a02c205ac035016904e60238138823b00dc08e40c9808a0322122c0490489091e024824684870124121424b8092092a08fc037023d09260248248823700dc08d44e38096138a272c04b09c9138602584e089cf012c27346e38d521b8a4b3c9b512cd24464e0891092c727044b840139322004a48cc991123122de4c888b6910326444404939932225fa492c9911271248e4c88924922f26a448b488f9352223a486c9a9124523a648688e891bf243446f48c9921a2322452c90d1149250e4b189429263258c49848a392c6228a4ccc99b2499128e4cd84a292d3266c4cc4877935621da46cc9ab11b124fe4d5893e923b26ac4b44905920a24724c1c9051305254e48289529277241449d4981920a273a494c905125125864b08980917f258445f48b992c222e24c7c961139921864d78860922b26bc48a4901935e240242fc9ad10bd22ee4d688ba8f8f269c3e3498d934a1f1a4c4c9a30f8d24464ce87c68e73263c39c490f931a1ce243cc9890e71128e48884a290ef243c251406990f201a2438c87700d121be438806890c721bc034401390c6004a432c86500252186430801291ff23fc48690119396214a803c7850d52486a802c687089e05dc1ed87c507ba1cdc3e0873110a6255e4e189b512ae18f235ec6a70d791b0635386c08d7f1a9c35f46c38d4e1b0a2cac7750b2917363fe85cc92ab1ac44aa48f58b2223d2439c77310e53ffe3c09246919f1dcc46740bb906a02ea1f5c83907d53f7641a92649fb7013c8ed4fd784e247927d2c26f23d53e7641a915e9f2320d491f4f818d5e48ba7bac03f23d9188602786209edf20d48c14f63906e477a7a8c83923b93d1613791d084a70144129425580a20952279c05309e5095e0288256845f01041174649906e1922323c8370c8d0fbe41c83ee8c9b20dc3264645906e1912325c8370c95198e41b8662909720d4425420b8d6a082a37cc6b10df105160278144828f013c0a3414b809e052a0a4c04f0291032e02680ca818300f4060412d807e04b20a1c04f02851b5635786d48db31abc36c46f78d621bda37ac6b10de91bce35886f2845b01041164235808208d2118c041046108ce020823289a7010c26944d18086134226bc04309ad135602184d489b3010c26c43e790720f9a1f4c83907d10fb641c83ec8daf1abc36b46db8d5e1b6a427c835109d213641a884c909320d44244847906a211a79ac83724b50bb63b782ec9e6320dc9344f2180a248b278dc04323913c267598d289daf0ff40bb91a722c93ace42b8cfd03ee3aca75cc4570d122902759c49d093e103c232485f90be004a741c6fb1061028627c9292813f032c04f80a10ead37ae6f58e8318d60b846024e8385c60b9c5e54deb9b36326416e8c30895715fc2be84ab09e512b627986b3095a1f9a64bc74f05260a443f385bd8b7a16fc0184b538e9e2d4a5b6c15b25152d4e3a680a7242d2b3687e911506ce4182557c1b90366025c06048e18f9a1f54414460186121fcc10b833d11be235c48689c11396269c47088530f8e18041b74aab8ff21c5c4144a958ece085c1524a8190361e4c358870f24d5293e029861a94831e34514c80d10a5277e35a874f04620b0a2cac2f50b29276e406880f1bd523361de88cc93b30ef409f8396937f206c472861c9343206c4c5c7fb105925de3c7878b192d20ce0c482c4906320c43e488329213059c41648f58f26147c2be48d18ff616d43f348cd87760222465c04f00a20e6a463d091209e073c7e948738f2616443d845cb8ff620a22cac7931d6514ce3c9871f0b2a1eb21f2c3c306ad0b7e8b1896484a3233401f80411196094216ac6a90f1a205476b425181760b5446683e516a609445138a650512113416f89b1138223d44ec42df80860bb453f87eb0ec62abc42282df14e9094605d887305aa23341f28b5300860bb43f785330ed609445248ad1089a27ac47a89c1136229044228b4f05bf193c550425185aa02ec46683e516a621cc299876b0fde01ac00c8079042e0b7c1b1830904a2234451684491022231c2e5839d067923462298285133e085c3b587ef008243741208ad524da23d45b691a885bf02ec16a88cd07ca2d4c4398533042e) (ReplayFast.packedGroup 6 0xc6c26185f4a3ff07d435251f78e2620a28eec1290371476e26985eca39b09d48f5519182d60f32811c7f120453f6e0838fda97cb07dc35140ab8156164c5f2869b0cee164c3518d2910ae07dc67e5185810a206c8abc4e921b1453e25e890500d145163bb87ff108d43be2868828a0471d643be86bb09763422692c09f0af52f96692880d0f161a04055868d0d1e347468b8be51a521fdc8e488691392214c22191a119f92f963478d170d1a34742c9880d0f161a0442b8cfd17ca408c3279170a04745b4354878b101a16b41e18c9d0fde2ad467891dd1dee0c1c8ed89c323ca4884245847d02e20fa27cad13f22ae21a414189c907ce10bc42944cb8ef2132c8c64be58d1e345c3468d1d0b261a04418871b0a2234845f28d110ff6262c3eb85ed0d2a19b48fb8d091386488489f4be5901a1e2c8b687eb0ec620c437d85ad101a1e2c35490ef0fa21ff47ca8c9d0d7a1aec55a8217041a12ec6788be520463422877c7eb0ec620c437d85ad101a1e2c354882d0fb23e5435e86bb041a12ec1ac8d09193a2ad410b8cf117ca408e146878107ce0b04217848d23ca214a7cac96522c6476a55ac44f0616214c380d2a113851bfe434898c8ce712ec87742d3813a032a055c2d3015512ae2c7866d0d350b4e255902305a6206c3438d1d0b76461430e81070ccf059c0a140aba0460b4c6928ab715622ad455991cd1a2e481469488350fee19cc68e85290cb2416432e8667139e34443f287d70b82170c32488471a1212b4268814b0e761ddc3bf85770b0234848df8be50b32027425d842503160304018914f20fa451467e90cd1f2a07f438086ff09be07ac055902c8ce7481469487f70f16204c3398cfd08864642339cab71566488c8d291db0ce634444e191ff1a11481655b8ab310ae33f48cf92230b32476c35091e52409473681182d31a4a2adc559881b0f16473467e9247a33e488c91fc5990d45488e0fd919ea37f0a043915189851a0fb2811c6811a4a1a3c68b8813244633f43c58857088634a442987f713864884811877d1a121a3468e85ad237e14648c48634a45f09f41e6522d90e222fc12152278f921f5c33885f0a4473494169868f1a2e1a0455b8ab3233e07ec34685991a3a476c91191e59386488489f8d090d4a19b48f28d10a447468469451a58cde469290ec85308ae31328e6cd25101a215c2218d2910a61fdc4e1882924420a048e68722a2db0fc4905916ca43747c431c520b889e23fc80251e9842e3b9a169c2d323d242b425551ed8eca3c22877c65121de407a339c58f0ce61a828f4c2d323da42b468b80831a4a20c439191e91a52215c67e81f90d461a7c2c78d092416270c910913f240948461158358a41707e48fb8d16a40b197c68e5203938647fe910901ea3af0fc420891d6a3db1a0416980831a4a42b468b88310e461a3468e91e91a52215c8f68cfd1a2207e48fb89c3244244fc684858f0cda1a928fbc78b1026214c217844f22da12628f8d1f7108947a68f491cca3db215c67e81f923ca47a643489c923b5479e3b58844a3cb407c684858f23bf19d435251dd938a476e75c8c4ca15b206c0418831215a20b28ebd00519e1474e33684cf0b6620142f651d18b1e147c3bc866d249547363ff87772045472e3bc924aa39346fc0bb8cf10836470633b884aa37f16b431e847d0a32193c684877d108d46c6212884ca353163c28f8576a34b20048af5197884a3dba8c8c5ad10a6270c91090230efa342428c86350c7a462632781771096460e20d8cf0a2e307dc352516d881e33c2330c6610b6a19128b5c30b07c1457e212884aa1db1de440284cf2319199e3be8667108d0b4e16986810d121a1c8768d16a2b71ddc8fd50598a5241628abc7690a32480489f51078efa2122854c77d0cf2211a169c2d31a4a31343c686a9220e34a43fb84571482271c4e184732442163c8118d090e821d643bf8be5050a45a428c8d1d0d1a196432e8d110c8a1f5c85451418efa19fc423510785a63494626878d156e2acc22b880d1482271c4e1847324e248842cc858f011234243b491071a2e44fc68e86591a221fb48a08d2109763a0c35d51418e3a20c289fc5ad0caa442628c8634a20f206c347883121b21bec26d86e0a20b196c322510384fe1c8a87fc7770ffe43ce33b8846a1df176449f89589d67490c8b342d385a63acc340868721db347429485bb0c9a206c30e90e5820e050a759ceb305a5438e3b386bca1b3186c30c85bf0285435e37d86baa18f1a2c2dd86449d67313422b8d251482270c91089c708e6206c4d08d11215234a47598831105a42ce13f90ad8ff21c8a854c7f7204620ac3ac87770efa1bec6908d0920ab1fc4784c4bb0d7515e63b1884485a712ac1698d291a4a31343fb84571482270c91090550e76408a255c6891a2d0bc614483e085a7345c34482f11e12349468b8c4d08ae29044e391f324e23a0c62684570e821cec409878d0dc2136c2bd82d310ae33f2178ce83189a3c2422b8d251482271c9388d170f1a1aa440986e109b647cc55b8ab310ae33f416984ab0d1a3474848808905e215e45f285150ed60a144cc509184fe20c22bcc2f101da2f943b582851332146468486750ab912ae25582ef8e9215e2169c2d9156e2acc06180e705a6022414282ef17c9409625284f29e1340946268d251e12)) (q (ReplayFast.packedGroup 6 0x4572972c459075e102c24c515d863e116498a881d07724ba496a882d093245743fc83f125c94c5e6a68d431abe1da478452e5a5ca211298ac40d1f294c4e1dc8498a6230c84129530f88960a248c0530d876a20b2980c84526021da41858cc8a6170ee44d053098e562112983c317076a0d62982c0d701694c0e0bb83dea6032114395876907be350a97fcc5d07f630fa978c21706794b1e3b492c6a5d31fec1dc882ca5cb1d8c3b58c2aa5c316ac31b52df89761b0a968c22b06bd4b3e23192bca57f10547a852bd882a4af28f2c12b23c944e6188844725a11bfe37f8df9015619c433a8ddd1b824bc480f46ffa5ca1bfc8eb80ab0c9e356422386710cea07dc6e88db50fda1da495f83f108ca44e295fc845136246548b192cf24d944e689c849907f60f0c66c52678482499a94cc5270ead484647487c6a3af1bfc97286711ba21fb405584551022484466c830919161e3c8ce89c525d23c54055881b25be169c30e812f06e609048eb8df4a4232e345c592bf25d146164039210919707dc97046ff8ce2461497280ab0c9e115433a92ff255e1bfc8eb88cb0b563534668817707f64a6297fc1f725fb107c970c3c308ca12628c2c671230945863fd840f063245828c2c40f25ca193c05592fd0cea07dc97085ab25562d5c5ac881b23ae1a8c8c28599233e20b424f90b310614bf620783190ffa0f0c1ad8359033e064c24f83ed04ee1d2c3aa828d05fe039c07a857ca5f7163c28f921d8f2a487291bc7f91f01475e8eb9236a5f31ccc31a52c38fde1dac96152f787de06641f352f5812a00c2979c6751a854b96055868f25ca37e46f692ed25e321a44e4919d0f1e3262977c8190df14bb62d6864f0c6a146433a8dc0a5cb1a3c05592e525d3377c3388dd10fda16a49768cd906124ba44e2919d0f1e322a976d2e3078637d4418878b0df64674975c9c724e20b5464552e990224b9c96f88191be94b9e3c592c1138a4672972c68f0d2a1a4c05586710cea4b92926c7f924994b9632792ab25ca232c97186ffa5562044957915d0dfe4b246a9913f1a8545763f787ed19a1232e46581771a9a350c6b1901f0f164572972c64f25ca4b8697086350a3236943808cc8a5c34b9c18492e0a5cf21a44e4919d0f1e30fa972c40f08aa193c18c92e30ffa0f0c418835b06b2127c37d819304f60fb43a58755051a0bfc073857b09b64b9431a87330a323b246de52e59022256c43492711392269c8ce8c958f1e3252971c81925a94b863f792c8919718dc43489c9233a1cc43c588cb1ac54b7e9608ef71bea1a9c9258df0a5bb206c96a524b8ff2492a96dc76910894b661208c8aa55f0c4495752d78ed247c296ac7fd078620b2969c16302854b464af886924ea27248c092cf8e624672966c177119618dc398915c8e0316ac40883090fea4b243808634a59708ac36a47018e5e1ccc380919ca59320444ac88691dee2724396919ca58f1dac60752c59482486690c82d4a587101442252c18d52205477b52bf881e20e440d87fd07860c6464b835b03260fb295ec31907d14aee31c86370a3216b46d752b9850e0ff493646ff82ee0c4437f52b38622499a958c3fb19b14abe1848cae8dff232c31b87350dfd242e3fe890aa55716b42d58dc8a54f04dc40b9250a53f0c441ed5299a34e0f6a945c1e3114a257a940c8df0f8d49e61398256a49f202409585f0a48f201426951e590120d6a8c4c31906b5420e20c91889ff3420c0e18ff8a2db05940a15143845644163bd86daa0ab1dfc215884ea0470fd414383dc9f2b0a341f34d218a4619a43254d1786321f9a684c28d1ea133f614882930601198e0b68088815702ac811866319fa1a248eb8d1699fb198c8b690230cc602ac6848d1d10ae33f432f924e9a23148c8824d09a2da475c7ca8d168cc702ac81186630d0e1a2468e91e51a2d198e9238d29228234240559023103247dc82a8d1d0cba212c42387410eee198c69084d91a2212ec8d0841b19fa117c2219142a0ab20648fb8ab715664154688866f0d361a7c414882d0b3205b438a8088a0ab20648a08d09203e256c23990551051491e0559023156e2acc42b8cfd103247dc92352738b1e196c3504f8190323e02923d247105948de40c84f1105a0f2c86c521d89e215da8ebc7cf0f92475a8f2c81f23c9415638690550eca34828f2c5bb23af13c430c51c989521342811d0230d021a343478d1d1a2e3e548b6c7f71a513e562d6880f0fd21f4442b8cfd0ffa1fe464e8d210d4e472455a8cf123ae34248b68f94a3af203c2c7921d03ee47928e4c78f1899460e3c080bf0ab9435e3fa8ef68c0f48dc303490d921a24da811c0ab0d02435c694868d0d1e347468b91c912be49d48118d110cde212c1f890052305408e40c8681239221a44e4895b08e6203c8a08d09204633f422188530e4a20a482ac6fb0e1a415469050238d0247244af927512b611cc8eb924d10923484811926b8df620a27c0c70d1f01435e55b8ab310ae33f440c91f721ae20b4911919f0b32481633886a4a1af20643478d170d1a34743408d110fda49346908763240a342489f84bb12b611cc86b8828a40b163c40c91f7156e2acc33a882d24461a927c0c6f30dee1cec7c09204a4d3060c90f52658306103c90f525b928626ea926c81924971c344145205a3d6080436a44c38256) (q (ReplayFast.packedGroup 6 0x241aa11c54f0a1e134aa0cc03f2831508635786b100e601c4391541f8e3e1eb2a0ec7d50f9a144c41450ef8faa1f348774f5d84f208c27a9c7f30d720cf2749cf531eba17fc749541b85020f32a0cc101012e485aa0bc6af0d62505604280830e45504e4af927507b55046215940f8ffe213aa06c18102fa00c24bcc80712f14aa61e68363255204e243ac8750c49502e43888f1138150263148923129d501e3bd918ca80b129426a54039232253aa00c5290af9185e30786170fcd4ffe13982548de31bbc37888289eeb058c7ba53fd840208b2854c80121514fee192829107cd4fe637c91cd0de54fde36d827b23194fd63c082c6a7e703941694b078a46196c32449b38fca26ca149c75505220a4c58353f18b5a18f29f7c6a303f207ec9f5871f27db1ecc24a8830a7d7467c044872110614b5e40d92d70b4a168c8cf882d0f9e158c30c52d78e921d0435187b10f5a07e496b53e984f208d29f3c7910e1e1eb29f2c5f30aaa17c296bc71f25111ed689f865525ad1ece3da873b0f6533ee3b98cfa9fbb1fdc7ee53e382ca05129f0c309102e24429efc02b23d54f760b381489367193429789b2a7b716ec30c53d989e2207c30c4f399c7e3ce295dc81d257519e633c8f9ca7af12c435d52bb90724aea9abc28b051e4d5a7b1c68b1ec54f562948576a7a71a2c68853d1863e0f9a9e7c70b0f221eb24c4c99913114f36239895aa7971aec2a293c9926225b29e3c27b04694f1628884d8a7871f5c2db88290a22134a9e0c3170fcd4c6649788e70a8a4c6415253bf850e0f629dec4cf05d94eee41087e6a773163c92f517f88aa45fa9dbc7d906b14ed63458618a7671b342f953b1863a04841ad53af85920b1410f828f00614eb62da8665249d4eae37e86baa59720741da91d892f31dec96548e985aa09044bc88e906e54ea639093a784a202229d2c58f09a14e8e1678242a743042c08487e6a73f174c07c811ca73b4bbc39145618ac21d042ac539b864a0a441f6489382320e9c4788892a6eb13dc250811b26ea12f29ccc6df04894e5e49b8586a72b035c01a8157023e224444092572727000c0585391806a036c431538f8d8a1544269538d81ae00d402380f927174d74437538988ee07b29c3c34f02594e1610a84c08aff201c36d42ef85de15fa9b6d36d11614e0e25e890511094e062898087010a0f349bfc7fd10514c9e0419326a6fb4dd408d5091860609f484846618a4619829bdc7c90fae17c29bcc73b0e9215729bbc67b0be14dd64828894a6e70c5c9a843999006213a1c8c3990fb20e429b8c15b01f217fc09c536fa4e226229b6c8bb04894d1e0719346a6d71b3426a5369821a1f9a9b3c0f902350d5613d802b02060d549b1c6cb0461220e030806709ea4d8a10cc06500c2019c10c88b91126220c9b2c119001202ba9b1c4d509a21adc298821b116a21fc05a5361870a0de43f3532ba656046a9afc0fb02354d76446811aa6b7087412388bb11614d6645c8892a6af0c7401840c9811603229aac27704614d4e13c822ea6a320741c9525d808649729a7c50301be4a4a9a6ccc1180a0fe469c534b99620fd45ee534987fe0fcc5fb5347812a03029a2c67523054d0e2dd861ca17316b42d48dd292ab0dfc1bd89549f8f034c06890b88b13037c06a8fc68b0b16140308588a6833d3c77786df1ebd4cfe2e8811aa67b0df40a450258a12409299dc1ff04312f3e15b822e979b039c17d49a9979e26a41fb840117991bfe32f86fea31720e418f918a861b16a4488420f861a083c1a051d782ca052237fc6ff23ae19dc6fc51d78dfe475c99cc8571b19475e37f8677081e37e48eb932d08b2063498953378f2a1d5a99ac45726671e3c4295331839e3f32997c74307d94c8621d9320a5b71fb496d532d863e11641f451e78fda479a96fc76525bd4cae4408890a6530c2c1f983daa64f01f418146ff8cee1bfa992c5190a914aa69548628a64304dc40b931ea61b1fdc414530199ce4bb640e930c8dff4c8497693210dfe110c43489c919321e3c429880f26014c8e0838144a643215c37f531f873e0c241b7531d876a457298dc28d08320f9a37fc6770dfd4aee18f87e68dff1bfc6cd931b1a6e4aec4af913924ea02ac80283fb103a32fc986c7fd26194c6e33886ff1b36193c6bf87ed0b5619d46b98769203e256c4ac886908e624fc4dd884526361fe43fe8d93197e12ec2ee83390d854c6e6bf87ed10d226ec42283f113921a3c6c2880f263a02ac98d919ca63b0c7c40e882d076a32fc9618c03051a0f9c217885326371e3c6345319841a12c436d46ff8cee1bfa211c77f084621228f7c78f23dd4c5e18f845907cd4bce3ca881f09e21bca420c2170fe61af237fc8410dfe4aee327868f25e616b49558d530cda05dc95d52f38c9e18dc31a81770a324bca976d2ed26031a3c6f646ff8c5e1bfc22c831f0c9e1a3c207867507d205c495d50e388b23c261dc840f0931210687188691376257c93a895912b611cc31786ff0d1e193c40e83b925d24b54416883125561fa43fc86fb0cea21046b38ded19ce37f4407830b0d4e3bda420d31702ee4c0442083fb19a233247848cdea5cb0fec4f5515d862e473a871c62f0dfe0c7c22c931510d226ec4ad84730d2a4b948ae8c3119ce20741dc882d10621fa43fc86fb1bfa085c871515d8c9e) (ReplayFast.packedGroup 6 0x40c194831d280e095480d835106be4dac88c8923223d0d46081834f04b200ac1a890e704b652ca12ad40702060c741a7825900563bcc77a810506a652243f390fd0dda0952491c5ff00ce018c9cf85d324b108f61a78ed682070d3c12c802b124650c4314911b069e0ab4830806704b200ac0168ef31dea447c2ff92a90d6e3e0412a90fd04b6439c9b591190942040c80d85d30982244c48f889709ca08f49b84103904a040a9c2d4030c493e061a78f80a5530ab48308259005600b47798ef50462439c12d90fd04aa1b74376810320364aa425080670bfe1394490888d122a4e12a18c34f0056209c76bc259124518a612c834f005618a449146c9a8622252314c34f055a4184033806304b2005c015802d1de63bd4412850d104e5134081911f21fa406c12d90e726d644642e994a10e1a3b5ca3f8329273e22544a986c90c5152861569061004a007c00b802b005a3bcc77a84f30b7a18743f38575021a52847f0544d8dde0952a03c34f04b200ac491d12504c252ca44ec1bb21291b261569061005a3bcc77a85f90bfa4d7489186eb0aea1f9c7f0810f29410d3e012801f002e00ac0168ef31dea0c8c1a790e704b6099c87e912507061b24377935d0b7a209c3f3489b8d1e1872364d11b06c60ab4830806700c603dc88f85ff027222744a986c90b8e1892364c0f7055a41841b180630bfe04e444d8923069e439c12d90fd06f6445c1c18267224a0c8c033825900561b2488c84a109ca1b74129538580ce018c9cf85d327091b261569061005a3bcc77a851109aa1b24a2652a9a2320e3628884d4869f0d8c156906100c603dc016838d10420e0c1bf882321fa445c1309125223e4d7488d85ff02722264446891525520ca41a7901b273e047488c85c726d54aa6156906100ce096401582310d6e1b3488c84a10982174c954901aa6bb1434279438d864609640158ef31dea0e349ae83450fce1fe411852a982024aa29aed12504c243f41bd9117055a4d7483046cb845a501c118438d86460ab4830825900563bcc77a83b504620e34365944d8fce4d7608792a983a2425243ec1cf076f448c2ba8fe0871b3bcc77a835520360c8c156906104b200ac11886cb0d9a1f9c88c85bf021e42541c683b702da06ec85a43b7855a4184033806304b203dc016870d0e36447c27985d3223617fc954438d876e46cc1c690b4855b09647798ef5055a21f488a8381070a43f4130825b224a52b4873487d855a52bc7798ef504be099413690fd21ce44941c794b0855b042c12c94b5222a059ca2683cd223e4d7488c94b910fa07cc12c801f00563bcc77a948724ba1424892826704c2439c87e823104aa1b4415654bb803e005c28792a290fb119c033806300be42d443e81eca97352d488a8167296f17e40a4535da23e03fc80d806700c6174c31680ff2036447c2e9806301ee4d744a554b584b200ac12f94b3a3d643f2a58d471274152be07f944d0212473aa26d4b1224a513412c8ef31dea52bc1c0882121fa52b412d90e6a95f059ca26810b1de63bd4a5990fd04b652bc87354b384b24f7aa58d44d02163bcc77a826704c209b487390fd222a0e040b394af868a207c0a4544d84b200aca57912504c209b487e944d222952be7798ef5295e1ff49d054af81fe04243e4882506b552b6085802b27420d149b154ab84aa43f2a54c1c3037a41840839094a94f171c2e984d122315296252850909a1528e0728fe1030e52860e79094a93b067ca4e9120a93f036c29f80b0a93b066c0c38f85212a036c2a0949b811a02c2a4cc2810111525e2da864aa92b09cc1e65493a74205121c6c1bb037e418499e9116870f0e1c1c687e6a92315bc7f0548f81fe05121bac37f06ea1f9aa46c27b2385522e0ee8fe0a913097c12d9115069e439aa43c017003e0222a42c015003a02221a2c351068a1f9a9b2cb9926c9520e2a180b0894f129c2694973a54225cc91a548190362064279547f868a08c21a3c12d068e0d4c3f3547d8f2a1bd29d2c4a52749026e0ab935e8133026404d8756a4ab00dc0f688a91156223471f800502350eb63169255075951ee36684d2a6d714449b553fd84de4ff29c5c037271551e601b815b0a064e2a17ac77505e951de400884a88670fcc21989eaa8eb12a426b54738ede2352156cf81103220ac3f383770ded0a8e151872b055951c636591e2a8df00bc01584d5010a04b2a36c0fb02b651ae2e894698236496692c8624a8cf18340858144a8cb096c0ff821ca8c716cc76140019246495c00084e0a33703d48cd5461807613fc92b545f90061ffc118545d8efe1f34a2dc42b1091259e35e896712e5516604e9216a8871d3ca215457876a3d72723c0d11c8d510e163944305895156729815b1d89514e0889216a8a30ce499d544f82be055c735544d87020952071c0e3289702540655449808200f4163544781ae511604680aea8871abc35a9354a88303840698e46a87f0ce4667543d81ae037c7115365911a4d92a1dc34f1eb950e63d591bea86f39a42ff8e50a86b03ec5b654338f2e46faa18c9530c593d7635786b51eb950be35c8ebca85b012c0238e86874b1f543f083a50c3d50ae2eb8ccea8531cdc31d54278d5e1ad413d8230a84b3af42e98ec485eb0bd43d84f1b8d5e1acc26a90a91e35241e4b088708873205421c82d50482))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c0099125223e141c150901b020603dc00f80172716046c02580450006001c448911b1fc2220448c80e50112142488c949f26c612f2050c34f02f2041c84a8013224a447c28382a1203642d41aa911d014218a488c40a1820e4254283810301ee0edc01b81030c4e142488d879b0141189e2e89121020e4254283802d294e0b242988f850a2f023405888851276161a1aac179020e06bc80d8179020e0d3c0099125223e141c150810301ee145c88c85d32716012c02283552235145e016850f0aa606cc33884d0869f05e488f901b005a145c2e985d1223244841a790b501be035c88e8f850a1e0b221a7c1652976068c1a745178026449488f850705420d9680d80f70d92046a1a7c34f1f0905e60099125223e141c150901b020603dc830804702f244642e9938b06ca17f42ff91230c16446a1b2c50728d105e683080470026449488f85070542406c01b810306ca05e485a86c50c4e145a362c5070e120d9402386c48e130d9402380370206143c88e80df0ba91b162e891210a0e00dc081802d05923e1406b85d5a4ae17264a7862a86cb011c01b810301ee00b42fe85ff2246446c284860b0ace38fc9c5911d126e529c298858682f3004c892911f0a0e0a8480d80f702f23e140d1946b224105e60bc911b0a1241840238013224a447c28382a1203600dc08180f7005a0d9488a816d290e0334072886f27163f845cc86c486cb446c2848507006e040c07b802d1de251a42e385d50b92529c26a86b706ca174488e83698a9e44821b2c04701b64e44438889712c204e4382870906ca0d9c1b4878512e505e683080470026449488f85070542406c08180f7005a05e49b88899112e223408d85d12242068c7c29391223a143c2a794a682f300ac009912506c61bac830911f0a0e0a8480d80f710ee43f4566817906d646cc1e683290232222c48f84e690ef0d8c9ef46eb8dba1b7ca5546c5a94e022c29880b08c4f037c43a460b8ace15d488e80d51fc116be08381ae8a2f44740e394a9068b524489142ad811a527a150d2a92035004e80d92a9002505e60b2816d159904161698fe08027004c80d802d020a171c88f85d30ba2446489085110aaa1342082d11f01ee406c08d889512a6004c016810522321444316862709f6140c2fc911b223a4d742a9870d09a5041680d80f7023622544a991b48027406c07b802d1f0a3e04009911f02b6046c44a89530ff61fe41c691b52231004e80d92a91f0a004c06680cf1fc2009406540139f0a3e0407b901b02362244440888b113e225c1a2810521ce00dc0818025003e005c015802d1de23bcc77a938b09ea0ab4298911f28f213fc27d911d2232446c26884d3060217c4362864f0c164e843f39061021a0c8c84a944d011a43f405781ff05420a5c00985170a8a4c6449688fb10ee16bc2d8813924da05e2305cef31dea1f6437584f30c2e182c2b590612916448a25bc53109ea1adc25b84d322310ab61a280f70236224444080b10016023404590951fc2041c830911f01ee040c08d9479055a44742b5911a9f030d1480d8037020600b42e3911f02b6174c2e891192242144426885310a9e447406d85030ddb38fc9cb4345808e3e0483042c98ba6529c2aa9118855b13ec15642bf857e1d0c1644105a036041401685c726d644642e9911e820b406c1a2906125523e0437690b502ca041408180f7003e005c92c938b2232033404491c30a26446c88e937501b64d8e29e8f8503464482954c15b223d3e06015802d009601247c0911b21fa050428686ef09e549661a290610dda42d40b281052036040c07b801f1de63bd41a9925d2236033476bc04b27151bb6082834520c2042c80d8103005600b437691190a224dac366947b0b8e08c4298832910124e549f28f848ddb406c1a2906102ae041408180f7004a007c00b802b0dda3b5c88e8513011204ec88f85d31f024e2c068901581963f827c0c04b0092446ca2690fc9daf04141a29061020e425480d911f0c53037c0ab810301ee18a2376d01b068a4184083909502ae041408180f7019a447c314c5d3076f4e2c025804503820edc88d41059de63bd4082911b06a61bb488c43459de63bd41a2911b06a6446431486ed89fe447a314cef51de60d1488d83532232406c0978017223e174c31486ed2386248e0f8816e8ddb174c0a78047020603dc066938a8c53053c023810301ee4e2c00b80cd238605b485a80df01a244741aac56b1fc10d4e2868025003e005c015802d26d61b341808231063a202480a8351904a1f9a1a2d01b029e011c01b810301ee009400f8017005600b4082911f068a4464288936b0d9a51ec2e3830104620ca4404811d0be24f94448854f1f0a495c1a7c0db22390d162ff814f005612842e982ad273e0ca411886b7098208f448942ad8bfe222c11ec91f09c1041627d911e8207040c88a826d224a0994873825f21fa09647798ef5055a04141aa87c904790ab6081911504be43f412c802b04a6040c88a826521ce09b4892802b04b20ab43868230855b040c18e91ce847b00ac8f5825306464eea081c02b047a007c00b802b004a040c180834f04b23bcc77a812320360ab488d944d21fa096c8738351104a0d121a8c23126c64eca156c2ad20c2447c2ff911f0206171c033806304ab03dca344103855a418401686292236) (ReplayFast.packedGroup 6 0x4cf273fc75d258d37163469058934f20344d3499d903a26724b8c27d12e1345e28494048e7f201c8a146798efa19e205dc73f01752b361008fa48d9f01047a2431d863a1b3a48cc52124f605ec1f6489f8cfe50420c0c15b28d105f605f86af0a46405c2af875702fa0604262927e913b10ac4264897a4ee0f7a442d19310a5220e38b87f907ad220641086f88ac74a84471836c8aa3140c07088628a9b178c2f587e689c317eca0485fb09c112f60ff821a84631fe436a42198d9a08c2104c0fb02b64cfa003c03b122e38fc00384bc8407039c169406580ca41ac27f9070824b0cd408f410588fe07b2032c06520da13ec838406589ea129410180650b8e13442a9854f1eee41cc092903b020a40042e89070824b0494101406584060194092903a82f303bc0bc41258ace15ac83a81d71f55029613f919a80cb080c2528053008613d473f8e7d112e3ddc0329001020241c428390770ad24e3c08294a50bc6049401880a3814a028c3ab4125894a13d426994a5100a080c838850720ee4e3c2b48e7f1cfa15443f382090ac61d5a082c4f5094a080c73e8e7f024a41c42839077271e15a4080905700a6010c2a68757014600c40fe82090516222c830829b020a17ac2f194810fcd041625281251106415a032c885112e044c0828f770406049482b84a500a6010c27a8e7f1cfa15a4032938f0eae028c01881fd051622042a7888b20c20a6c10c833520ca2274140925d02da06e2445c0f504fe1eac17f4881820a39fc27a84a5040615a473e938f0eae010c02980a300620a4410494a509a620142a887e70b6a06122a8c4f5290104162b1820280cb12941018569112e3ddc0218e7f1cfa00ac082853100ca15342a8875680cb014c032888b112222040b4856b1f55041625284f51cfe39f4a5284d3100a520408248978406062482385670ad61b9e83a81cb1f551b3e18d803086a7147c2ae4125824a080e44b906e824b049427a93a4824b080c27a84a50d9e39fc73e889f0ac6133c2c8888504f604943914203894a13d4a3d8884824b1294029804304f61b9c3ab8203006208c40928352913f13d4252889f0d9f154436784d2913f39fc73e85690ace15ac2b1875720ea3eac05181d72075227607981b8912f140c838488ba6be046c81d80f7014600c2442d0710a0e41da43ec7930a3e1dcc3ab487782ca4a8a3c2c4fd0b9e14f4384d38509791bae41c8d16873319fc1cc46c9a106471c362c17f02f6485a314c0e7013d189e3fb91408c17206c47286188ab31dc48fd45178d521e1491544b78f9e213a1dbc777281d0da68bf88a5139646721b2c70f10610d5618f845926290d3e2ac855d0ef250121a2c6b30d5e1352164c75b27550a863eb87cf105104360a7936681d7059c1be81428027004c88f40a18f2a4fe2009c0a120c203fc80d8107212a004c043802d01d604341a794a70ba24474298912105923e1406d8516821b0284830810d01fe0d92081c6b91b8903ae07591250a0e447a075c02d01424184075911d00c2043407f901b020e4254009807f020603dc012827504f60a0487e90e7222a0cd488f834f023a224444088b72676519414a84b7293613fc7c2911902f3154c060410d8142418407f82a081430434050911e821f51f42794105821e4da2050c0a1008e040c2ff85fd2236448c30585750ace3f8488e850302f24254080901b006e38fc43f94a9020a42d212ac54102d3022c0b44179814217f489185ff223615d40e78fe0814302841a28179222a447c0aa80a1069e004c14091250a0e09520bcc0a102f20d1680d8101212a073c0e9834482f3447c0aa80a101ee0d3c08d888b112e05e21a7c013010e00b42e985d1294e0da488c4179873a447c0aa812f0026021c07b802d02722b3413a91250a0e51a42e894a70cea44820b4c0cf0161028688e80a1021b055488f40a18142406c080816921290286009807f004a028406a9014814305a484a810f021a02820b4c01300fe00940e790148143044c01b8047025e040c08880eb1c7e24dc0504105831a44840c48f850a82022c05840a1814242d42c38189031a3e142a091208143004c03f81bb212a52a408240138026028485a80ff20c2040444e40eb8a06447a050c01302d20284a4380ff29464182050d11f002603fc8308101212a028488d81d310f9028600980ff20c2055427a80a1223a03dc01585ff02f24464288912501d6247c44b813906c61bac273417981fe41842ff84f5094208f4075c87b29390286009816901fe418400f801701e652ec88f80892232055427a85130a16449488d85ff094203ac48980a10b9e067c89040eb802603fc83080f70056247c44b84e502720d8c37540a1802600ac26086b70d72439c09082308027040c07b801f002e406c00991250542447c2838179069e02840b280eb223a03cca5d80892232142c2e98ed7223503ae0bc80a102ca447c80d83550ba64464075804b008a446c7f0850901ca521a075d01b02f2041c84a80a1223e0d541a78013224a141c1508037020600b44378b99076e020407594a71f0a14c4a4d43b7a03603dc0128179020e4254050911f06aa174489082a1002644942838103069e00dc92b889102320ca44378b990056068c7c2808d015e0a5411690e7066a44541db81d520290ede88b91b306c10d560bc80a102ca)) (q (ReplayFast.packedGroup 6 0x12ec9c252fb8d1e4bea292c0b90a4a1572403c7790a42201c018547982c6051a403c4c50aad15fe3b788070afd50a614491fca5730a1417082a68c770c440bb93670c7650a22d0c2f3248a1d2c2d051fd8f5e0f628bec3fd25721ebe8fe88448b431dd417987af2476144c21080bf0b420f044b5917d093d05f6a3c817c8b87052c31085c2a98f09f48ea54c580fa0bfa900c76d24010f061e083bf251202242d087b0a987090447c8f1506d953064e28852a93b1094a4e52f9936e26c477b924325f152fe9d0814aa61345cc433930907b150a6a1483e0a97b1cdc3998ed523014d9e223831102ee4d9aa5dc2f310e552e63678396a96b1d6c17088412967398c54a46f390421bcaa58c30b068152be2188340a95b113c87e54ab889e52ac87e872d1da952ae22786890e6a270c42954a98d0e480c99a54a78efe2132a51cef712b218d2a50c803109552763b8884ca92346544b2548f862e0ebc1c9548b900610a4425547f842e2a92a26c3fd289a479a8b2c1770ca6459447e927510d226f4a3f548988425206179849aa8ff21143948782a8f71dd416254798e964912a35c41f075e1262a34c183265b103c996540b84d2502a449c0fb11254f3e9e789b6a60746549815465836606e404b8184a8a3060c841506b8cd641aaa24c7550a5a14bca248030a89b47f4943457f9a4215faa21d163118550c6020803f06bd50468ca90fc814313c440f80a0a4531aa43c6824124514a8e0b892a2a71f10d49c7540fa4424be239ad1730e69501e1378252a80b143430d43998efa0e62a01c7cd109145660c191588e6b1cd495053f98ee616441a950c99fe241e40e190c8a7ef109c18c828d0d9225fc10f8918a4f705dc95143b3862e049c1d9835a9a43010c02086da8aff49ec2bf409f81ca027a339c5ab0ce5170e2e18d20a7eb148c2ae53458a464d1289cc4192271325e4118c968b7b014c2de8617022124de4478936a7bf118c98d533d8aba4cf42af53db8e9a1f9a9d9c3110fda4eca379c7950de546162139184a7a71c3497953d1863a1f9a9e7c7ed277f16a49aa47358e6a1f0c1ec46498a5219229d9c5a927654d0e40d9342a4d3194c97047838ca649a2363c6c70f05175627f85d4a777206437953b7817e0bf29d9c81723314eae02880530df126461208990a753106489153a58402094a9cfc41522454e6632f81831ec54e5e01d80350a95245e01b803b0bb912fe49b8917097d4d563549354a72b05c49c8c5290d1a19229c7c177254649dc994538d92862372983c7fd260d4e1e9e49324a70b17644a1898ca6eb1a2c9ed53258ca24c92116c02f098a08b29b9c17107bd225e44b92a28c7723e431d87331ded4d564098ef6a4130b4490486e29f3319d405f8f9926a91e262d5878905121d7c95192010f7a1f0c9b35369820204b29b3c95912be3bdc93a873507c14a8e32892a2a6c7056c2ea4f99884e07c40938f98a403194428c9200a6ab1e043a5937927ea5124112859ea69f1d043aa82c6869f1584284834e857f010401e82bea677061408081b88dab02f405c80ca8aff15fc99d86d4a67f12a499d533d8b36135299dc51109a14c663af875b1b754c562c78352a5d300b40c252d1900e4b42308c7730c2149fe328927e8ac71aa42b152cd810601f417d52c781da0302900d2012545435613e82fa9fa341340ee8fd0a0173f2c82381dd21893ff608380ea9fdf3f4c82781dd21a91b9e37381c703863fba7ccc675017e06e2684cffd201607747cc49b388263422149c29313660fb2954c6a9102a158e1208562a4ff1fc425d927f254716ac28c863aa52b10c41a1527fa79a1b0a861c70d0deb206437a4fed9fda430c0e19072a4f7088c018512b88c60fa2894c7f90e1a48dc36a86d90a1212943bc84d0a03b44ac80e85d1225134963a5874f0eaa3492939c27f060949a62d5863a895f12bc2e252598ec20aa292ac5ab254108b636d93f7045948ee17987750f61486e3e493b6a417059c0a251f78df60b643d946478cbe1704a0686470c92170c2978030a38f093c10545c18b8214b432251ad8632420a2cfc59f235946ce8d987e50c8946ce32486450f9e17041ac821f2819466e3c9868d0af945fe3ba828d0581450e3b8877f183145061ff82dd050a2a5289cc28d27a144962c7851f2689448e32f9268a2431dd4294923aa23f16ec9e9511d8f024fd49aa82c4a237146432a921a939f21343a089ce92cf1d6c37e8967222944662d19294a22b1bf416a50fd86160fe49df46018d4e1802816c047205925ce3548972a1cf055c92a43ad82c20eb285ac71f2751397e3548e5e9d931aa4764470989fe1c221a3c16b068d000602580009127056444950ad82be4d3a64bc839192d12b602984ac86d31a241b450958d1245fa83bc151271923a640a88e8a0e31a1c966506f8d0e482a339c7f10ce541b604290ac93bf1cf44ef49d984de2762835c771113904960ac812490ef013c43b506184b6514282cc26127311bfe34086fea03720648fb50178d0e44e280ac68d24e5400640e92e889471aac25149af81c226ba44fc779113d086613d82189fc3144c9c7439988520e627e3c27928fd3e960b1948e9f0b1444a3d4f818e7a510a7bbc16b270d3d161da93729deb1dbc9e740c9819e03225e7c277179d3bce06a8fc68b1303842c44ed782ce) (q (ReplayFast.packedGroup 6 0x1d042b287aca91b1c3c9dd4e8b8ed63a2a08ec0412919003608e800d043949be142926eaae75464ab955798d122dca817c5fb205d55de2c78560aaeb197c9c855738cbe45ec3448d52aae3215c69b518b8ff6462a178c44f266a45d4178556f8a3618f2468c81d11a155b65778af301114b4e07f92d290db147c2a984a50af510ce219886d228155ae347858f0d3555a62078f90aacf1bfc35255658a3e163c2bd4e4d8f1a393247ec80f11f9555eaab89c6a76711249d952b3888e4acaab1c1bd1fe5558633a855ea51f1a0c2d688fd29f20f844e1928eaabf54f44e3555d8a1613caa61c30b0fde47f29edc80f0d12214a9e8c7fd106e1d3429793d08c9b20dc9ed864c849f093c44050d7902a530a2a5c5ab21ad0f7614483dc8a8f152c3948546aab711cc4204e4d888a25d41208e4d05a1419613d822e9fcf3f9c0e19064aab3490c8b186390c6e1cbc3df8852aaaf11cc96f5555812e00c2aa9c78f0882214aaa8c7c50f7e113447f82f0aa9f1ff4020803f06b955362d681770c79552e2ab81ad0ab555263aa85568cd31bec67d45238a461dcc2ce8668a18f197c863554787e20fa2aa2c44308aa33e2aa1c6870d12370aaa0c7930aed54fe15580d9054954e62269538aa7b11cc8f6553ba33a4cd4627553789121eca9dac7cf0f924ed28b4c41f22d1466e294919aa2d307dc6b2916909352196a9b8864aa730a248f7553791e20e9aa9ac2f3075e35921eec44b07b954be14183e6aa17193434a864aa2d30ebc23242978e6e0a5a745c28522d11766a8585d891eb16748ef46d58b22147c3c988f50aee1b5468b8e8aaa4f20444295523901e47baa69c5ab097619442ee46698cd2155a483c5190ca216ac3b284bb0d4e54b480f867312b62564239892f133224fc8f685490a8a1e2c2ee82670a0a036c0ad8906a70f12ec9c392de9dab0c4476a926ca997160c32f81f70d41453632b84bb229951ce342913ea8d7195c8f692b710894fde294864c9ac71e046b1521f8f521d5a7ccd21f0d2a0a4a6b2c41f29a5358e7cc93f68bbf00dc01d85de9abb107c6a5c1f70931350632f91789a6b1dcc3ba8c0c910b1a0c442847c995b07dca354c5b8d1a344224bc41f03ee125a5f9d52f1aca549c465c8cb1aba2b5e38b947295ab206c55548cb9196165c56a48cbaa5e359442b8d350ec6358c32795231a961fb46a08c5b108a232c1f88bf305e632b256ad52f1aca215c69a8ad515ae1a049f74cad95ae2b546b1952f1aca215c69a8cad093633be24f83b908c932b634a869927dd316e6a08cef1022316a465d52f1aca215c69a8d630c9e548c6a587ed108a4b0c1f888cb19593506a978d6510ae34d43b18d630c9e548c6a587ed07722074a9a869510624b5437d8cad1a8224744db884525860fc4a654d41aa5e359442b8d352a46352c42091ed17e652ec6a05535aa5e359442b8d3515aa2b5c2cb93ee98b7316ca92c9b122c64cd26b1d52f1aca54940fb952f1aca21546b195338b2e1a92a98c7170f6554be8d086771a6a2164a8d8d62852f0a5c2a44907920e1c1aa96d01f279a4b7aa3dc2f328f554ae2f6819f0be554a60788304aa4719c4a918d6515aa2b5c42b88551a6a358c0fb87fb0d4a168c2d2919f27d6239409485f0a933144ca4c552790aa358aa92c8571a69548e2ac8d63234a216469a55218fee43ca76dc3b91db5532ea658bf2aa3f0c243fa92a0aa3b05240a1881b2741546e3b888478fee211aa8cc65f2a31542e2e9950aa2b316442ab44e189f613824d6c9ad0cd64562a8cc1832721202620a812b1012462274cce99288d4d5e2148f90898f109c095873f2a324b442639356aa1b14644cc536d8cfa0eda9a1c25b26d908b63bc822c8c2320dc308519b8b2e466a96fc7f125bd4c6634593429d171dcc74551ed8fe247b28e3c75d26313f1e19091c690831d9c4204205840a3f1a4d6c66b0836060c1f687d12a1a26b2261c7d1098554663bd842702561cfc11582c725a2131c05b831c930f1d9c4208217130d3e7633e842b0efe3e72a61c311298625d2a8bc6572765545632986571b6922763bf889c8e4f16ac32992f9108a1c9c3948ef712b2459aa89c5ab0ca618eaa88d21106dd543e3b5917ca93b09dc24f48038852200a690c67729391c2e3bb8d208b43107c2d0417d857e20dc334817c8daf1c2c36b550d8e82213a8d8c6772361542e2a285830d4518ee223863a92eb0c444ba43d985120f62a84c4a509a553e68b9922129f1223e447810c92f325e46f955078f2615ea9ebc6fb27ad4a663c99298aa0b1d8c361550384020862a7ec6a70eca53f2a80c5290d1a1932a7fc7490abd53f63c78289133153ee1438761133153e631e8737230153de0fb9014a407480c42954f5a03e1e3c44254f38b2e1a8aa78c1371bc153be34394eda02e18e2a75d2210c7153a6347869a9007200c8e049cf8d1a19744e754e78d123782a72c6710b66493a47ed275139623f443485ad0d06214c397863ca9b3197ca6c536d83fe4db410e54e38ee21f4aa70c65f0b2e1a349c8818b0d41537e3c98cfaa9bb038443754db8cbe07dc2cb94d98d1a1a82a6bc5290b2e45dc101919aa9ab07dc24d54d383ee127a157c2af05721d5aa68c65f22f5533e17987750fa553362329488a9970bcc24f536f8d524dbc16a54c98cea167435053858d4e) (ReplayFast.packedGroup 6 0x3d0435786b501c2035406d80df1df2390c70e8ebd03422f3cac88f0d1db2047614a906080230044075c2731e41004608980371dd2012409c80111d0a053c08e80e510de03ac7a080db03fe3872075cee900223a140a7811d006e0124072886f019a1cf412180eb1c3a036406b80cf1df23af4721827d02da1254ac0804d060651749d342439242142c2898f431e7e3d2c2ff86df09cd07fe3f186af0d6a038406f8ef91d7a09f45e781a102da12548de40eb807a3ba40088e85029e047401b80491132039443781130faa1f843f187db0d621f347a183a5095a3cfc9b8836b1e5a1b2477c80dd01a63af4721804d012a0624a2940e5819213d43ea87e30fb61ac43e68f4309f60e94ae340c988e23d02008c1391112059c07282491df203240088e1d05d6390c06580250285004644480111e5a03941248ef901d613d403d80c904fa059c09c8489079a013c7748049117a044c01b87e30d5e1ad45e78ed9237a07fc12d8971048a55f47a586df1e7e142c7a18f4102b6090c43742eb9112004479680e504923be407584f51dd2012401b80cf1e86056c94840eb819209f407540c981ce03b472180c91c39092612480cd01b2034cae642499dd209740088f2d009200dc12482eb056a21ba175c4f52b723d2c14080ea84933ba412e80e511a600dc1248f4b2b720ad4aea424980ea01fc04082d92b1e1e5cacf82eb10ee56c2072c16702723ba4024803704923be412e82cd1c86050c01280cb019a03940748ebd1e82055c43784718a063d0a124c0111e5a12249d1401188ae3ba446982491df209740088f4101c211c43d082ea80233ba41248ef904ba059c09c88d30d5e1ac423888511e9215bc0088e431e96034c289943305d50046adc88bd1242159c79f86df20b20044a5bd4b709c909262178ee9117a22a43a787e30d6221447a493a3092a123c75e8f0d07ce055c08e94dd2872159c1248f4aa9bb3d0406f9388a74709f40b381391dd2012401b83cd06963d041218f4302b6140c948c11d10dd0d2ea1c88e084933cfc36f824908922fca121c7e30d5e1ad43e680df01b63af470e8bcf236d04e6774813906fa3cb4ae28243056b056c7a1424386fa3cb41b188bd006e1abc35a811d04863d2cadc95d5274607fc76c80411eba09e4117834b13663c349488e4301a6033c15a5291809e1ac4a2c8ea507a24a445f953a3a746091c72192918dbe15d479f4243a5220df4796816706c6012445e828128ae3b640ff93a30486390c16580cb1df2005404a94851c3a13d4ae9886e856b38745e78ef8823b1abc35a805f04b609741308ed91df23d2c15a8bcf023a3872948c167009e1abc358808129ba096c12e82611db23be47a59291237d5376066837d1e5a0d8c02488bd10de515c76c8f4303fe140c9d18f4101d2390a09cc3631dd2012444c80370faa1f8c742839b029e03e409c86c91df20974aeb8f492ba2537472181c31d795746a6e8ebd01ba21bc2b78f410aea5742aebc5fd1e85537634b8f431e82140ca6e46c98e8a1d343f1873d04fa1224aeb8e43009a039c5e680cb002a1b22aebc1130e9a1f8439e87cd038607740e78ebd1e923a940c58189031a43cc34b8f0d0ab63d1c2f88f430ba256ac4218da6abab0124130886e93e701240238ee907023a1208ec1131e1a047413e88a901521cf43e6884927123af40b6849501e20ed47ae8f811db20c1414f833913e642d208ec27d129622a478687e327123af40b6849501e246f408e95d51e7e3d0c31585f90bfe052474255d58d6a1abc13c822f0e8a1ac427a95b91e9650e48df82f51e820474ae85587873a561aae9c0db019e3d04721804d0149574627c8f3eab9f025406680caab9b390ca258e1cab97068478655918e9a1cf4ac89346ab93055c08c55c7895a3cfaae2c8511e91570e06880dd1c71566e01f959aab830ee4adb55bfab7e06ec0de8e2eab7f39cc0e78e32813b00fc35a86b3013a040401855bd850e47f2939d58f24e53b2e7658ebeab7709f43a687e10e7a1f342ae85f101da4752733c29b1ccd508e35786b328453b2e75786df1d9556e628085071e8556de35886b527fd56d679f86b91db9381670e8e250ba63812a12d4251ca550bea178ecaab531fc4ad45595ab2a3bfaad9ce59286a3a6aad0c74f0fc65682655c7450e9a32aaad8c47f1d7950e635786b10a2650e2075c167290e03aa956c2810faa1abc35887cd237e4ab4acf55af91920aaaa48c841292243f2ad6c6af0d6a5632ad5ce1d0a823d02ad4c76328d539c60f386a49c6339c471881c31d2d569e13a8252ab4b09c479055a380f201d417d55a18d8a0fb2acfc7450e7a1ec2364c6c908c156762a984d2a5231abc35a804104ee4a44117542fa85e3ab2acdc19b030e2d4aa01c73d280556669858fa4ab2f00e41328f38a81b1ad4359940ca1e71cf43e690f2867b0c2c1fd833cab2b39642e98ef8ab271cf43e681a10346213aac8c1a30aad563e35786b1010201fc391540da81a3cc215ac6af0d6a0ad4ac6c277045d562e3a687e10d5e1cf435987cd0a1e15742f884d6ab131bec4704e999d7a387475280d702ae3a62a2cc10728b1561e3ea87cd105956163ea87cd1055560e184836ca96b0a14a5a558181e243528c5c5b3231555fe42b8855162555f638f87210111498e3c98053009a147c931557b8f26)))) (q (q (ReplayFast.packedGroup 6 0x1a5c70542bb9c0e0aec2ff8e248577004425082bb1c460394705805d0022067c71387851c490aee0728e0b057611d426d87450e9a1a042c042bb81ca382c26d87d50fc21f8c3e6809d1c121a5c71486230c9a067c00884b10fc21f3471386311c4a17b42e78dc281cb035c06882bb287a380c0728e070ade071c71440e581ae0aec072943d06d638ac0688e032b4a38442b58e210dbe139c026945909ad139e00886af0d6201045cb86b91c1d135e06b82bb1c120aec06b80d11c0650f42b781c11c510aee26b95cf0575135e072836b11c10f464088311251d0dae28983d081cb0374ae184e701be3bf407281c70ade3c02072ce7901ca15bc74d81c11e010b2e165836b285905a607d938a802305a400886af0d6619c433a84d688ff0a0492e424388f23ce20b4c01102d2143c35986af09a6090c23f44e781ba035c709448b82be0544746438d8bfe21d20b4ce7102d10b2e02580491dd50aee06f8e4682d305a400882bb1c66122c165434585024752165c8e10d5e1acc28884d30a620e342e38f1b1d8201343ea87450e7a1ac43e68ec5105a140c8df87970f62039cadd90b50aaa0534705862d01b64a5a15dc0110d5e1acc470851109a611c4288874d0fc21abc39e86b30f9a0d1426986710be2066c2ae416980221abc35984e705963afc28484d30b1e1abc359850909a6345c358902500a6030c3a2874d0fc21f342be86131ce605a49f2941905763a5a0b4c5310b8e1d3439e8e0b0aba05a42f3887f111e394a165c0110916004406182cb01861d143a6857b0fc21abc35987cd0a12345c9bb84d289cf139c00842cb8336067c16544e789161d3426d8745241d122e35786b30a1e134c121942308ff1cf498a44758d2e38a2238c7d50d5e1ac43e6859d237e20b2234c7450e9a15ea1e8c6af0d621eac881436b870256da1a5c3fd10890bae2d485dc85971d34357873d0d66157426b84d300e6562c091959a8577030c3a2874d0d6240942be86132b7d090e35786b30a1e5672089ce93022617ec2fe8e8682273d3c3018e8c820b059499140e5809e041c082401184863af40088ea501ca0aea008cf4304863af40af80111cca02740c8818f1c863c3470e80d10226022c0578b9911524e2215dc24305761a92121c2bb1e8e0044732874d0fc21d3c3f1873d0336061c0ce81f72a16157c7528f0d28060fb412195ab10860b0e6db81771a89090e12184611e590aee0088e65033e3af415d815f1e850aee0088e65033e3af40d48e1d03263a940d58f0d0226511c5cc88a901ae4e2215ac7d50fc2092602780530c3d07fe02692f482731d3439e9158813b013404e411d8d621accaae4113852a0a7c14e8ed92b5a3be2082c6b50d6600f4aaa40e5838206f47a4856f1c85004600895871e09032614d808d01b202ba008c037023a032409c8ef904923af40ab80dd0022119c1dc83cb2b82439477480e504ba3ce2075c765279502d606e8104802300445cc80b502723be41248ebd01ba07fc064811301d507fe07780e91c3a390c0ff808b015d044e1248ebd02723be423f90f302ae032405a8011111a044c3f0874f0e7a1f343498f470bea3d0c2e8811b023e2bbc6c08af301ee0ca442186c5242e3d747868097058610b2075cebd1df203ac70e81970d3d03ae06e81ff01d5092609c8ef9019202d40088b9902261f543f087cd031606240c68f0d1c3a3d1c2fa829d01b202bc0458e430ade3d242b581f71e7e18647a185fb0ba211d46bb42438d2e571209cc34b016903ae057808b05a6390a064c0b500222e6475280c91c3a03ac77c94392b123d2a075c0d903fe5112064cea501d6032208ec04913e656dc77440eb856a572c07d8011111a046419483391eba3b62064cebd1d4a03240de8e4281933af475280b50ade07047a440b5823a3be40758ee9006e012400888b30272097405a8ebd02ae3d0406487a1252502d608e8ef9002222cc0758ee902723d045cc874f0fc61cf43e682431e5a0b2c0fb80b51e1a0f9c124846918a2213c1e8818d1d4902d60d081a51c3a3d1c0ff8541016909267968ef90e9e1f8c39e8f0d07ce11a46288c6b07a20ff47528833177d090e245811d1df2004445980eb1dd204e47a08b990e8a1cf41218e1d2b2606840d18f0d1e8e1ec423a87a11086366a121c0a903fe511405a8ea52b5606347a341ff8d5e1ad414a829b26a63b6208ec011116603ac77481391732047472182431c3a022c1248ebd015e0a54ad681ff1db1092608e8e4303923cb436481bd1d0a3ff4752424384fa03b4121848f05760bea121c6b50d5e2f3c76c80eb1dd20044459888d1e1a0ce483082950486025c75280fb0232055c75e8245892a5602121c74d0e7a4b1c2ab819703463a9475e80fb2b91047600888b301d63ba409c888d009a091476c811d1d7a055c121803d012a485c07b82491e1a0ce408c42498e9a1cf415d81ad0aae4d1a121c03701d63ba400888b30272091476c825b0192012408e8ebd173238741218f0d091e092414a8e99260a56ac0cc8f468493039c86a4245809a09f40088b990d5e1ad40208f5d045e2f3c19482951c3a4d94a22814f1d4a5164742411d802222cc0758ee91db2047470e81ff83fe3c34121c29f20c107fe70e8011116603ac77481391732062c0d28ea51e8e56aca4d411d8342564408e8f0c8273) (ReplayFast.packedGroup 6 0x1dcc3ba83e507b247f48ca865712422804a3f8b2e87cb00fc02083f107ca292a372c07900320d8c8f585c700860bb44cf852315a2232c5648b49097628b2186c03d00822694372833100f200641b191eb107601dc00b804305da09443b98143061a28445cb8b2f14fe4c6432b830916ce4f3c961430d907609443b9833110221fb43538851124229c420293190612085c592830d15492146198885713da1e3c40884bb0cae01e400c836323d6267c3f6804326322a1418488d3141221442d4824112e64e142ff905c950b12ec32b807900320d8c8f58043150a28b6120865f222127b63f6883b008628cc17682510a4629243ac8775147212ec4f6865711a645f451386e514591b5e02080430dad280641d82510ee6386c53849218ee61dd45004331924220ec03b8075008601e403d8331171629ec176825117021dcc3ba8b2b15862832198c921102220ec1988309144e2a241288773295229c2198c5ab1242378c40887ed1076010c1988a2715121e3c176825114fe1d643b987750d4e29c44f88519050a2622198c6530b5620443f6803f007a2dcc9618331143617cc5ce87630d9221144ac83f1224a07dc59c92a3035d0cc632992c30b5601e400c836323d620443f6883b007e010c17682510eb21dcc3ba8845140227b44288a110976114c1208563066240625b9c07900320d8c8f58811136e4be496086c90d062e5c00c8b7301422ea25cbc04305da267c5cb4de3902220ec021957f10ae2bf453582ed04a216ac3298309160a1dd436489fb136e4b0a490ce1b1bc6215c4904de38fda20ecabf885704a22bf43ac87750ca645f44fd4cdd86121b22577c6530fda1da48f8901e958712ec32b88d2942f2e7459c87f9142d233e40888ce94ef1dcc1284a178082010c3bc86da8be7010402185f293e71fdc1f891c09243390456148d3a5864adc8b748cf850e3b5244dc7f1120d226670d956c911f19bc550488980862e8c1768bb4910f206443ac70f1051214650d899f142d213e33b803f007a07dc21281b886bf0c5c1af4833807e010c44347b58d061ed23d7cf5322dd1c2e33688ce8e13010402188050ede1b6a364c6a71e1d1b163b4911a8d73075c0e790508c9b3f540e98fa28c97423499890488c8b504c31b46318ee25482311c7f722bd17ce3fc91048bcf1dacade457d8d4e48ac4618a948abb19d4467450b90820fe4a59447586161fd432b876908e9139e32b944c894312ec8b7447587f61ebc1ed43a58ce22a821afc3af2a9d0aee3ff870a847b165c5f241ff80a2013c3f287d70735065613a850d0dde1c8a08ec5092a11040e227844318a1036640a936e813b039400884b10fc21f8c35786b50f9a027406c8e730346066c0c481a11d2239442fa81111cfa175c0ff8e2f01a6040c73c8e95179e39d48db86b9287d040e06c80d501a63a241b58e7881b3027407280cd01b2066c0818ec101aa512c719410381ca027406c819b0206063c74b95bf0d6a1abc5e780110962066c1b5942f0fc6063c3a781a707da3adc39e87cd0352213c35895a503fe15ac765812117e633741fd8dfa8207027406c80e50336069c0d48eb101a638cc0ff8121020650eca13958482071cf400884b10e9e0b049dc934681b3027401e801109621d343f0874f0fc61abc35a86b30f9a17cc06c8bcf05760654088835f03460684ac991b70c960fb40818e4b1c5a393c71e8e370ba60ce453b8ca5199a334c01883fd0caa02dc05c8c0682071f8c04e80d9057606541af81a10fc2068c3e686b50d5e2f3c8db8011096217cc06a811d06d6040c7af8e6b1dc23c7c7ad86b9067250aa08ec1cf1d4d040e35a809d0d5e2f3c3f0801109621f342f983a5023a0dac11e8e6d1caa50dc73785cf020508f600884b10d5e174c11e8f551e263b74ada943e847b03e411e435f81ca56fc74b41958d6a1abc5e787e1002212c43e685f301ca1f8c0c481951d8a394c7568e331d6e0d7c2e9833901aa333c760836b285d0aee04e80cd0fc21f8c0ff82d30221036607280d91d623b1472980d301c203e47198ec10ad63afc11ec5ff0479036604e87e10fc6062408881ff01b211d472585ff057511d62fc80d501a63bf477f811d0bfe3bea15dce391c8a11d4a2040d980c203640698e2d01f208f472541ff807a1ad435981fe847b018400885d30301036600884b11dfe3964aca80f9030102763ea87e1113608f406c80e5002212c43f087cd0576142c2c784a1013a39cc34b86990226139c74844a180221ac47628eff0d2e1a641b595a502263d6c9a085431b59027606c80cf01ca017403080110d5e1ac404e8eb11d7e0dacad284a10bfe3b2c2728dad1bc6247c25d89490c49027600884b10e9a1f843e686970d32044c32285ed09ae3d8472780112a8615742e9809d1cd9157600881d32a86173c755450b857608f406d80e5002212c43a2874d0e7a156c7608e891e9a3d5c2ff850b0d2a15da285cf57002212c43f087cd1eb2139e2f684d78a86173c6ce42bb8d621acc26b423d847a388415d87d50fc21ac4359861d09af4d7447042bb81ca382c34b8e2301aa0aea23ac3a502390aee2ba8e02847b381c15d84750c060044250805d00c212c47028e250c4a08f44a44475857600442508e0701ca382c02e84b11c5211d471186951c4e3814712853d0bfe1c2223ace2901ca)) (q (ReplayFast.packedGroup 6 0x46548b782a52a7e0cf41a083df0a0209a40ac8168857f1fcc1fc82870a16261c23594908577059ca8e87fd0799094e00a859f230509463b787170461083e00a804f2569051e3f6865323e21e0a03dc0150cf604ac3fe835b27621f942614077807614fc27e914e80eb1fbc1fd942880d70a143c6801680870a2472640418fe64bc201fc6810033407c414895b0df654f200ac0150cee227440182bb00322164109884708361dc452b8b9d15122b6c2198a1a807b1d9c2be4015802a297400c8859176a09443ba8a2105ba119cad18773167e2224220804100860e945ae84bb21d6449c10b8a8f1c82392422e4019874a00fc00a8b5d007a00fc00a8075167e14645c88b190032536c5da403d802a00fc00c8bb500ee01d459f8a5d0f1e2c6401e804100f61d940a38a2112d6269403583f1083a2b843d28a8e828f005401f8075167e01ec25d876500322ed403b8a5d0f1e2c641428879123a45bc70d8a8e80f7005400c803f111101e63c985970d1a4f5203bc6a70d522e8c1078bac80eb005401f80190aba2ed201fc019109e463cad194e31625006600a801914ba468451940198f2e005403a807900322c6403b82ff084200543cb807700ea01e417f807b167e00fc57083551576204400a83a507ca2d74a548b90807f005403a879700f201dc17f85f3174601ec59f8e1b151e1fcc035803f007a07dc1d283e5035e2d745c881710f1101ee03a807905fe00f402080430f0210849a7956080ef005403b8b3f007a010c33a957680ef00543c3803f007a010470d8a8f03ee0e945ae807714420a14170807b07ca06bc5c8817124023bc40a38ece80f70b8414280151c362a3c3af87870082010c1f8840f15c2113487e88fb11ce25a492c8a9517461fe436c870d0df62eb43d186a90a6a266203bc421057d006600c880300ed00663cb807500f20c0c00c82fe80ef01dc03d842b057d01ee8d089fa80ef0b848d082bb00ee01d4020804300f201ec5828a6b111e189c10b956d15d212ec87542138fee47020a3c03f007a0a7c19c8f6c80d700542298abb089a0d5457040338a8244ba00dc7f7109100663fb8422802b21540198015074a2d5a00ac03300ee01d403c807b10ae006c44c8019003614c400a8857008600fca3187fd1d8620cc3f285cd28622c1457e8af707e21fac3da401b874a006a00bc4050ed21a9c00b401b80321da4019883b008628fc53a878f05da09445a787750d4e281c1428405002f085c00d916f00d64b0c4dc88e7002e2662035c5370a8656bc39c401b880a1da44b2896f123a48ac46489b7055614ec96140178a720aaa00ac06b002e005400d87090afd045e3c8948c80330064019883b028e24841284019806600640a381170426045c2e683c30fb2262a08bc83b14ee2c8200cc03300ee01d403c807b0032045c10988572ad9084e385885715d1045eabf80198066045c00c814796ae2ce43368aa0803301e400c836323d620ec03b803f007a005c00d8041008601ec4cf82ed04a21dcc5908a3914e22cbc599946308a61e3c20282170482051c59284f31ef6414c86e900d21b6180487084870742137483b90a6822f00cc41d811704a21dcc59090011539045e5ab9001156500ce08b8e1b006502462079316806702441868117107609443ba804305da006403c830f0cae0cc41dc8033042628445248a7f258626c48ca83d915a226741b282528427010c176883b04a21dd418783310772195c233803f008212ec1af8a2713e229eca34865f14ca43d489a9029089a139c109889286bf0ee441d82510eea1d643f68ac3141a0d7c741946a86bf0fc41f24331955227d45618a628067024408b830f107609443ba804305da00cc5088a7f080a1a1c57740338122045c18784bb0d4e14642d586570122045c41d82510eea1d643a187ed0066165c1988a2713aa27c43c7828510f2243c483893f12621a040fb85d90bb90cc6561833115de0fc41fd931713ed0cc63408be4861f20ec12887730eb2010c17687ed165e248451c8a71050a101410b859729b62cac32991e7137211cc47386bd23ee0a92107c76f0dad045e048830d022e215c54c41179c92215c535804305da20ec42b8251160a1dcc3ba8ae9158627ea048d57f066226c48ca89b711b226e4473847314ae1e3c1868ab313ce1fb4019801900f20d7c54483d915b60d5450d876b050a10142af86a7042e21048b78a9513320aaca9f826b097212d4048899d04a61b74383897b130601a408b8341041e0c3c42f455f861a2acc1af8a89142e0cc44d8919514ae0c3455983d915b60d5450d8ac3173a0064020804300f2267412987f90e1a1b621ecc44d25c90cc61868ab30fda3924544957f0662195c3b492c3108a286c1fd835515b50cc61868ab32afe39245448a1716721a9c3b18331143610148f3865303ee40545c5433194ae1e3c01e804306aa1e0456d8289089a4b941fd94c311f6193c4cc85150abd0c3618683d914ae0cc4408836300ee00fc01e801707ca386c0fb865f081e06c456d92af02e2050c17893192af10f9601f803d03ee197c0dc43d9aafe0c36198807900320d8c8f5883b007a0104021885713da0c3429182ed133e09445748b05161a1dd425d82412b4627ec86f8f8305364402186c33110ae27b4229830d0dca0c4414487ed1076010c17682510eb2) (q (ReplayFast.packedGroup 6 0x1b0a2bbc035007614642638549125a236448e839917e60ac4541830b00f62eac01c80370f7216ac361834116a22e541f8936c898f01ec5d587590eca1db45ca8a150ffe516a158c07b175610a41584399873201ec5d584c71f3a0a3420d8035007600dc2bb8b31017e19fc44f8f731f2651bc88e457780f62eac2638f9d16a2106c01a80390cda468c5ca44c780f62eac20d8035007628541cc8a83098e2d442d587f5122e2504239892f22de2e543ff9107166214643b68548898f01ec5d58035007619f49418679076e1d645988b950a3215249e4916e873301ec5d5841b056301ec5d58399166200d401c91a326ae2e543368b50854f16ac48b407b806a00ec42a8ba7054e2cc43b4807b170a195428c8549125a247433d8ad7172901ee03d865916a101ee29482a716621da403d8855174e1e4c01a8039007600dc2e387ed141a21144dc89b708e624bc473893f11b21b0c2a385490bba0bac5ca85830e6e1f145b582ab06821a4450a8a830aee529439f42a790aa2e9c2c882a7170a0ac43b5934514290ac62638b510fda0ac442a8ba70f2600ec00882a7170a1844141807b006a00e401b8845137226dc4d888e7127e465415585dd05d628543e28b6b224245dc9b98bf2898f0a9c32c8b84856321545d38793054e2e142c887730a3e193c506917b0aae2d448128f350af6080c50442a7856228543b582a716a201ec42a8ba7006a00e401d94df10e61bec16c82a3118a247435f93bd17290ac628f807b10aa2e9c3c9803b002200d401c8873017621f415782b305623df2153c07b10aa2e9c3f686530b56245c49f89b70af22e5438b94de80f721545d3879313c600ec0088a07170a01ec5a882a7142a0f04598923117e60fdc1fd8b0b0b422a0a1e0c7ed0ca616ac48b8941125e00d401d876926490a9e03d8b510fda281c5c286530b56245c4a088e7125e21545d3803b002200d401c876b07fa4c945f98b31107221cc43e82d905060a9a03dca07170a00d401d880900f62cc43b485190a9224ac92183c1142a1014541947329ca2daa1e0c07b16621da401a88090076281c5c285190a9224b448e867b172a24ac9218855174e278c1e084c717e60fec541467b807200ec201c7eb0d850f063ba89e3007600443a9908302e21a1c31c407b90aa2e9c2c887730a3e20241f8879313c600ec9de867b23062e542ab8525142a234c264840315062c2c1e0807a9013281c5c28855174e1e4c4f1864f0caa2cc43b991252772285426483fd080a100c5f98a8316160f044044a0d8c9e21545d3865716624fe4071919a940f28345038a14941b21545d3803b002244843ba8bf307ee2c2c1798a0990aa1f4c5d34a0787e2278c1fe89a317e5280601a803925712246448840107ee328a448cd2b07f632ca03bd061067222dc4488076802b0054ad049fb802a4ab24fbc015281927d600a957c93e300549e849ed802a4e7a4f3c0151ac5277e00a8f98935b00544d644c7802a131a2d0c0150b41201e00a88068527005414943c1802a0f024eac015192d16f600a85bc934b00549d44647802a191a2cfc0150b3d268e00a91229333005488c4989802a46ca43bc01510ed246600a8918863b005418e4987802a49924b5c01527dd029600a80a4924300549f54907802a4b5a466c015275d232e00a8cfc913300549114893802a277a447c015155d222600a8b52910b00544664851802a268a427c0152511149e00a85268a4300542904301802a0c0241dc015242d20ce00a91c48fbf00548e14031802a00c2044c01501111f7600a919e871b05541c647c78f1e1b723c4c1870f1100ce3e38033226614fc89840338a8600ca3e3cf8d1f1614f47c4478983161e223d2c7d910591e260fb931d08c515e63f585788ea700543ef8327064a0a3494c473984ae49e413a88308e171a9c3f9830925411c263f087d70fba1f3ca5f47078d1e53ca375c45124cd01d618580748dcb203c94742978e560a5a36ec80f11091b663f695128abf1d4c2af410388ae040a285c2870a150d2e3b5834a88e3144c23846d78f1e554235ec7f129a519b63b293868cc71a149534445888a435a319c76524fd046608c9474829f1ff48dc4077829e01da30cc0e7019516c62d8956e8c031dbc69a43b38ffa0eca2f9c7fd231117a63fe86ea8bb31ff49d843598ffa0d6225cc5b3097117360b588308aff0bcc206917e82fb1de40be457d8fda45922afc7431a4915763fe91b68a771fcc4c345378e82512208cc7cf278501de07c8118800714fc003887f0162000c0058076895b1bbc25645358ffa51c216ec53f05b90e6e1cd83930216482a279c1bd1f650bb62d982ec89cf01b400e842b0181130e39d87410af512e6029804f133512d62c791a905de038c9bc4487a03e4f348f64139802212c433a81388847537c439827f0b221dcc3c9851f27f2155c07684b1002248c417d435d8ffa0d7220ec7fd0bd23dd21f2c16728ce4d840a181490c2a4e821f0c01529310e9e2d588110f0e112492a87c71312270c93a88530c660f821d2c159066a0e9a1afc03501b621c21adc4fd0076037c0ae886e867b2ecc3bf8a18866316cc40d8618861f00543eb882911ca0a04331430d87224c441ca42ed8ff617c216ec0d729350a9640d85ca82d30fe4143830b042e1fcc3b389b9136e26c423988e711b2) (ReplayFast.packedGroup 6 0x2d9489f84ab165912d6354880d0f16166c1ca8aa7007600dc3f6919d138a24fc29184cf09b62dfc2a3868d16ca16841758b2d0c9e12d21cac81d0772262c5a687ed25da29f42ee8b7f0d1a0e522eec7ed0782133c3298855165a24fc5cd94bb136e4b0c5074395903a0ee441687d125da29f45a68039006e17745b285a9156a2b3c4ce845906aa4ff41ca8fa52025177601d80370c1626fc68b8f752055166e2cd868716fd166e2948689218e2d92291c7ed098f1e2c4068039006e236490386e10df620c41ce83c30cd629f211ac039006e43b4418839d078629bc3f7866a80af0e744184055898e1d9403d85230fd619ec4b6896f1262237c2cd8611046a015432c80568a8f206c9ba4057807200dc5b08aa325ba268453c839d0cd50156263807b0a46166c11a87650cf625b44988611128625944b187eb006a00ec33c85490a8e145439780011686431c5a3400180aa015c02d8059007600dc2ef85dd0c561efc4a789250002162c37e86e08cf3193c32b8b4322f62d1a11ac7eb0eca19ec4b689430b4224c43088235153e196455146618d124672308c0350076146432a8548846b1fac3b2867b12da250c2d08965248608d451e865928e6291211ac7eb0eca19ec4b689430b4201ec409896512c6458c92185310d6e00e43c6824112ce0b5491a86fb09b6184432c88310e720f0c1e4823528e62e2211ac0350072165c3c988d52476130c11a93471ef518465aa845300f2214c3418b468b4300ec01b86108b37148c3f587650cf625b44988943101a25bc46f896512c600ec01b859b0b42184632b82ea8b4320741dc898b0fd61e2c1dc92ed0b41166e406881d0772262c2cd8b430f164b742d0c83114e61bec1cc86e3159608dc4ce459b80aa015c02d8059006a00ec32b85490bbe1cbc3158831129e1bec00086e08a471d948d080390076148c55c859b0fe62a341e188310df61afc4b289630b39166e3b2803b00721b0c4b788df0b3625944b188310df6167616a8a5a8b3700e401b839d078619ac5464523a34200d401c83b9103a262c5ad866d25be2e3c4b2916312c60ee441886fb103a20b48d08a5b134e136c75c93b516f1131e03d91a1098e2cf452d85230d0220342cd8bb30eb60ac44b2916312c6290488a9007089a2ae411b899d15bd166e05d87730b3a296c01d801108ae147c43994df0f2618a437d8ec88a47296c2918b8f13d21adc01c859b16f24b7454687f30b422ae44b38bb30b3a25aa2d0c03b006e0ee498589bf0c163dd468b86872055166e52d86b700763ae44e3847324e2166c55c83b9103a262c5ad87f10daa0b245d9459b85aa445437d94df1765148e88f8b791d721a344e38473007200ec3308d1116b61f3c3eb87f124d61b02263c4c70b421d8c3f5867b12da250c33a84cf0b8e25944b1859b0d6e01ec29186110c4620c447291030e4609d413d867918b6291233cc8310df6239416a867918b62a8a33cc035007200dc40e92ed105a1f441cb8f751ed6403480780e3059a3e6a308c6b700f601c44e889e50e46445441883b913ad148e2ce86a503f607e4490802313c2135429145a18cea16842cd86110b3a1a940fd81f924c62482308c7630fd619ec4b286750b3625bc46f89630c22215452a459b8b3645c2308d001007200dc3088831073a0f0c31189d313ae19ae184833e8c470f2c1e488990b3e1a92308c07b0df60b5442a8ab08b431d8c3f5867b12ca25bc46f88c912c601ec51e85a116aa280488a8a05153e20741aa8acb07324b5453945a183ee23d2263ca370ec619ec4b6894312ca258c8b187eb00f6131c59484cf163e400454d82d50df60a9475c8b22899f194c15344c7946e1d8c33d896f11be23244b289630fd601eca6d8b37140244544ff8a9b103a0d54563839925aa29ba1dbc3c31ac90e7e42a8b36873300e401b83fb29610cee53e830b26e64e42158c03900761bf435f407b80f62eac1588b850cd60cec3118b0a86770e7c4f182b1170a01ec5d589ad17e619ac1db8a8307e60cec1cc94a714290ede03d8bab05622e14335839f29410cee03d8bab05622e14335839f076e2e544f189ad17e600e401d803706160fcc19d88db08e645bc2c88a150eb641ac5d3439f93c60ac45c2807b175626b45f9866b007200ec01b83f1085210ac5418a1506160e6419d88db08e645bc263439980f62eac1ce839f155a20743fb951b10562e9c8a286fb172a52d452642b180f62eac158839916a219443138b3087330ac4327807b175651dc03d8bab073210a454143998562193c03d8bab07321fcc263439987e201ec5d58039006e0e641a0830b08362fca1ccc2b10c9e01ec5d588db08e60e64263d14517290e6603d8bab007645bc2158a14856301ec5d58039007600dc1cc8bf305622a0c18584c71662133c5ca87f30b422d447ce8679142a0fc4a57916e8b430ac454184cf172a1fcc03d8bab098e2cc433f877d07322fcc1858039006e16ac48b894511be0d041f8884c899f01ec5d584c7166219fc1cc8bf305622a0c1858039006e0edc1f88577099e2d442d587f5122e4e341a04577806a00ec01b8f93034e40a2263c39917e60ac4541830b00f62eac01a803b0a32131c2a4892d123a24fc46c85770b222e543bb85a10fea47ec5a845a180f62eac01c8037122e0d045a883f12505164601c803b0fe6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16cc8e982a5134217b414082c989920b24391433f8fde2b9c3548039006e204c2d6830f16060cf44b2896f1222237c1848a97103a262c1ce8343080a44944fc430fa3a22b9a02dc85700f600ec00886550a320f041ca8aed125a24ac921805b061e29a43f783fb15820cfc54b918b28e62bd219fc8d9007200dc18492c1067e16b41ce89a115e90c3e3388037249e539409585a715ea17bc8188635204a40ba02dc395125a247419e8b03125e26e4495924307822bb433887fb0a3219543b489dd006a00dc02d8845099a1ee43f7863514d21a04927812b0d361a7c7b980ef061d0e563b48610867b00e401d876308050cee33a8422859319c415888f503e2498c04442b18b4a47fa153c00100aa0a9c42b8afa854f196403d805500020a9c42b8aed15f60ac453482c92a322b02164c7ed007600dc1fd839911ba23644a189b705d615e44228af516061d7440d8aab16210ac632f89dd13da2b041588af5103616ec34590c70b8227c2158c7ed0d5200e401d8037102616a41758941127a24fc2398911136e0c1c188834b152e27e41da91852a0a2c0a153c07b0d52210c42b8aed15f61fb432b8ae7223e2bd440985a92a322b0415882a714d10ac61cc830b25010a9e03d911f15ea546456082a711f24bb454b897514610a9e2d487ed11b24d541cc831114d24bb454b40798fda194c153925b23cd016e01d85772275000602a807b0002016c03c918f13f101e6a90877110b20cf202dc035007218c402d807916222bb43b0866f1f2245141f88b03056225bc46482ab050e106c560407993e618c402d80790eda1fdc01a803921fe21645aa8b9b0cde3e44164896f11920aac143841b15b10b2601c803b22de1afc54386fb105220c41a6937a80f3189c01a8039163e2cdc4f9866f05ce0a8c8a288c5165a2474158405b8c62189c02d8079166e0b9c4f98627006a00e401d82a3118a247416490ff165901e601a803900761db403c8651264a24b4499893f11920a9c3fa821307e20a8c15582e7050e2b6420b8a8680f3084c01a803907e201e419d92df12de232415182e7171227944d68ad8867719dc8a28859173501e61f8876d006a00e414382ab118a230c48e919525be0f4c87f8b7f154e1974976833a80b718c431387f7006a00e44ee8b1115ce1d8402d8afb0cba45144258b0307e24b7c4b788c9135a0aac1438ac080b71d8401a8039007619443368519264a2c0c496892b234624fc28b82a7050e1fd4560841714d1000602a8b1700f600045ad8079143e0eb41cf8b79162e00e401b8ad717421d9c02d8ab9103a4bb44c58a8d073a1fcc2c883ff2529016e56b8ba10cb22e3c2d6880d006a00ec1ca89c7138624bc1ea870b0df62a34a6f85cb167a1f5c28c805b0a910e7e3fd8b170076004440d868f0b66492442c8bb30176172c4d093610e420aea03ccb1700f601e41d642b18eb60ac203cc659171e1e2c40689e9007200ec2ca877515ae23545d086fb13ea296c220807916f21a0c42989c708e60f543608ab90fe64bb454640798ff6206c34789092491000658b807916f21a3c2558ba10fe2000442c8bb30b2e0e7c34d877512da193c3e98943054e535c5c74001875a2e843f8803b0072287c3b386c312da250c498896512c62de434785c70f16165c34d86d50c9e2cf4000939689572c5c42c8ad7176501e658b8079138e11cc1cf83ad90b22eca164c7f105910e7e01c803b15ae1e4c5d087f125be1b043348b3c80f316a44068b170d5200e401d8037072a2ae440e885917662b5c9768ba1151a1fc41cf86fb0d8225944b689631222250c4d3830b05d6176c26d8adf0c9e17ec03c8423171e54b459e439f806a00e456b94df10522e8459e87cf0cda0eb21cac78b0cc1016e327924e80b31a2409b86070cc1015603d91a100b201545d0805b16f21e2c40687f9073e0f5c4188ab9073a0f0c1ca8a8c873f016c5bc87f90df60e7c416881d15721e2c33089c707ab49c42ce43ad9a822e3a1cfc78b101a0e741e183b9151a2ae41cac30908aa04dc795866080b71e2c3fc881b25ba1b4c4168a8d0df60e741dc8ab908aa016c4e2919d0d0208d202dc309101a00e401b88d91e2a0cfc1b787f5025e2d6c2d98e5e80b301ec02a805900b61a0411a8ad710aa1a245b842358ff2206c414882d0e361c741dc83cb072a014c11a87de872b206c86c405b80f6015402c8ad700b60e5442a87ed166e0f0432b8b890d1a14a41cf893f0b42431c5b8439f8ed224b4a659396872b1fb456b807b0f162034354877910aa0e545c485ab099e194c49e893f2486458c48889b722ce49a442983070e5205c41ea842f108a551c56c405b80f6015402d8058872b163c34690150cb62c1c0c493f480b72b5c02d885516a9016e56b865923a2016c1ca82a510aa2dc21cacad70cb2474402d871b10aa2dc44f2868f13421f7411ac899247d016e02d88551711016e2d6805b0ed244fc8fc861080b7400440686a91536016c53787ef0612244446b8855046a1c5c59b405b878620c438b839e80b31e2c40686a90b360e54553919d138e49c402c87ef14fa0f0c41886fb05aa291a02cc80d0f16166c3548395154e12d45a6919d138648844e289471e2a19645bf846700b6016426384db09561a3c5b285ad08aa04dc33192e706120eb41b88241148d12ae32c8b7f0662) (ReplayFast.packedGroup 6 0x1ae635c81d5037e07447d146b98c9606f40dd8fac8c9b0f0435c81bb03823ed21e0c3c10d7219321e0cfb7206a0774849400f96da174c004800f07811d1e2a185cf09ae04dc680400389fa000a392c3c3093112de6e2865d096d0b2640c82c887a305dc1e846358d3e1a6c1cfc16d01e60f8219dc6870ca61fb45778747067621a44dd89c9108a15e4115872510a64f6c4058635073e360c56a8d908c6b215431a924b1b2518d631a8d6b15aa35ba31ac7910e1e33ea19dc6870e8e2bbc2d586530fda4b8431a81770e521cbc42289b122c608ac9ed88550eba1d441cf8d7106762fca3aecd2f1b0a0cec6b54751a5f62a046b947478d0e215422b8aef18d2115c081833b18c11cfe0aa85ff0c551b3e3e887e50bd905663a387510af500360ac8335001912fe27e84bf0b0d14861008fd700a2144436686cf055e14842534727a7424f8a35cc1bd0d711b8604194c48dab085c54a8e6325bd1b0e185891123d11b0609788c70376070c7e146bf902220344078d148d6f039c04446918d223dc406f8f688d23036c06b90088cff1b349e3467b8a3e1e542bd4679809e01441c842358d1e08d2336c4db246d19ae02882750111036618480d88b2b16544df4669993a30fc40894a8874f0c441d346638f0e203c901465b901e4cd231bc5990b2602222c0c7410e76013402985808b2b206c30d8595105213c48df46119022480a2b1c3f90ac5181e18882872301180640c872288630104218916e8bf7020404382fe8bbb206c924459590365014414459188aa115c619458d88aa310a1b6c81106d915f68d28da48aef1bec02b45638616524487e86fb11f623e4418847311b20e743d74547a086070c7e2452f85b254c2267cceb0612328a263cca9061233b2208c457177907ce22b8c34827314bc2bb8bf1027205c42c88c2d03e6308c42a885718562ffc22c8bc717c61a1c408933513864884934856283e715dc5f88183027304e45ff858d0bf604e62088c230aee2fc42978459178e2f8c3c78687233a270c91081f3185a04e42678855098e30aa267c687182a407c42a8c0d0daa30aa0f9c52f0aee2fc422c8be310221a1c5e3878f085e07ccab48c0d2406305209cc68f0aee2fc42978bc70f1e11645f1841118461a1c8ce89c3244227144a3881110723074a3985ad026e303430484db0272215461541398f26180409c88730c525592208c68d082230b442b8bff0aee2fc4509840f052510462bb8bf10cba133c2a3841117fd15de2ee85770c6230b22bbc3cf0a5e15dc1fd8bd925da11922bbca1310ae2ffc2ee85db0a5e10bc2bb8be30772400460a8bc70f1e0a242be8c231db61ff45ec83d924ea272c9ed8c1d26321a2c09f88310d461c844cc45778a5e10bc2ca8563898e3052297c5630a5e2fc430381f71e1114be2c88c2d0a5e158c30381f7195a2f6442a8c2b178e113403a88f50aed181e2c88c2d0bf7215c5ff452f8b2230b42b1885710aa2ffc61581f7103a0ee44c58c150cae23d4606452d8a5a14bc01845df938605c4a7545638ac6177661588550b2230b22cec66f0d3d16462c891a117fd158e2c88bff17c6284c2ed856308a62f1a2b1c59117fe2f8c5098563178e16ec351836510621a0461486fb2589158e5f1859117fe16745f88a1307860f241e58bd913320c242b18be30b222ffc6908c2d0bba30543f688111426103c4d18c23161e1c9a2b1cbe30b222ffc1e18bd906120f241ce8d21185a16745f885dd182a1fb44088a1307e24fec4d18bc723d6308c4cf85ab0ac630a22eeca130bb616ec90245db83f607e449089f50b464fb22ddc5a50b461f7441887ab093916765f1859117fe34846168a130b3a165460a81f70ce21a9415885a30fba24844c5812926f516860b884748b2b348461685950d021fb41888811142607dca648c0d0cae545c8cc8c1d0b56241c8638c228b3b0fec5ec859b878635722cac7ed062220443938c230b2a270c19f8bc68b2b1fb4188881122e64c2439a929f0c9e195c2d38171230e30322c8c8570b1b21646168631185515de3b48c0c8a931ff41da882a848709a41214547aa36216461545238fce17b42588010887710ec18485ad026e4a84471931e857f0c2c15f45178dfa21021dfc22f077e5272267c84b109a1f4499744cd8d1a191a263c671096b07dca99435d84f60a041ae44ab89861ec223ec4ff0981108e20f890a882f0c2c3644413882635e432a8d688827194c32b8d6c88071e2c3c38c9487d3144425484d487ab1e84070858c87a71cbc39694a28783527c29f9382875b1a1c31b439f90ae21546cb43998d5e1fe43f343958ef608c21a1c31706b1055e01b815701ba218a19fc44d26650cf6a8f89c2861f206438687f910550b263fb8874854f206438985ca84df1e3c5408c8484571e2c51441f388223dba0f7c26f2749026604c80c08173104c8d6828d06324b443bd822b031e0b1a03dd0250af501e62a980b9100d016e0f981ef13e9015638b87ac800301ec354805500020a9c42b805b15ce0b2457687ed0ca616ac2678941127a24fc239924322c626dc19e8b03061e2bd44098911060e44944fc878b0d0611f403c834b10a605c41f88ac1085e0fa2187cad510aa2c42164c7fb10ae016c573867500f60d0c57a830f067e29a4927812b0fae23942f78829078a0b221a1c7fb0cea)) (q (ReplayFast.packedGroup 6 0x293658e88591771292e64c885918d526263ca84eb0e264eea38ac7fd13111c464078d18849b206438a824c8de71c443794989931220b2524ce8305a928f62268a3c948f21546c24a4590ae34c2520c8571a5528fe42b8d6a947b11246264a3990ae35da51bc8591a7128ce42a9338882f16a420b46f58f2a1bd2518d193045528b6429854b938a270ca07854a93bb510c8a045778b52277223dc30b0dc911162bb92a88087111423d80428a471f5429146f389d61bca4eec7f513b91bb606a86ec93d7205c1888ef6928b11344a289ea919f11043e343258d4e1fc4467420b85220c94105424d849a51f2514c7410e921eb2513d57b2a0d288684581d3208d232e3fd92bb063e232c1f74a1f825204ac1e645238f9a1f8c3f08522943712947c24a199b0e34bc1fd8cb6942f07fc4424a158a1e4722509c70f2b4d284616982ee941f20744fe4a0d903a20b43e88396904f209c0df9562904f42740e48fc486a3209c1a84a09837a06ec7d5482b90563e7a4e8c28d28f525b67f9907b0386432a427c1270e3e213a263c96d098d1eee3dd86ea83b727440ed90c88ef720c441687f92789129e3bd84a6940f0c249734a0582aa0584822415182ba05448334a0181ae03447b345ed8fae17b24ffc45501550c3640e830c93fb1ff49e049f982a641324f8c7ed0fd61fbc66749ef877220c2485d2d50fb2242a4f6c2f30af527a61fe840519491d8e3b5876293cf113c22a8cf2882310142c841f3889e07cc202841093cb113c22b8c5e93c704e425d8bf893c3413c86785ff21a1277618583f30e69275e18b83b5260e2074a5c488f825a223a1facc1b07ea353a4c4c3c7131127564fa8828928720dc91c4543903a2aaa29ec44f1285028e00885430a7a388a014c64b0052041c05149d3a0723eec0e1908893a327440e281c31fe1274683c81c91f6526fe6bf8d93097635ca4dcc04d00a60bba4dbc78b101a480a4d6c8571af1268e2278d3893130f1404447bf8e1a1efa4c2c30b0a9525d64ba8437089a31a24bacd37088231724b7cd3b194a2fac6a48bf300d631524b6c3110616326a4b3cd3f17de355c5618ca892c7112c03a4945a2ea0cfa2bcc57923ea08aa3b1c7630271250e22b8c5c82d326e40b4955a9283085c8ca8aa4922311cc8b746c78ec601d235ccd67089a32622a3cfef122242140e18ffa83af075c7e641d18d8e07421e0c64d0782151c0e386b88ea71f8c3a9400381b6000a1cdc7e5073524f621389e68dcf1b9c8054933888633a2326c1710c990f4622483d085731ea415c473f89f61cfa303c4470c0d0e9613283a4897b096c25e493190364c32113c71d044d16f601585bc925b109c4c449198eaa24620e8cfe31f4e07447dc458d88ae113c2c64911838e072c7d946dfa0fe421c36f905e8cf7034406b8f648a5b19ec03d43958a5a525a113c22707291d6e01b89848a3f1d6c3b0813880f7147c9bc807b0ac11b6e4d4934c8af70f0c24f44a784421b6a08ec11d094e15ea463cd69118e2442495c42103712486adf8e308b131ceca7f400b8b12002a43ac3c306b11b063608921037a21d2490cfc103763eba46dc3fd17e519463fb884a8827104c6c08d750ca2363a463c4131ae91b068258fcf039e423a279c8db0d8213cc46349178e2a0222488ccf51aea2fe469587ed2a1d076e82781db1fa5241e28f91ca8ab7155c0d4855a91bf0c8410393508aaf1cf43a6855682231f8c3f08110863b0c748e748dd81fe51e246dc6c12081235e13f86b6858f1cf43a782c691a70acc15e8756919b521ca42818491870fec5f9464b804e230a1bbc3771e421f9a003c543000d00a601492e88b7316e432548c380560612365c7432a910446088883a8d73072c7d0458981ba1622325c64b0d723edc0ed90348017162407088c2800f001c466800a821f1b2c0178201021d002e01d8e3f10fe150ca41800b229d233643f93928147028c018487382fe00c2417c8b304391d460288271011118ee2d6863a8847108c3ec92d48d8f1b1c84b81db206d1b1e0ea81cf20c50d5e338835685730ae436346b7809a1ada391d485018116e635c8751039207147d045b78ffa0f144174549903a15222c4cef30b123f921abc35710e505e6287817886af1e5c1ab8427025616dc0dc924f26f61f941ae84230e4603c484845b7884e02fc095924f0bde1f942db8f8523750d5e46682810b7204ac2f7851126ae0d5c2fa881f90aa234a2dcc12b119a0f1c92785b90bde14449d682810d4a207c0bc8415118a06c2469c8591639233609587fd26f620b22fac1f103ea02221abc12b0ffa107c1e1890b06ae1f9418d85f50d9a4192464c6bf10a51c8e213812b249e17bc3f285b70b7214448dd92d11f0a1c8c05f92450f021d2c9d588cc918b18dc00e818482f303bc0bc42e785ce28d417089fc9187034c7e7489f8aa63e1243ec0530a12022243ac1c3207d21ce095937b26fd0e36023838c9057072c0e1900285cf0b9c17189ee82f352140bc481f825606e40d98097249e17bc3f285b70a1e154c0bc92d109a52026309814a8fff215469c47bf8ef61fe48c647b988921134624455b8e7a1d342ad46d18ffa0d243f345e58da2179426c47af82ba565a3d0c31f13a9016640780588efb115c22a8c448ee7207c30f475d9f96422c0e790468ea340f484681c31f7d) (q (ReplayFast.packedGroup 6 0x540d181f7069a0b141178199a3760fd2072c8e1001603943ea87cd02430e7c41640e591c21f543e6882d001606740cc800b09261f3407887d502da27544b8827f0342048400884b10aae1f6c291889313ee03920ccc7d50f9a0664416401b803600420d0c1a500150666005959f0922224c00884b10e9a1f8439e87cd031606740d0952b2a960694798884701cb06ac051841310b20392090d45d2a360c12072cda52a2a370200dc5cf0bae39aa007c0110d5e2c9c5a284bb16d1002e3ea87cd105a002c3ea86af0e7a1ac43e68829283a0dac3e991be80171f543e6882d0016003c0c986a4801f066417a81b50ce2002c00884b10ab650ec0b587d50d621ad43e6882905020d841e183b502424ffc969848b0faa1f34414874f0fc60fb4163889300221d14357873d013a2a1400782ad05ba11dc07281ed0036278c4579273131e1e5ca0f885d0d6e0ff45628888855b02743ea87cd1052224c008803b0d621acc92b8303055a253c2fc935d08ee3b14739873f1d7d0d863ea87cd105250ec0b588930d621ad47ba812d013a122c012836127fe506c5428467055a0b7400d848908b607140dd8ea088b739d412d8e76855b004401d886f1e722e647608e97055a382a007c00f1d6d0d8614083b906c10fd636d89a926924d2a1b0c2c70e8a1cf44908bcd0f62563c06542f5801606a435242dd9d5a096c75740e588ee004401d81ed1e7222ac4a691b51dc2096c777401b802200ec0f68f3911522a0c5cc8e131dfa0b7474d400f9d3e06ec73e400b91c20664005834d0906224c29e86910d5e1ad414081af08ee07b445488ab129a003ca13945720ca0ca41e390e5052a0bd43ef801b1cd639a439f8e508037223400884b126ca381408f400f869a11dc39e801b1126004401d87e323760b1c07286db2b82116c0248f3904b63b8476f8e55001e383a1a6c89300223c7c78c8e17001e3972072ccab0029002e00588e0807f515c216400b8d4a065c352873d0332006c14087450e9e1f8c1f6800b01da00fc1a683cb0772122433a80e506c21c8a072ca8f08ce1a440088295291202dca10893b107603dc0728ec516da394a072c0e503da21544548ad3120210221b0d41f0bf50d360cc803f0fc61abc35a800b179e46ec076874f07da1cf400d86a50fc200442588ec30cea0d3405b8111009e013449041118fc200442588ec302210d364d486db07ea11dc1a64111850200443ea86af0e7a1f34088890906c242d45478443089e1ffc4df42cb958a29b41fd8b1c807f004478f8e5d286a3a7a005c74f03321f8c1f687d50016509ca2b92d50859002e14087450e7a1ec4a0b958f0fbe0b2c352819911261d3c160803f08ce57042ea8a87001619d49a34a878d22004401d92571e72253c762834d236917562ea8010807f1cf43f181990e9e0b048dd86a50cea197c9a3803e8bab2a0cad98efe807f0a043a2873d0f621d3c0cc87e307da006c35187e1002212c4761892106c200fa181c893002200ec181448b89162a1a241c89300223b1476084831ca50c0e2ea83031d89224e00884fd09fe3d5a348d44f28a914f600880e50d223b147608483801e382a22dc0111c223bbc776800f1cad0c0e008803b10de17545cc8f571d520b7471241ab80223d6c7ac8e6d001e389a0ccc6a5035606620d6caf310ae2d7a0ccc6a503321f343ea882d035a123c18192ed082a10b622d842c86071a9439e81990f9a1f5441681ad091e20a43a2874f0fc60c0ca0f848307de10b2241c2810fc60d844908bcd11ae420c1de845a86071f543e68829105a0a04181442d82062a3a1a6c011096250920d6c6a50f9a1f54416801109621d3439e81ad25da4b541a681992a96197c33b84150e8a1cf43d886a30fc200442588ec308be00fe01f8975151d06b63e687d5105a20a43a2873d0f621a9414086a3002212c43a681990356552c33b81ad112610b42078483151e14f442a89e4951f00447998e61286a3a82216c6710cee197c21686ff007f1f5435787cd10b221546ca8d811b1e00fc6ba4a8984f60d6217ac7d50e8a1f3441482f52b1d2a1e76281551ce52a1602480471ced0c0eac783029507098c12e8ecc872347641a183911042501a53bc7930ade18a43d84a3d8f4e487a30ac61511b9274e18085f086ff0dfc22f490d93a624347e481cf208924360de81bb1f5113e627c84e3121a162a502cfe721752006854880093f340ec0e18fbc900320048a291da82a328140a889f92179177635888370a524cda198c5dd054a0cc4286820e927729dc2298a3d18b90f5649d83d49503215c6e94a7f8aa6529253ec81b11ca187a53dc7431d7529e637795a6922f1f243e7861c90c3245c43091530a02451a48bc503122d29de51e8cf0940b057c502491789fa14148a5486189fe141c8a4476f808e01147d547138e26245a102c20507d918ae281862a8557085c3b382aa842301a4437898310c2084438140558ede0152265c7f90e36132a537c5ad0b5635da4b9cbdf08a62efa4abc5ad12ad180e354878d2a190dce12084530f161aa4184880f14de4a844b988e30c060dca53ac81719b929ce6ba88591b8129c6635845319fd29be3c7845306124b04a604a4790ae291a535c88b106129a63c78a5694cb21646a14a638f0e295a52ec8591af1295e4078683240529566c088591bb9) (ReplayFast.packedGroup 6 0xfec976874c8e4b182c3f685ab0d0e215480f80ab13fe21a480b92c913924abc11592e317e5182e28c868710aa02ac6a6817729d9051e0bb87ed06160fec422814713621cdc98140eb8a3212ec24380eb0d02160c5f24591883e0f0c211857b1062049c0524469883e1c92050c6750cee028423481a50ce219dc2c886870cd2366c6ee86ff1932110c351878f2952295c4068ded0c1637fa334c23310b2407c43489c918d6115c531822b1b0e3664706868f0c174f6491989890b3223941bd8a168b2319c433a86770d0e1da428c864f10aa08cc80f895b10d2215c49789bb13924bb46348cbf0dfe115c96186a30456300c2c18d970a8a12c43df89be88d3028433a8677034a1a1c05086770ce2193c119901f10d2272423483bf1b3602ac37f88110d4646742cc85930e4611c43938ce688d319dc33880a10466407c43489c90b561fb442a80ab10ae115436386ff045632fc3518d970b32164c39340a1881e028415cc4592625028633a86770c9e0ae405085910d0e1df42d5860b0b561e1c42a8d0b08d2332a305c0ab18ea332440883090f1e28b22c8c40f0b221a1c2d5901f0c1602ac33487118fea1b1a305c8550ebe1e1c80f88691392256ca9d87bd2a1a0a0c33345918b221a1c3fa85ab203e182c36380aa8c17407c43489c90f0e2154a9d919d0e2116462c8866914c6215466b40a18572197c33886750cee193c3a9874f0e9a1a1c20786710cee193c05080ab18fe204422a8309266a1bfc4e389c517ca49c478a836d0c161cf2050c51910aa3204689845710220c2499a89c7138a270c9388f1524420db431c873d02e24e6c050474f8ea6550c3a747539b4e21546d2474f8e9a1d3c42a87ef01564aac36391088e9f32046898dcb10224cd42d689c3244244223a6ccd110aa334a333ce0d046a16642c9868f0c16028c3ee86670e8f0ab41f647459c1a1a3c305c5990b2613c43ee860a88070d341e583c90c6d0d36535849e8573103c41c86770ce219d418c842325aa0d3497183c30af6064c093880b243610bc41883ed05721bec052874b0eaa15e45f2868108063b2439e92031b7e21546de473d9bb621546ec472790321c52391c7f5087a0c242d583d387a6480a36dc8591ad11b461648bf28d8f0c24964453b8df614ea35bc289261e1f0ca86454b8612152a35accf904823192359c13719fd199e08390e50cce41b2358c489091e0f9a0d1c2a513420a040d146af82ee2572005c00b14ed1a460058a3c813f002c04f46298016232a1a8c00b06a10e1e00583868c2f002c36845fb8016283a2f4c00b11a5179e00589428baf002c4fe4029801600a22eac00b2925172600587268a43002c29040998016026215dc00b05750f9600583e4855f002c15745bd801623422ddc00b2315165600592308aff002c2de4579801618a22a6c00b0a99157600585e886eb002c1ba434780160d1a2adc00b0c2d155e00592128aab002c3ab453d80161f9a299c81b0e29148e144916a877f1e1c42c83be86db0b5412086fb00ae0db2249c8571b1215e46c5449190ae0cea245c8551ba1120e42c8d8e88e31e1c3c58dfe88d32044184854b2339116e1fd894488a328c4a39443b8e861d2c3d6411d801602ec3c98ad7023910b649c85c8823b14cc53b811c881b549496143bfa33a33fa1cdc00b1fb6524a1c6c40b0be50dde5e08c711612314a1b5c3fb2b510d863c788c8869b102c39243318886268a181d48105e633ba102c57f05e610341468205093d0bd611588c90f1e322216ec9c30a3253aa163cd1f1bc237dc64692190cc10b166d88d0b08aa1b72160c82b1a110ad634394e683bf077c7e881cb038e3ec20efcff921a50766631845119ed075e2218a70838328840e081c7207507560eb81d503b207340ef8fb683ab075c413909303aa3f520ebc2b50582075c84642c18382072c7df42b5904e432a156c7d10f4909be42a8db918ea33243638d4284a7113c2218d2c846729540d5c85710aa35fa0d2ca7310ae21546b941a3866226820d0ca2705dd06662ed85ba82431dd43a941138fae0e6a088c40d13a103961398376816f1a3446240a3922e165204ec2c904dd01e640b843a807f155403c401b877e08ca009c67504a50036132800c802311840ed400f87fa179a005c00b0fc21f3400884b12a561f544148013056a014c027801b0d2e11c4007401b9956004a007c113001d004e009800b0faa1f34090882880271f543e68013105900566698ccb09763382009c7d50f9a20a400589fb0e3e02041408011096206842ab80e50e7a21343ed8523112607dc0099529002a0b1ca1d834d0356210c00d80a31b4d005600581f701ca00543f186af0d6a2f3c0cd8189016e15740884013801607dc0d080e5002a1f543e6882913f643bc14080110962155c39e884d02da224c3f0874f0d5e1ad401f82c5045e066400992ed25a6187c3ed85230022117c0818f331e6e38643a38e8080271f6c2918011007604b41fa8f7500263c7c7898e7d1da63c9404e82630b9e0e320ccc7e303320d3201fc00b03ee039400a81a10faa1f3441489fb21de066c0c4803f002212c42ab874f0e7a0b049a3846883431f543e688290502002c0d0849513f61c7ca9480e5031a067c00a81a31f024bb421641a18faa1f34414828101ca1cf4424800b0e9e1f8c35786b5033e)))) (q (q (ReplayFast.packedGroup 6 0x1a3c42b8361118d009e34781208037119405d948908d2006c44383650e1e267c40c87cf07921ecc8f5848f004e00ac32592c7058d006e34081970fda16ac340868f0d7e006c3be80d90f1e23244e289c3244245cc8b387331dee38d4267401b8fda2bbc0f994f50035065e2c682db16122fcc62a81971a750b6e6038c17032e2f0a0eccd6d17fa32e45618d888017028400594f28243550c1ac92a4801707643498681001602843cb865f02420b6c17ac8870e1e267c3fe87b305ea20c216dc46300021ce416d41218242028216dc85705b50efe3b5876918150b6eaa28cf915fe31946c58bfd10220904142910d221e42c48f782db21590d6642b8a6f1afa28c488441d98d26002c05081d9110e1c3c9f3899f0ffa1ecc418877505eb4b34a4a41d98002002c23186930d0202843cb86710cea2b5c347812103b20d6420a82f486b31fb42d5835901b21afc3be878f1192215c4e18cf51ade1c2c659435995de215c1b0841112e50bd69fd92cf257e064c53d958d1c3d07660ec92a4824304849ef41d985ea28e43c7913f10d2215c4e481d927b50bd66238455077d0b566388c87178a2b0c61d400b8142103c33a8597040a25ac00586810cbe19c43c98ad70d1e111491d842f06b20bd44e3847324e2100c37d83e71a0a31c416a8db287cf0f9c8f68d1b05aa37ba201d537106110061e184230af6213c41843e7990e2f148f68ac30df630ec1e1883086b3367c6878c7b1b9e373460986bf0f1e0904142801723de1144666420586ca1c3c40c87b30912081206ccc4518e6281c61c401ba03e21a44e485ab0456312c3638c3c801703643f685ab0d261a04000840f014202ec3cb86750c9e1e4c56b868f088a48ec217836107ce1afc3c788c9138a270c910916724d2145439981711dee4e6c183801b07da1d0c53d800b11aa122437d83591d92331c1848d0687cf31146378c7325ce1e2c18383090dba30e40b883c30af64e6cac6835886c3407c43489c906c2407c43489c9119208ac3988a511136323a06cc693081e028433886750c9e0362102c49b09320be41e589f510521f4421d83e6832f1e3c28c86a90456271c4e289c324e23c549108e8b221210045f041118222065c10240d98d021e4c56b868f2476111421784031b3a31b46808da3180e368435f85ad04820a143f580d923de330c228c2d90af5111624d849905f20f2c4fa88d50e861ac43e887d91051100e1df878f1192271c4e289c324e23c54910913f221234346e384018f8a0db21dfcc7d08a231e210fc21f06b10dce2268c64858f0d1c0d742b59a8e31ec4b18ccc84df09bc6b58c611a561a1471a426fa4f651cc6974235882a17ca051c3f7080232ba050c6770cbe02841378df9090619dc32f80a104de19d46db86711ba60ad46ad80a3138e11cc11a881d077227bc41686fb0ff247b46f942359b6e356c05189c51e2a271c938844f1bf21e1c68f8311046a356c68f8311089e111211acd1f10223c54a788de106de16a41ce83bf10621bec16340a3889e37e43af878727b6378440d92dd19b6028c68f83b913de20b437d87f91be6158c8f68c27123a10844cb849f05b21e8c2c18e0c814737e43c3844f27b6378496e8cdb061646743408745046a37dc0518df3025e1bf44748c8c856b19dc32f80a104de37e4338840f0572347c22a82b5138e27148f992711e2a100c351859119b60c241b98445991a0db43a28df6880719dc32f86710d2638341b9cf15081e0ae468f8dd31bc232342d483bf1bee1eec1b943bf9a3e4b8c9268cdb14ea37ca1b9cc8d1bc2347c22a87871bee0b1c1b98991222a1bec66d8979184d0ad615c8d1f1bf21e1c8ce8681056a199c351828d08050eb60bd887284df028432f8a330142197c33888551ba219d46da864f04de35641d692ed103a0ee44f78cd9105a1bec1fd87f92b5237c21d6cd59089e1da46ac8465191611a403a8cd884df028432f867110aa374432786ff0d46103c15c85910156336422a830904de271c4e289c324e23c5443392c3184a0a34645836d1bea0eb43338dde875b16a453a924d1be109be15c80ab0b2616643ee8831093e222c645828d0f1e199c3308dde81b30c2422280d8849f1e5490e93d909e2093c2df85268143197c33886750cee193c050826f075a069411985ab077e359c6cd9071271e4c0405543bf8d0e407c43489c90cd20efa1d6c26f034a09bc1d682330ed2215442b92ed1a6e051c65f43ad8c161a1c42b8855203e02ac80b8d3684df09bc3938d450586369c2d59071075a342c4af92ed24ea332c185930f18ed1c9e13787270e7a1a1c80f886913921d346b3844f045637fc97683b913de339c18786fb0fea03ac6fe474d8d0e407c4af927512b61e1c3af874d089e1adc90187b710160ee44f7882d0df61fe40758c928e9b207497683b913de32c441686fb0fea1fe40758d608e7b14646a78ddd02ee1e1c3af86870c72256c4af92750d6e3202393c5190e4a1c9c6b380ab202e49ea393c5190e4a1e1c4f3868714c6480c408880d1a321d1469347259a9e344c0bb94ee84df1c9439388551a86113c40e92ed077220b43fc826e8e4f21540558d431b4a204436c47258e4a1c9c34387ed10aa407c4af881d25da0ee4418882d24ea1bec3fc80eb1922357c1ec8cde8e4f1da428c868710aa35340bb844f2356) (ReplayFast.packedGroup 6 0x1d60ec81f3042234f403a83fb07ee0ff46628d6b2a6a302203ac2111a7a07cc51f80751b521a1c0bb9005234e194c8008d9c80eb28fc0fb82111a7a07cc41b9001110604846ce8dab181201d4662830b128252b203ac41f076601d2108ca3f03e608160fb90e283e728fc42a8daf1a06204459381f3040a0b64637859704224cd4340896a842321546d78d0318120a143c78455138e47cc16882370482267c6d6420590aa36bc2cb8c6f10aa36bc3d986fb10aa36bc6818455164e176c007870f0d4236b434092c483e72154a678dae83b321546d7400b829604240054199836a06cc07192d309e5065e2278687136d05a618d821e823b0ebc1c84115904251f2088ca4b10aa03ae42b8c6881b3163c3a18675262a4ee405e8d170abd023e40794a8801f003c05040799aa60fec66a40278d0e1a246ef400f801e1c3c000808f27ce1d0c013831f1062255497b4027801e1c3c000808f27ce1dd43ac88190f222aac2a485cb13e233ec327865f13de1a8c4d4884510ae1a3c4d89195248601e41378026811f16942d18885106101d640e87fd0baa275a035c7d10725006e40e87fd0baa4b2a007c00f0002006ca79400f801e08f2013cd6d1a621da401380748037197c338881d25da2aac00d89ad0d0219c433a864f011e0c7c035841921063e540b8842f10ae35f46b482dd045501ae42b8d7b196a35f46b48bfb00d6318a047c857196a35f46968c63101a116a03ccd7b196a2bc4696816917f5006e976881d155619d400d8079063e1a0433a808f0eea10648418ec71f2a05c4106842f24d221a44e48857045635c43198d90811f0c7c340849110ae0fc40478bf9080a32ca047c7630a32407c43489c9011e1aa43c5822b121e10bca97408f997a36445618c0080f312443408891203e215c43489c9020608ac4618cbc80870cfc61b401ba5da207455586810cbe19d4327801b063e010c3ba84191d8e3e54106842f10ae362c6c48d6d2aae08aa021c85703b1006e522801b0926009e21b837280370fec1fb8cb8801f0004050865f0ce219d4327800f0d02006c56b90e3024227c43b1896f01b20ad4422844f136205dcaac400f8d1e1a4c00080a10cbe19d4327868100362b5c1dc89ef055a1bec3c9923b0ec6438c0078043085e009c03c814716122f5203ccca71a7a2fb45618d50804f1d8c013814716122f445348bba804f27bc37d8bf31026009ca548ca3081a2fa2013c02706ed010e1dc80bb0fda4c4c9a8849d07e2284c3d4884511be15544d885151d65003e16a89670fda03ac225834b001e26c43e09163067d002e96993dd239d000600580a10cbe19c433a86770c9e04440008dd31b4e344c6c08519087a1c9434380430ffa4b3c0b8863910d2272411588871bb5010e00586770ce2197c0008d13022236040508cd31ba6165c56b8e0d1bae372c35387f300f10006088800b01421e5c32f86750cee193c0008ab91a3e2af4685868703ae16ac28c901f12b62564434892f127e27241158d270e1e045c4cf88191062136c378827315561ff41e68d23193e05343b284bb1136121ca9686730d7a4c942a284a3011e141c10a811501b60842000c6770016044422a881101421e5c33a864f008616ac08e87fd110e00042cb8ad71c1a1a8c3408199032e36fc967878b02e20b120ccd2030e621e2c6fd8baf1135047622a87970b2e2b5c70686a30d0204740cc8ccb1b7636c43fa86a700f1066640892030e461cc45488a8d1136338208ec5ab1aea3304388901e80870284088800b0cbe19d433b8db72a8a047466d87fd110e37dc0218415259e064c2f98e1f078a0f1c10689990d461a0456b822b2aae37ca021d5450085047600586770cbe04446c780a1102219c43fa83090b2e2b5c7068df31bc21a9c85c92112641010e6fb8d5b1b1e11746468739048242c423b80428223002c050865f0ce219d433b864f0222374c6d38d130a322044343872508aa103c6409335138e27144e192711e2a488488487c50b2e08141b68dda8223028400d80a10016197c33a86770222347c6858687203e257c93a811d19e6103c2cb8205189e349c40694a8823b3cbc9878c4e8223028400586770cea193c40881110b5604742078597040a25ac4bb86810332332c2a5953a8333204422a9202823b16ac0cb81210239065e8388d44823b204423289e7033225ac3408ad7203e480c4ad878f08e631045e584a11925044640880a10016197c33a86771b6e336c08e840f0b2e08144b589770d022b5ca9d8df30222271c25d8911184d04766ad811d184e04862108302823b11542b18ad71be501d66328075197103664f48beb07f62f4a00dc41f0801002e050865f0ce219d4327800b0036036422f81210eea040c4d685970d464f9c56b873927ce215c6b68d891b1612ec35a811d221504864d687ed10ae33e4698950f17f9036697e94cd01b103ae605813906d62f5a06cc3bf098e0ad43f68ad712ce0b543dc8075001e2f5a013c7ed15de03ac90181390f16236a00dc00b014253cc32f86710cea193c349801b0206009c3ba93e701b21a0456b868f11aa1afc37d8857024233d46b583d11a55048690184870f1e319a06cc68110ae34b46318cf702ee1b5c83840278c9e19d4338865f0d26006c17a864f0cee19d4338865f0d26006c08180270002040c340879715ae)) (q (ReplayFast.packedGroup 6 0x1c433b889d060a216440f8677228a227401180730c4e084c57584e709a60b9c0194185962a06145dc8215042654844018add08561ddc5458a1d173e10cc52c418590ae2c520acc05503fe06140fb81f3177205649028b5882b326e43478b77101e1a345c6868100a601340ac801f0046171c2e282ef151617ec55b86d92ace2b72177c6530e022adc22c8a5908b62b720c2c1ff00aa07dc0f98bb9240a2d644dc868d171a194c0c241ff83ee07cc902885516be298422b89b90d1a1a3c5c98b7d14c6477c5a041f380de01b400f84250cee200c8cb91a503432274447411796ee2be442d8b7c80ab0154029804d2a0e1d5408b845708aa07fc0488a2a822f113c22b8a2e80ab07cc3c989b90d02015442b8053022e11a402695070a52068437d82ef06d61a3c22842ef80a6045c42b84b908a20eb458041f385de07ca0ffc457088628d20f9c06d00a6013403881ff087e07cc3188b1d06b2068426187932a0e1bec3d8875505f60c6c5308ae5087210647a88a92887f07fc6908a610f26498c91d8b41144a1db4142804d00a6541c26187930f620b6428a8453022e48a45d841ff83fe348455f83b90cf107fe31881f300a6013455f835902b206844dc879324c6541c33c81ff0d0214a45c98a610f1a2d041ac802300e62034901805506a22d7c26986710d9d0d660298117176107ce21f8359088207cc243443f94c210fc58e4487946a10dc517435988ae28d218dc2d9102a01b40388a6105f60a243ba87ad0df60c6a177c053022e0bbc2178023009a01cc0d092632a0e1bec38b85150eaa14a426986310492121c5c98bb106b22df41158671138617bc36786a52442061c0ce83ed27e205dc572448784920bbc026805303421bec38b87930956541c2948117085e215c234845116020dac246920488d3013402995070a2a498c3c98b3515d61aa43c5822b2476270c51d8e8b140511463b4845117ce2dbc91d822b1486282c4e3845d850a180a228d13f101e21a44e4885304561e3c52942ef80a6013434082ee86ef2d045c9901f16bd061600f801d009a013c2dc81db0dfe0612195c79525dd093e979923304ea0b1409f8637049d030607780c085c713c491b42cb9ace339c1fc8c3085171fd49df40a38f1e4f6a021c04308c2028a021c85700860fec165885508ba34da051c28b00860ddc42c80a285170a2c1f9830b18d6197c9c8917b02e22864407868905e10a2e1fa8cb11a722b94346865f0c8e00ac145844318be1e3c2f3865922f245ec6b38d4f0b4e355417187f5101e4f6c344912d138a3cec9938ef7025a0cac81043f79122332a1bbc3f50bce0a2c1bb8a9309990dde02183f714ce1332021c3f514da010c65c845106ed11761fa84518bce0a2c266444b8a6a14f21bbc37701450dd61ba882c86ef215466041b7a5a606da021cca119820fd4892889106ee32d493d88691392010c65b8855049232fa021c685101e010a1bbccc107ea44944488ca106ee32dc342947310d2272442a844f04561fec65f888719790dde3388cc106ee2154051cce7014632fa222c31110220bc2181c1770b5a0c442238303107e191221ed19b0f2615e43e9443ba10206ec0e190a504063fda214d0cd1fea070c83e442381421a7220ed07503764312208c2c713ad1036205831910e90fa6083916c86931b341a486170a9a0fa2201c7c90bd901de14f80768803140c0b0887087d706d420e81ae87cf144c33543cd8a82161c49b811a878b4cac12a43ad8ce245c20fdc1fb0b290886233932683f71064146897f03f608840178fff04ee02fc3c08749002619d40f891dd267907ee20c80bf051a07ec88e4327864e05ec84141fb88322464906828d12fe3ffc13b80bf002619d40f88589036a13141d641f983f607e404443bf8f561a921c9c65725b50ce680f8959127e54b419c86bc852f13cc1f18fec84cf12ec3b286a7203e121c339952d12b62564133892f2a1a24fc14b86bd14464d8a124c2490e0d0dce42b8da68493206c1b986d30f9e0924418839310a2168c514868f09d255021c9c3730b2e1eca1c8c885027e29f21bbc59729d10dce347871f06da1c842fa94f286db1a3c162436b97062e1c5a5955f04550d8640a831a86b32e945af8b93090e2d021a5d26329be1c7c39085f511e90bd62ed82f4864b1744312431b8f1a09049044303902e18ea17ac00105bb0d3435242db80021a7a16ac5710d210b1e48485d4856b1ff43d082b4858b013c52742b588164c5a139d08324c20faa137c1770b561a1ca7c423d9a4215f2108c21103b2468411e8cf504de35a433e8273228a35ba139d1a10c6235cc1ab8cb31f3a2fe4109841b1a5611242b1426fa34233d43fb85a90cee084c8a2905507e2106c6b78bf9064a34aa11ec2112342076410a823d0c6235ca11ed1a11a5620743fb823d1ad23e7433e835717f232cc1fc830b228a262c4148d6f073a14ea11ed1a11a56207440785a923421fdc33b8213228a41541f884291ade147c5fc8cb30d4e1fc436142118422085620d8212842308444018215043f21643188cc8842b110c0ec8859042a463c10f88f921fa18c4607421f901e19dc8a2951b1b4a105c6dc42159f3a19f42ac8c0f228a158c6dc42118cee2164a8d8d4283e7106c7ee41d983e636bc0ec88591ad507ce03a86311b61076603a91a11b61) (q (ReplayFast.packedGroup 6 0x23405894830a6215047858f170a9a28541a343eb833638521f0c1871d390476205811c87af2164607410f861e1c341e1810e8763028435243ad8a36147442f41478ca6051a1cfc6852a990e6e143830b0976128436a843112ca11aca0843958d0e1c021bbc695000104662f881190bdd09467d2814b02921c242f885ef005a021492341038206468462f837704a231721c8c59705710dde08191a110aa317a081cc5106ee0e5462b868908c2040c1cf8f3d18a20e4462a88590736317462c877108790e7e346839518ae31440818c59073631541bb839198a215641c8439b90ae317c3138c5314ae298c3c586d118b90e5662882490723216462e437790ae317a147c28f0a5615521b9d2e10c72146415a436da67606d21b5c3170ffa3e942ea8385239d00a60b2802907d508961d8822506850bd641185d6856b08f415a86da8573003c352410f8ff220641eb901b061e1b4c89492370792529408742b5847a21548d08da6847b0ad46b4823d056a35a46d28da703b6003c6d282b5096a35a215ac3731b4a0ad412481d8856b17e4108425183b6003c25a423183b61a92114c71d045208c200bc2b504a2005c6a382f51af20db415c42f5856a2a0215ccd0f083e0daa15ac2b50c62374215ad1a114b9094615a8dd304a2194215ac9ad2342005c6a3836d1a1e0dac15a82b91ba2076c4f642b9a3420dda15ac0172342351c1b68d0f06d60f0c1cf8dd284a30e546bc86771ba6003c0ed848a802f005c1c88212802f2a046bc80171ba6533c245411d8ffa20e4048932d08b20ad41d982910736047200bcdd3075a26b460983e1199a094420287ef0696367c3b58c7b050a0e440fb82b91a1e0bd43c78309073a0f241e5801711ee01bc2978dcc87c30e444d692ed07860bd2128c20d042e09446e643ad8916374a1cfc2f509150e5642b88591ba63f746e84391881e35e420d8a8086ef21546e94117822e07ea1b6cdd318f611343c7848b25da33341ec927513964f6c1248dc286d7374c6668d4707f6204442a8dd1049231ecaa18944849f13c4347824f0c350d6640c85ca868b0fe44a242a790320a9c0d0898a863b1a5400740118022108a18dc01107210bd600882f485b7004416d41f9802207e20fdc01103f50ad600882b48003004400040a180220282007c011001d0c1600885328603004438a42fb80220e7a177c01113a50b9e0088712858b004431442c18022531a014c01100510a5e00883948527004418e41ff802217d20f9c0110c69077e008863683b700442ed405b8022016a01fc011007d06c600884cc835b004423f41a18022188a009c0110025061600883e082fb00441a24159802227d208bc0111279030600889de816f00440be40a58022201a044c011052501de008853680eb00444d240718022167a037c011133101b6008892c80ab00444c34053802225aa028c0110149013e008925c809b004444c403380222212018c0110a4d008e008830080430044018401f8022022200ec7dd0023007442a8011003e0074019858f0b2e008452c8b3b08ae19543e34011803e0074019858f0b2e00440fb804d009e05c4326869310aa13cc32a8b3a803f007442a801d0066163c2cb801103ee01340278b3b171a197c34686590a8e195c5ac401d804629843c7801f0042203c008845710a6270c00e8ae522e6271c01985971772163c5a0875f03ee0144026804f0d6e2e4c3468d4112da1f943eb846507720e5a00ed2210066163c0118b410b2e2ee4010880f003e00440fb801d009a013c207951917260ddc28c85ad27e219c41ab81710c9a2a4c99681b50ada159455f80c1241a1c2c5d2402186da008c5be80330b2e0082011c1850021008642a8b76803f00441b680330d02007c34185970b022ddc8d8885516f9007e3448681002207dc1b6804d009e2d8c32f85810a8e46c403a4011803e004401980210d32008a010c01f02b200cc2cb80208047013402783c0803f00cc34b86930b2e163c00f8021949a215c03b401f80420044019806f003e0074401889d025a03040d840218066165c02a802300aa0082008c053002201da010c81f16290046008864f006601bc00f807100da1a5c01080b680db0044327815880a70044327806d02b2014a03ac0330b1e045c0d080750cae0b145b186591689068632a8075858a01d208bc2c516f9014e029803280e748849f8406d8d1a004401986970c9e01bc036807100e6233401080538b2e008e42c885717710086037806d003e106c401889d247a3e444474011804200cc34b80230306013402780210c7e0042011c02100de01b400f804d009e01c403988cd0046076c1f1805300ee3dbc7c88803034101de019881f0b2e2c52029c04d009e076c14b8053009e11dc42c885713c2084c5be82491771008e34980328043013402780210a8e064c027804d0a8e014c30d81df00ee1a2416086890046013402780730cee19d433881ad09a2174c2144077809e01342a3867717ce2df2010c03300a6013c0c58189030e063430d81f300421a1c5b185970b0212dc08b402180a2008402780712226421489e8f97206601dc5f390fb16fa517c42541f380a6013c344908522a217fc8aa418583ee07ca0acc581108d0156338805300a2008c03880732a4215648ad88010e764e74150403380aa05640c2881f00da) (ReplayFast.packedGroup 6 0x125415d400da5a6396a004cf1701be1aac354879b09f1001e0738e3b01e23ad40b380031c02072c79381c91e0e0f9424487fd245d000e0018ee30012059c1be8f07000e3c2c006825904c209747948ef1009e03c407380b31d6900360068e5b006e001c785800902ce000c77180491e3a0d8c02e86ad0d561aa412388c1117e24a40318279017e3bc40648f170a0621c4066887d09c63c42064c50f01ea083a05fc00900c609e41b186ad0d52000c77182471176003472d8037000e3c2c1be8f0700923c7402e85511e2e143c43b820f1d6a03a4059c1c91c75018e1b186ad0d52000c7718247117a22cc0038f0b0012059c78e86a71da212f414a80630a06141c78b8f2900a20a04778817905363852031c3630d5a1aa40018ee3048e1a9c004800d1182260c45f8e5b006e001c78581670092017443880cd035a1c14794400d800e3c2c004838506f2000c77183631c021ab435486a701fe15347ba8f7706523b4412d935a800f00241be8f0702ce000c7718f1d06c61ab435586a90d4e13fc0068e5b01fe001c12d826104ba3b447948ef11eee171c260891b122622fc48f824b059e38ec46b850d1e2213942fc8144801b3c7427f800906fa3c1c0018ee306c6017435686a90ba601dc48d8905117e2254123824b04ba0b3c7788e3b01ce0b4c031400980063b8c78e83630d5a1aa4781825f048e22f448a800d1cb60024785809789fe01da004cf0300063b8c12f83630d5a1aa412388bd1166003472d80671da2457478e88c1130602c4794888d17320174288867f0d9a086414a802f09aa3e142e38531017e046c70a80090165019e35686a7066a0872006cf1d1e060d8c35686a900063b8c12f82471182260c0588f291176229c45e8b991c02058c0038f0b0a2200347ba85e30bd60e1c78380671d6a061c0cd8e9d1c2a00d404b827f04f63bc40648ed0812f0d8c35686a900063b8c12f8247117e012478e801f10ee03342008f1680cf0174236928d03da3bc4066827f009d00361a1881d0691001e1b186ad0d52000c7718247117a245445d80491e3a017435586a7007613fc43184c10b9e3c8c0cf81a91d6a035c70a40039e3a380435586a707020e241c78f0300ce171c00681630a9a3c2c27f84c1123625840588f29000614d429e85b30ba9000e78e83811e06019c2e386a70d560e241c78e01001a153478584ff0982246c4b080b11e522454482803b02c60e2c783805d1da209940018eb5000e0334034804b039a055478886131e4d001e13a87df07ce3c4478b804b06b5000e02e819f03363c8c70a8007000603341f38f16801b019c1c58f0707023c0c1c783891e3a0d8c02e8e5b22ba0034475897d012e3c2c0588f2904ea1444a818ed1066a0e944e0846d1de23ad40b280f1003d02c635486a704da141c382409780ce12c4772400d9cb6171c7818f1d1c021aac353888d116624540068ed10402478c402853d0046025c23e8f0a812f16cc72d8f1d0bc23c8c1048e9d020a025c0dc406787163c1c1c08f0307123c741b1805d0d521a9c0338f2904da141c382897d1306258448a88f307560ea4236846b06523ad47788f7502ca03c41388e5b003e0cd476889d9056e385403b8f0b0a12143c7888f1700960d7a03bc6ab0d4e174c260406787163c1c1c08f03071e0e241b18e010d5a1a9c03380b11de211ac03b853d0bae14d47ba8ed11cb60e9419a882f11d501de1c783891c021f3c068815b01623bc4033827507163c1c1c08f031e3a0d8c02e804b09f603b478b80e100ee3c2c254936b06863b447ba80391cb60cd4a0540ed9e3a13ec025805d0a2621dc75a80dd00ee3c2c99f84a926d614c42a98ed11cce3852068c0b11de2019c13a838b1e0e0e047818f1d06c6017435586a90bf2183c788804b09f61394493891f11e227041948f751cb600dc0ab85511d6a3c5c2898876816303440a0813f00a23c5c0af860f1e2202c406a80db01d9057e78e80d1027e014478b85030bf2019c13a838b1e0e0e04781838f07120d8c70086ad0d561aa435382f50a7a3dd429a8e5b1da20cd410e88b11166247c47584e5074a3c4423687df01e23ad2068c06707163c1c1c08f03071e0e241b18e010d5a1a9c068853d0bae14d47ba8ed11cb60cd410e88b311d611bc1d240d1871e0e2470087cf02160344058815b9e22143425640d1871e38040688f1701be172475a40d184ea144c43b8eb501ae0344076ce1501c638ea058cf1d09f6012c03383811e06017470086ad0d4e01dc785852106863b447ba80391cb621bc19a882e80ef3c7427d804b06c6017435586a70076518403488ef120a13042e983a91cb60ca47ba406784ea0e0478183891c02017c03380b104ca09a40858ed11de208042908fd71e16056c03b89d9045e058c07680810e320bfa0adc7cf1e3a017470086ab0d5217e4306855b027e3c9c788805109ca3c5c48f84e10f0a24d42e98f230b16396c0cf8797014101de1578077095d03b635586a700a2007c78b80ed1c2a14fc25f4155837e4c8c74e40b19c02097c13682651dc63ca47688389071e112a031d35f1d39017602e8eb502be3c7202ec05d1cb6056c78e405d80ba4b4c73d81551e39017602e80630d5a1aa41b18f1d02b605540b08e5b1cf63c0c0c380ff06f20e041c28e9d1dc6091c45e8b991c02067c0cd8f231c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x14205857a800b07dc002800d00750146227826e809f262c3bd404b87060392023d0bb208e0d9c857403b80020efc418400d800a07dc006802b80021a92014c17f004100361e582f700dd001605d82f9077220740068edb0f9e1f4441881590e3e0c6c4d5813f000a0b5430e400d83ee0bcc006842f090a00a40158883040a0ee48d08597106228341b282b900a61bec11b89db0d0225dc42989c724e21b8c5f98c2f19ca00de2b18dfa805300342428205103a0ee405d82f305f207dc163834b05ba197c41887a702b21ea404c80288057220c40e80bb0ffa4b74208400d877207dc24c841f077207dc24c83f1103a262c441820501760bdc17982f923420b644f786fb02b21eac387830d121204fc01595a711be1a4428a82b923be014c352865f001a1a044f2897713b600d44299203138e32346ad94fd1be500d66658d45128a31da016c051106100ae3e4806a801b375c6a78cd30a16306a004d05b21f217fc87b400781421a7a002c20714f1000e78e80070012396c00280031cf601740068eb50d2e1a647938f2303ba174471d802b0ad63c42004c00500120f8400280031cf606ec75a81d30d2e3c9a015c4fb281200b2003c0050006001c73d4009801a3ad2003c5fd0bfe3c9c2b38f10800b3c740018e7b000e3ad400280f901fa0f8472d40059e2e001c75a800900563a740028e5b00ba062470a8035031a3c8a01ac0db0a0617441e6402b800a396c28180031cf6074c793869528da3c8a002c02b00ba00144a4862a805700dc01a83eb1cb500260038eb51e2e000c73d80091c76073c74e818d1e4601740c38e5b0ba20f140c48e148013000c73d85fd00763c9a003cf170a06000c73d80471cb600ac0018e7b01f200dc02e800912a6070c71d803b03020c942e38f23000e3c2c0018e7b125200b478886752949011e78b8503000639ec0dd81c31d3a38ec0c982031e463bc40c78e15006a15041ea80088077000c73d85ff0aea3c42016c6ab0d5217fc27240079e3a1a9c355800709fe13042e78f23012e396c0018e7b03263a740cf81bb1d6900ae0e38f26801b000c73d81c3038e38ec2b78f26800f001c75a800d09fa13dc78b8f11000639ec0e1856b1c7500360038eb5120a00ec004c0031cf6011c02e81bb0386071474e8e3b1e0e080c77880dd00d209a412e826b04c63c0c7718f291da208041bd91cc800f244c01d80071e3a174c0028e5a800f241444a80031cf6001c0868e5a800f244c01d8005800639ec02386ad0d56066c0c38e151d3a023407e885e8007000c0068003000e0fa474e80fb000a3c2c02e8f1d0ba64df404b40079d6a3c7400192d31cb60014785805d09fe174c03b8915120a252c44a8625013617e4027400580064b4c0038f17000a3bc435486a70012475c8b68109009624e445b802b1e5209ac282879f0e0500ae012802b005a396c700805f1e060a4c134806704323b4202fc5bf06a1012e4a780030012475c2fc80071e2e01743158f1c80130014778805d1d6a002445680b48013001c78b8f1d124a00144d78ef0800f3c7428780051de2000c02e80091d6a0374003806125a6396c03181671e0609a423c80930aa6012c7888a7f0b8e017c8738ed10a0e286c794404b81ba012c27d82428127002400192d3000206e2031c00325a6007c87280ef035d018601b80351cb638540b180ef003d001e12c808300fe002475a850f000a3bc400186ad0d5643940a1814925a63a7401280f70212396c00380371e0606b44198f291dc6141c02480cb02ae38ec049885e8013143c0028ef10006017435686ab02ca21dc1f480f304b23a748eb916d25a6009407b81091cb600dc0038f03035a20cc7948ee30a0e01240658e3b01a6024c81340079cb6009412c86a90d4e001c794827b07ce3b44771833526860b340658e3a800f396c01285f91d3a143c70086ab0d52141c058897b12fa247c44688b309ca08240338f111e463b442bf854f0bc9001600180070a1e002478180051d6a059443b805104b209dc7948ed11e3a02c44be88b300ce0032002c0051e39013e3108e9c800b001c001800511ba396c0f380011e461744027405f84ca019c9ac8124809f017435586a90d3e159c78884fb0c5a252448f84e2800b001c0048f03000a3c72004c27d01910016003850f0012396c2fc81e70006001402f85071e52014409e804e80bf01741928062809f001c0018e0109f63c4440484a50ad23c9c7f081cb0af238ea002c0070a1e00242fc805d12a225244a688b912c2247c45580b11e5201443d5800500c208840f640059cb6079c00386ab0d520014272805f01ae3c440338e15094a227c76840098bf203d402e8163058201447818f291e3a141c21680b0800f001c7818009009e17e475a8f171e3a140c06f800325a6001678e8eb50006017472d800500c700047914005806e174419281811296253c4a68005111a22ac92b811f074607b2027c0091d6a013c71d8063020e06f474e40638006052a027c04f1c2a025430c404f80062374004814b015216ba004cf1d01e205940038f031e2e017428180090ea2007c771825904fe09dc0248f291da202c401c898312c201a41af80d51c2a512c71d40098a06059400186ab0d5214442848f291e2202c44bd891f296d001e0018e0102ce09f400381ad10fa3ca478880091d6a) (ReplayFast.packedGroup 6 0x6458d41a7803233fa0cfc01919e5067600c8d1883370064635418d803232120c5c01916f5061600c8d5483030064658417d80322b8a0bcc01915bd05b600c8d5a82d700646f041678032339a0b2c0191b31057e00c8d3882b700646c34157803237b20aac0191a51053e00c8dfc8293006464c41458032366a0a1c0191acd050600c8df8827f00646c7413d803237fa09cc019176d049e00c8cd6824b006466d412380323302090c0191b81047e00c8c76823700646db41198032342a086c0191995042600c8d44820b00646df40ff8032304207ec019184d03ee00c8c2081f300645fb40f7803230c207ac0191b7503ce00c8de681e300646b040ed80323772074c0191b01039600c8dca81b7006466940d78032353a049c01901b6024a05aced71f4a4572053c1db0169025e04b80a71f0e0a647bf40a7853e0a748744097a1e2445c14d8f8e80ff1db422e405b8b521fc44f5404b93420a941408a1e808319942de832306420a5a011c023292100f6185844f07b5008e10b87670fe60a1c1fc830b11f623e423988e711b245bc54a953f00820d0428082690eb5006640190ff106a46843fb8627003219bc7c8855923f6046439d87410e861dfc01e859d0d4a016c0c882150246069c03f93e90046172c40e86150ade0dfc2dc40238a262094a0d8185237e03a47e380a70042008c93e804b0df101fe00c866f0c4e43fc3fb8119234200f435282151f2206442ce88351316239440e86150ade035c2dc405b82d6025c2e6403d833a3e4201dc98b10624f5c20140198c4e200c87f80190076016c01e863110b236e202dc627043d00f610a803b0032189c8c78631042224c437d83d7057e299201dd0ff0c4e200c00c91a1196635bc8c7821517f234ac227856280334684401805b21fe146401d8019042a32d46bd8d2d13e6463c3188bfb1afe0a1c3c3803c803343fc02d8803234200ec00c8cbb231e084c10a813907e234cc143830b00fd006601d821500b61fdc8d088030fe21a9c2d58687203e0064a96895910d2202c40c881d127e27244c689330d7a08ac1968cbc807700ec02d90ff08861a1c80f895f10d249d44e488590456085407289f3200903963fb8bf310320b2400c8d5e810f05dc043403b80b6200c87f821513e64684129862701ca05dc043864f00ce216401d8cd10ac63752072c2150c6221646a640878d0e401493b837280b703c487f867700b6084c0ce80ed002e0fc410a86311006189c8d0918f010e039407990ff01e2200c10a918f2342189c3188859010d03b631387f70231021e6c48cb91a622ff46c68d6d295a021c47d405ba34203b402d40f3984a33646da839b1ab103b68d0867701e608548c78597291603c487f8859184a03b46ac40f3842a463c33b8597291603c487f8d89197234c45fe8d8d295a23ec31380871ad903c607880f30316273a079c65d272103c634680f081af035c22f40f18cba1a7a077c43711fe4ca2076c43710b237c42b18cd8810352942688a1501022842072c8590c6237c2070c59700d20ac490281f102b1037e0fb80150001037606e8855090503765198df881b7215451b40d7903a0dd206ac44f01a305dc23d40cd8b5a0162065c1f705b500f63538761007a21e43ce891d108103261cf80bfa3264f6a05dc685102e0c0c41e80ba80ef01dc0db40bb8622111c2d694bd073e16b49b340b1869e5292043c8e708e61a9c14383f922de210454a82ab0f3214e4a7d407f82ee225a00fc08700fe0d7400f817d1511003600680b0816b165c01540b3850a0d82058c59700b71a9402d86a2813b1acc6c3409b830e053c13c91ce81330f1c09385f2812f505440c898a80d301a441840959b1a0e5465f4093aae2359a047c6530caa0ad2046d573004d01de1f492d3037101be002849c80d301840b681f502b2165c03440618b2e0182034c79300d1018e1e4806280d7204419e919c80cf165c030806710621c7c39081fe80cf193c030816d0f26019c034c7b30f5a1dd4122406785620562031c3cb00de08c2030c6a50d46000400a805a80170dac005405f8d32028202ed28b27e1016e18e865f0ce2016c00b83770d2a028433b86750c9e1a046db8d8f00ba378485c880f191a554c4e389c508e624fc976854319b637cc3f986c909764b7c19682ea80bb1a5412480a080b70ddc34a80a10cee19d434986710c9e1a04347800f00b6276c4078ef50de61c3c9f3899f03b2372c5bc809d1bce13643d98775244a2184066826680b71a3c34a800f0cee19c402e805b1b9652a4642405b80ba016c32786810b5a442443489c92aa61a0432785ad221221a44e486950142003c02d87970cee19c452d8c8114be110c9ed8ad70e62226c649405d8d1e1a54050800f00b6197c33b867506ee193c34081d915ae4bb46dd8ccb18ee554ca2188cf228205c416182731821016e34a86770cea19c4347800f1b0e35d46c0808f18d5014e04180850c02173201dc8592286211a01bc787101e41ba00ad2ed1106001410283b923423b6c418836520021fa437d805b093a127c090842f049200541c883f100a6276c02e803b006e2fca029cc211bce158c6aa403b80ba00ec64980531ac100ee2b188410076040a02ecbcb17ee014e3448944802b0d2c12491a1072231046728bdd002a335c67087670d7600ee16f8eb8801b)) (q (ReplayFast.packedGroup 6 0xe422a813706c6016c076805f0282014490181c102424b3c3a182910b1e19d492f931501b205ec01f405f8d1a09ac83d846307860e3416d840b030e030202dc03906c6011e3fe812b22c21054967867108c64fec0bf82ee805b251c016403982ae059c02380ed029200e42d680538cb20502023c5a9008d01460ab814107a2050c2d68689026e205c1b1805102ce10341e18149159a4cd44e389c524e2251c30484db0656292409e405182ae05042d68047829200e61848689026e205c1b19335138a3c544a38a750dd618240a7866d027900be344909506d222843978072805b3c5405580ed02ae16a409b8817088e0c4402d92b306de053c11b839d0156111c1e78157026e205c34483d10c12050426d868d061e09ac09e907b0dbe117c38e871b03f100a6002800983ee00243708489005a0ec2004c009090a12240fb92ed25c60ec42328109005a242c05c8052804b203c0ce400980a212140fb800903720014050400980a2001424281f7001202840da4009891220c40fb8489000a080c004848500ee1b9c0128079005e00a413b8a0d076201d4232402f82021b84044812c8053478c18781ee804b0024242820303ee01dc0c98fed09122814028846704ca0094187802f1ef23f2c8238153005221fc47683ab06c646bc023402f84ca1dbc33d815d03da1ebc455806511da070c1d5836306ce46bc7ef402583ee1224004848500ee080c502826503263fb43b78101004a0144233802f0cf605740f687af115613d403288ed03860eac7b28363026e0d9c7ef827104ae119440c825d131607ec26c8feb09ae3fa2017c1f709120024242807704062814132803903263fb43b7810100a2119c7bc8fcb208e033c0458153005221fc43d88ed116a38fc1d584f506c6011c099846504e2478412b825d005e07f408b829509a6217c10d84b3217d00a604580cf04aa02bc86082950699009603b8009000a121424481f710362684012805f04064da437385cd20da23943b9882d061e08740ca87cb005101e68558fd90386415a014c10108ca1b84136820b0051017e0f980dd01ce11942b785750abe1d1a012c489134201dc0048005090a07dc02f812d26d2009430c81f280bf01f42e6805f20d901de96995991ee901460718009000a121424481f700a223941d880a1005a01dc0b7818f03e501de24281f702c606cc0838d4128c90146002848903ee116415688310762222c0169083031e09d43108922801300140fb827300a220e400483b1000e15942b685e880eb144c2b285670ada48349ce400984e612240fb8005090a014403c83b1005a05340508681051a0ab41f6820308b20f3c14a842f08ce045c03a892b00ee04a413a85670012101c48088a9010a335442a8126810b021442189e114024e22042c16701b60494331810c80131224002827303ee12140288079014224ac1d8802d022e15b42b2920d00a620b43f48839051a15543ac82af0ace09d4094845900ee01d40a685830d020ab41f6820310621bec1e78295085e119c16c80850012210c2048903101e260442e878710a648543d1400993c2002421d8a0127120cbc4559069226e253439f408583b20214421885501560c2440888551bbe372495583d2810b03940b5818d033a1e3c308407980a21164065405f85ce0214278831a80a309cc232881d03ee00141d88489021200b402f848500a205bc0dc813b057a0acc2ee946480a309cc232881d03ee00141d88489021227bc37d8edb0f96001c34088e5005a017c2c19001090a10bc16c8163141a08dc37786e9133635042b285e906da06d414781710eb20144398878700f1014602880790e6e09ec0a092b11ab109ee955863d12be21a493a89c910a64f6c3e08d53261e320a028c8550f4626544c9916310a64f6c3e080e502d601440c2407984f24bfc8f7880f00f109e60a4952302ad09d6347800684e70014242848903ee028416e426f8d020b6a079c30f01e50226535920480ab01540c186ff011109b62b98571055d0976244800510321b844c5812c81a7097406982cd245909ae310870927ed099e20f816684c7334466c81670db232ba12fc1450882052212dc85707fa300a0acc15900d1084e4488213014e0fcc0d6425983ce003a129c4ed0c3d07e60fc82da84970ebc24b41f38eba28244fc41e98d1e07ca00fc01f0b6d07860f4813103c100460ef881b0d1e00448ab81fe8097012c176424788ae066a122c317103a0ee47a280b5816a0e5a02dc6a700b508ce042807d060908864c5822103410426418882d0a2642ca053c2331a86029c6758109002a2902121c23300ce350a053c10910aa350c1b18243014e34aa121c857021108ce42a810884631494052400da35a26cc3c4800c845f20742e540bb9b6a048405d81d884431a9428985ca843f07dc015421d89de1dca022c0450dd9086641682fb105108563fe8301270220b20e0c463257d03760e0841d2135006600c80dc842700641fb409d8032027201ac0190069010e00c80428423006416541d78032075a088c0190221083e00c8330841300642384207803208ca100c01913cd069600c81a483bb00641fa41d380321ae20e6c0190825072e00c91c6839300646f541c78032276a0e2c0191b2906fe00c8b16837700645d941b780322af20d7c019180906b600c8d748353) (q (ReplayFast.packedGroup 6 0x192039c02110ae300a032d57508ae028c4e188670f1e197ca8c80651a8640542c7818927e64de4a00406580a602340108657072601941f8809303ee0ee4004406582e200840558621026e0da412c908480bf00e466a40538042215c0294055883e0ebc004405380a6015202ec177028e0fec185872b0e520f7c93b878280ab008402a8cbf00ba363432f9399223e3d8c69b89750b4235ca02ec055197e008419d868707f6101469b8c0318d207ec6b994a9067220346c993d31b2d01569768021015653440298d8d0ca616ac19d9071012a0fc404992cf01320c6413a809b0021014e0fb82748013127c0048d4a80a3215c010404587f64eca01fc40f00a900c6407830b295500b64078416804300fc018802d02824bb40b38045027a1aa44068051045627140109001040a03b44c28142804305140108031008a04f4028880d041200fc9768167005a050402981430b7603b4901812100b719d4ab5405387e641ba028c03f04be08140e94045807e093c0104043904607c40fa82e7054220c401984ed04a60e0437b403f8086059c01f802110360554018802d02821a3c0f881f521b2068c27880ed027a08242d586a900d5010e010881b0ffa08cc369882d0502004201fc275004100c60168687028100b6a68802180421a240ab4021807e05040288143008a05c40108145005a05540ab84370dca23f4183830b2046059c07b8427044a0ecc1da93070bb247948c28169041a00c4076814f2a5a004c090403f805a055401f8157101e00840a280510286011421a8529106e05c41da85fb0c82190c03680f7204649d44e5805a807f055c4078051028600840b38043007d0146022805103060502028c02d02aa00840a2881d00a2193c2218157101e1a1418f804502e20524051878f138e270c47391f324424fc439b87290a2a1464090858f224a03dc0e489cd24de08dc06185f707c6014c2b0807b0a5a142412680b103fe4812029c0450042051401681550152063c154931d07fe059a028c021028a01140b88157119e0522022c1570d1255d40a0805302ae203c0108145005a05540398075008a136c0328149046e554c0288956808b01cc0298157005a055402e89c324424fc428c8051046e011403240518a32048428a87370f2a0144010846104f2155c0e4405d82ae203c010805b0289011602f81570b5a203c3028609026204d4097805100e600840a281bb027204842c780790b0a24d4022805d27e221a44e4805a80bb06ec09c83ad04720522022c503101e0114856807700ba2294397901080f313ac0168155214615d4360824d03fd01d60a0807300be055c2d68051101e00840a2802d02aa06ec09c813d041208ac36e89c713862724938922111464fc40f085190242163c03a8605134e48d437d82610a0e01dc8509025213e173c11780ec80ef011485681e280eb0504039815700a204f411589c324424fc428c81210a3a00840a285b104121b74327880f029201d44e6912501ed01d60ab84dd09b6014411589c9114600840a281bb029208ec11f8075205a03140f581e280eb04842c78021028a01440ab81e1005a06ec09c81e50186034c022852d276e4262039c05f02ae16b4028880f004205140168155037604e40bb817502e6050c18f9083029203dc0e4878f2aa627344e389cb046e47cc435926f039e03140de860924a2136c27d8065027a08ec26f823f10be218c0b0848107fe4bb40b340658f2a220202fc157101e00840a28947138a016eaa9814880a701440ab80531f4a016c0a1817701aa23f4751909d0dca059c80283070ffa0fc41f291ce80b70144010802d02aa0c7c1f7828d05fa072489682c50dfe4074076405380a20084016815500a6050c41c831f07de1d0c3a5828d05fa072485b809f03a1014e016815502ae0354965816680a3097c010c1490f1e055c344880f08ae214c4e19173005a0554010800908b2050c02881710a4645a40b340518292055c407868900a208dc0168155004211640a189b5018e030ca9c838b06f607dc3c7845710a6270c8b99221138a251c23381bb027224341e082690d1a05042d6930f01aa05dc2d8928506260c54432402183ee055c344814908ae203c0288237005a0554010932d028626d402980c302ee07543468140804305243c781570d12203c22b8853138648844e391f300a208dc016815502e2014c0a183550122103ca34811d02f605fc07b93fd05061d2c148814123de0b5c01087c727e20b64061864f0a32025c090886d0b1e1b2a029c78f10a6270c8b995390a460b64125816680a3055c344802d02aa014420f824480a301440ab814902ce014c0a181d3101e0cfc4e2830b051603b4178817101a2017c0a04053805a26740aa4051805a055409e882100a60c5c1d7948f00a202d2029c02d02aa04f441080530286052422b8157101e059c18580d105e205040b8805b00bf16d4a80405b82ce016c004814908ae055c0168155027a2084029814301a20504407894504220fc41859335138a03b42d486c9029e02dc087405b805a055409e882100a6050c0ab880f02920c2c178817108ae03440a081132a01014e016815508b20c7c2fb932c80a30ca4133403f928a052201cc3b70052166a016c157102e0d8c3448149266a271401c814307a2014c016403982ae1a2440b81490f1e) (ReplayFast.packedGroup 6 0xa008c79700210036006800280d7538400140078f2e001a034c0df0005019e070800280cb019c001406380c6000a02fc06f000501760348002802b005400140558f2e0ec2029c249000501463cb81a4809b076c00140438f2e072201ec70f000500ee390800280631c7c00140278b2e000a010c44f019100662248018802f092413a400f882a0262004c4570145000e0108009002e000c10280271a9a07dc018844f19a2034400740278042400400440218012005c34380030042081c01d80270b76291c32d8110804f00ec01088570012000c10392ed197e1fbc40e87fb105a0ef41dd80170d0e024c4ba817701a20fec11586c51b0a365c0d28043004d00ee010885700124bb465f8017138645cc01d809302ee0fec01e403b938648844e384730042215c0048003040e4bb465f881d0ff620b433885cb0df60ef41dd80170b76291ca3981df034a241c0fd8d93108201ca013c0712409002605580170006009c01d81f7001235341e8800f84ea3722004c0210076009c02681f700063344007840f00120f2c1e4805118321014029823d00e2477a029c021000633443f780170d0e19543da913d0d1e3722028c03b081e0084055802703ee000c00780170d0e045c047823d18fe066428c85df2481013601c803a808f1de41118230808b163c33a92bd257e4fec0bf80a501b100ee0228027804e19c402940278156115400b80210ce201440138251007636146b981370caa118c83c403b8ce2009c12880ab002e18bc01081f705b648142cc8593005e15bc00e80091316489c0c884f30caa02ec121402781560144013803b007f163c10f403b802e34dc1e88d84804f014401f8d8523a2008401f8d930d4e045c03987fb004e02ac00b86870b5a00ec3f7830925ce365c10b840510324f84773403f83ee103c01f8008807747440558455002e1a1c023822b007600bc6c940478ce2011c65f82a719c500ee01087eb022e009c33889c708e600ec01f8047197d00fe33881f7044206842648402805f07dc10f840f0b32164c00e8008805300a46a54027804200fc3b14017804e005c01783630d1a032a013c01700061964103401991c63c548b989c524da1cc4a93401780320e74017845500aa009c0018017131620c440c86fb1bea4bac1154019805e115402a80271bbe04dc40b8019009a37d411589c51e2a4b641b8404d8006005c01088191312262c1e5804d05720f240ef4055a9a20064a688003002e07dc05080539342206c0f485ca805f000c017805300aa081c332917a80ab07dc345800680a7006402a8d1c805f00bc68e805300ab000c800801680a70064017c659005e011600181ab004100be01780aa807f474473f403183ee0152017c003004240041028dc91a9a113c63f80a3138645cc1ec803919a100a6014849e80070084018803f00ba02ac22a800310ae28cc19d865307a20fc404a8d37063244ac0b8802f0dba079c3c583b11b2e166440c8214800700fc02e80ab026e115440785a900a600c401380210fda011432981f700723364184805f1ab2103c0048843073a000ca88405f901e017c010404580ba02ac01f880f0062171c02280650072098a032c03f006200843f6806503ee0ec42c785990b26007400483f108161ed4664406599b20f0c20581f70011011601f805d015604dc029803100420e540228d5900ca07dc207800f00124f74839406580ba02ac1ca8031004200fc0228d59026e16a40298027080a30940fb8327001e052c6458e8f0f1e01aa02ec05d25da00fc0298031004e00840fb80650ca60ee400483f100da113c357406d804200c40298027007e4bb402e806503ee203c1dc800907e21084102865317ea479c4d89163266a040a032c80f004233641028d5900bf0fec4a28c8a80bb00c40108a3300424bb401f880f10ae0cec65f840501aa01cc69b81fb18d252a40d2403f80a600c40108ddf10ae361401f80ab040a354c02e92ed19a900fe02980210062377c42b8d850ca60e5402f4031806200fc03b403180ca040c03a85a900da019401087ed00ee07dc01c83b900120fc42108c3f00622f2203bc06500a231a203ac05300ca320a036c065004203ac4ff806d00ca040a036c1f7015600843f6803900da23e493a89bd139601d42d493db0e5a27aa03ac053202a01da036c0ab007207dc32f8053004201b447189c300ea33541fd9395007901d61888811026e4f6c1b78731073a49b41f8800880db02ac01c831103ee197c408805300421fb4433807500ee16a403687350c424b4c9294077804233540ec83fb072501d6055865f1022019402980210b86320c036c3110fda16a409b87352542210c747406588ae019403a80a3138645cc03680770cbe00843468649224a05c4943807280ef53dc036c06500ea008422b80a3138645cc32f92e50d12171c294868d0362350432485c10f9e02040b88445250e0f74055806d04b600e45ed406d894e01dc1da806c80ef0084664914d19bd01d6032845700a6008403a80770d02197c0fb864902e240540ec847500bd01de032807508ce014c5ba8457004201dc60f803919aa0f641a28811101a02ac0118de907720c3c6f2407780ca01d40fb80530042108401c800919aa0ee41fd8945102202aa03ac053148e0082032c05300420194523805300ca00fc6a940658d1a)))) (q (q (ReplayFast.packedGroup 5 0x8b42c787790336010c2e28353050a0b4408580bd046e00cc1cb401fa3a2066c03f8004802b06bc091801102b616b4006880f0f0e06fc0d481a703ae027402c919d0612271c4e288e71e2a251c03a836f0c120e741d0928509f60c3c0b2807926aa03a494d8337066647441748005015a0a8a008c01100f61a1c09f4011802a1e1c008807b003e04fc0af92ed03ba41bc4068026803f0044123801f10d227241158027849e059200fc07b027e00442dd80e9203e016c0024011802a06bc3c381a7233a270c8b9807b027e181c0af8011004e19c402540119036003c2ae8415003e0042013c1a702460c2403d813f0f0e46744e2881101d216ac3fa807525ce0b8c0b240158012449400a86870f0e001480f8869139246740d3824f02ca065c115815f085e44e200ac81b01d21fec33886d303d220b2006c683001301ec09f4005800a000e0018060800b215400a8005021a00e40284005804e0764344880f0012029c22780150f0e214c4e19173000a046406a90fd023603fc01681ad01de15dc006402d83ee0ee40034015804e07643448009101e001408c8015005a041401e8549042600d2016c005023201b407a8015035a0024053844f004e0764344880f0f1608ac4e292ed021a0354077802d023600360b88041056900260028119040a06b418f802703b200ec00494512106019408d8171119e047a004c00d021a00ec0028119040a06b401381d901fe01b407a811f13ba0022006c03b001a009c0028119082a20e41d9800b007601b44eb403b800a04641028050804f009c018c1f7002d009e0288052800b0d8c002846706c6014402e8031007607fc013802a800b04640d68005009a1e1c02f9527138a3c5402b811e80bf06b40fb826e80af04640d68039021a01340fb800500ae017c1e483cb03be087a02fc6fb000e00a407f83f105c252d405980f50e1a041202bc05700be029c1448039021a00144089583048204141ac82b5021e1fd40e580f50d4e0e9c03d811a80bf00e408681f7000a20442078029073a560c11b82410dea0412026c1ad00d20134031806500520fc420780a700d6019c043811a800b001422480a6800f10840144005885e103c003800529a9001e02f81f7000d017e0fb820506ee10bc02f802f840a00ba02fc06300bd000e0fa800280f701ec346807d000e009a03ed4d900f71a3432f8d410f9e1f5c10c869a80f3048c0b2828b02b5000e0f88002803f1f5c3f28083003d01de0c181cc80eb2164039ccdd038901c63bc822900e101be1da8415046a0d0c023c5d91f4a011c4eb402f8f2e00ba001c159000501b62a18002800b0014001406180c2) (ReplayFast.packedGroup 4 0xb942d6813704a218240a8929c804300c4004401f805e002200dc009007221540c080f901e252d40814019807e002200ac8110049004e03d816c8023002420783f10f0e41bc0c280cd033d003ea9393db033900363c3800908ce41bc01b9005038e062c093802301e5002e024817d036e062c00c92b28013216442a80090022056c006880f0f0e00541ab80e90026007c41c800f00160014901842f0036075a005c4150632002c895817b08c60112005c675001e105441c800b13ae01c4037401f802600541ab80e90022056c407878702be083c0bb906f07a2298c36e83f1034e001432783b5260e4c742c78046802700541ab80e90022056c3c3801f02be083c1e8802114c6145400281a7084e0ecc1128012803f46b44d9811702e201dc21786dc802b00440ad85ad001a203c3c3812301aa057c00a8117000a146400f87d90fca0c7c0d381d7233a298c4e280e90ce21b3c0398671022e1fe411385f12322013a00fd083263605c421780bf27e10056008815b0f0e005412393da802b005409181af0f0e271c23991f3003e05943ca819b0086115c14282d1046e045486186fb1082071200fc9c723e611cc09181af0a2e071400f824701d200440ad812301aa057c41c8015103a0c7c1cc87f9001a06bc317880f0f0e480c00286750996)) (q (ReplayFast.packedGroup 2 0x6a005c00903ee005c00481f700020ee401483f1006e00b401c844f06c6215400680fa800b27bc0044001803e215410086870f0e00240fb800100420054007802b138e27144e180190b0616642c98969128e4884002801d0ebe407c0148831000e0fc400886fb001641bc3d1818502f2067c06b80f905d2) (q (ReplayFast.packedGroup 1 0x7dc3c3816b00aa4f6c2cc8593138600748b98007295a03f2002c855003e004c000c009003e00041dc881d001607dc016800500521bec1f8882d0ff2) (ReplayFast.packedGroup 0 0xc03d8855001207dc00b8001001200e40928005089e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34590 : (runProg 6 (evenMask 217) (s34590,get4 s34590 0) p34590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3927 := (m.poolC true [37] [1, 2] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h15 h63 h64 h78 h87 h103 h108 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34590 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2978 121),Z7043,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z4142,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1513,Z5122,Z1513,Z1513⟩,⟨Z2202,Z5914,Z2202,Z2202⟩⟩,⟨⟨(R u68 Z170 68),Z3376,(R Z7283 u108 108),(R u68 Z170 68)⟩,⟨(R u68 Z1016 68),Z4292,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1627,(R Z5275 u87 87),Z1627,Z1627⟩,⟨Z2401,Z6198,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z418 65),Z3599,Z7570,(R u65 Z418 65)⟩,⟨(R Z1232 u87 87),Z4440,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u4 Z1834 4),Z5444,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,Z6482,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z634 78),Z3799,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1375,Z4626,Z1375,Z1375⟩,⟨(R u103 Z2029 103),Z5615,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2789 117),Z6809,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z3040 121),Z7142,(R u65 Z26 65)⟩,⟨Z897,Z4182,Z897,Z897⟩,⟨(R u78 Z1540 78),Z5163,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R Z2240 u108 108),Z6002,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u65 Z214 65),Z3462,Z7377,(R u65 Z214 65)⟩,⟨Z1095,Z4334,Z1095,Z1095⟩,⟨(R u1 Z1663 1),Z5327,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u112 Z2504 112) u128 128),Z6258,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩⟩,⟨⟨(R u78 Z472 78),Z3644,Z7648,(R u78 Z472 78)⟩,⟨(R u121 Z1276 121),Z4474,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u117 Z1903 117),Z5495,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 Z2710 124),(R Z6552 u108 108),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u78 Z692 78),Z3837,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1396,Z4685,Z1396,Z1396⟩,⟨Z2072,Z5666,Z2072,Z2072⟩,⟨(R u64 Z2879 64),Z6901,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u64 Z3173 64),Z7184,(R u68 (R u65 Z64 65) 68)⟩,⟨Z935,(R Z4218 u87 87),Z935,Z935⟩,⟨(R u63 Z1562 63),(R Z5206 u87 87),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2328,Z6068,Z2328,Z2328⟩⟩,⟨⟨Z277,Z3506,Z7447,Z277⟩,⟨Z1124,Z4369,Z1124,Z1124⟩,⟨Z1736,Z5350,Z1736,Z1736⟩,⟨Z2584,Z6326,Z2584,Z2584⟩⟩,⟨⟨Z535,Z3712,(R Z7771 u108 108),Z535⟩,⟨Z1313,Z4508,Z1313,Z1313⟩,⟨Z1939,Z5527,Z1939,Z1939⟩,⟨(R u117 Z2740 117),Z6606,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u15 Z709 15),Z3881,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1432,(R Z5061 u87 87),Z1432,Z1432⟩,⟨(R u121 Z2126 121),Z5703,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),Z6926,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3319,Z7228,(R u4 Z154 4)⟩,⟨(R u4 Z980 4),(R Z4248 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R Z5235 u87 87),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,⟨Z2379,Z6134,Z2379,Z2379⟩⟩,⟨⟨(R u4 Z353 4),Z3572,Z7494,(R u4 Z353 4)⟩,⟨Z1186,Z4414,Z1186,Z1186⟩,⟨(R Z1787 u39 39),Z5406,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2634,(R Z6382 u108 108),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z566 4),Z3756,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1340,Z4589,Z1340,Z1340⟩,⟨Z1976,Z5575,Z1976,Z1976⟩,⟨(R u53 Z2757 53),Z6690,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u15 Z728 15),Z3942,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1473 u61 61),Z5092,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2167,Z5794,Z2167,Z2167⟩,⟨(R u121 Z2942 121),Z6972,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z2982 121),Z7076,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z4154,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1524 u14 14),Z5129,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2215,Z5966,Z2215,Z2215⟩⟩,⟨⟨(R u68 Z174 68),Z3384,Z7296,(R u68 Z174 68)⟩,⟨(R u53 Z1038 53),Z4298,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1637,(R Z5287 u87 87),Z1637,Z1637⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6210,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u65 Z427 65),Z3616,Z7589,(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z4448,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u68 Z1848 68),Z5450,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2692 u60 60),Z6536,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u78 Z680 78),Z3805,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1381,Z4633,Z1381,Z1381⟩,⟨(R (R Z2054 u39 39) u48 48),Z5626,(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R u53 Z2810 53),Z6821,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u124 (R Z3099 u108 108) 124) u128 128),Z7148,(R u65 Z30 65)⟩,⟨Z905,(R Z4194 u87 87),Z905,Z905⟩,⟨(R u78 Z1545 78),Z5178,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2266 u60 60),Z6018,(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z228,Z3470,Z7399,Z228⟩,⟨Z1100,Z4346,Z1100,Z1100⟩,⟨(R u65 Z1694 65),Z5332,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6274 u108 108),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u78 Z479 78),Z3651,(R Z7655 u108 108),(R u78 Z479 78)⟩,⟨Z1288,Z4481,Z1288,Z1288⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5504,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2724 53),Z6561,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z696 78),Z3854,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1418 u60 60),Z4694,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u57 Z2086 57),Z5672,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2898,Z6906,Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3206 u128 128),Z7193,(R u4 (R u1 Z91 1) 4)⟩,⟨Z942,(R Z4230 u87 87),Z942,Z942⟩,⟨(R u63 Z1566 63),(R Z5214 u87 87),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2345,Z6080,Z2345,Z2345⟩⟩,⟨⟨(R Z304 u39 39),Z3534,Z7457,(R Z304 u39 39)⟩,⟨Z1128,Z4374,Z1128,Z1128⟩,⟨Z1749,Z5359,Z1749,Z1749⟩,⟨Z2600,Z6340,Z2600,Z2600⟩⟩,⟨⟨(R Z544 u79 79),Z3725,Z7806,(R Z544 u79 79)⟩,⟨Z1322,Z4558,Z1322,Z1322⟩,⟨Z1949,Z5545,Z1949,Z1949⟩,⟨(R u117 Z2744 117),Z6618,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z713 15),Z3885,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u124 Z1438 124),(R Z5069 u87 87),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2140,Z5757,Z2140,Z2140⟩,⟨(R u121 Z2930 121),Z6935,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3337,Z7244,(R u4 Z158 4)⟩,⟨(R u4 Z987 4),Z4261,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1608,(R Z5243 u87 87),Z1608,Z1608⟩,⟨(R u78 Z2383 78),Z6142,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u68 Z367 68),Z3579,Z7503,(R u68 Z367 68)⟩,⟨Z1198,Z4422,Z1198,Z1198⟩,⟨(R u103 Z1796 103),Z5418,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2646,Z6418,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z583 68),Z3778,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1351,Z4600,Z1351,Z1351⟩,⟨(R u103 Z2009 103),Z5588,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u53 Z2761 53),Z6733,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u15 Z764 15),Z3966,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1496,Z5103,Z1496,Z1496⟩,⟨Z2181,Z5807,Z2181,Z2181⟩,⟨Z2946,Z6993,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u63 (R u57 Z3012 57) 63),Z7086,(R u1 Z17 1)⟩,⟨Z873,Z4166,Z873,Z873⟩,⟨Z1530,Z5136,Z1530,Z1530⟩,⟨Z2232,Z5978,Z2232,Z2232⟩⟩,⟨⟨(R u1 Z182 1),Z3417,Z7303,(R u1 Z182 1)⟩,⟨(R u117 Z1067 117),Z4307,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1644,(R Z5299 u87 87),Z1644,Z1644⟩,⟨(R u103 Z2438 103),Z6218,(R u103 Z2438 103),(R u103 Z2438 103)⟩⟩,⟨⟨Z436,Z3627,Z7608,Z436⟩,⟨(R u57 Z1248 57),Z4453,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u68 Z1860 68),Z5469,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2698,Z6541,Z2698,Z2698⟩⟩,⟨⟨(R u78 Z684 78),Z3823,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1388,Z4642,Z1388,Z1388⟩,⟨(R u103 Z2059 103),Z5638,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 Z2833 117),Z6848,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z7163 u108 108),(R u65 Z34 65)⟩,⟨Z914,(R Z4201 u87 87),Z914,Z914⟩,⟨Z1554,Z5188,Z1554,Z1554⟩,⟨Z2299,Z6038,Z2299,Z2299⟩⟩,⟨⟨(R Z250 u14 14),Z3488,Z7414,(R Z250 u14 14)⟩,⟨Z1104,Z4353,Z1104,Z1104⟩,⟨Z1712,Z5338,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6302,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u15 Z500 15),Z3677,Z7663,(R u15 Z500 15)⟩,⟨Z1300,Z4493,Z1300,Z1300⟩,⟨Z1924,Z5513,Z1924,Z1924⟩,⟨(R u53 Z2729 53),Z6580,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z700 78),Z3873,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1422,Z4704,Z1422,Z1422⟩,⟨(R u57 Z2100 57),Z5678,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2909 u128 128),(R Z6912 u108 108),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u64 (R u63 Z3221 63) 64),Z7199,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z964 u87 87),(R Z4235 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u15 Z1570 15),(R Z5222 u87 87),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2353,Z6102,Z2353,Z2353⟩⟩,⟨⟨(R u4 Z339 4),Z3540,(R Z7479 u108 108),(R u4 Z339 4)⟩,⟨Z1151,Z4398,Z1151,Z1151⟩,⟨Z1760,Z5378,Z1760,Z1760⟩,⟨Z2606,Z6361,Z2606,Z2606⟩⟩,⟨⟨(R u4 Z551 4),Z3730,Z7827,(R u4 Z551 4)⟩,⟨Z1329,Z4569,Z1329,Z1329⟩,⟨Z1962,Z5553,Z1962,Z1962⟩,⟨(R u117 Z2749 117),(R Z6636 u108 108),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u15 Z717 15),(R Z3906 u87 87),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1450,Z5076,Z1450,Z1450⟩,⟨Z2149,Z5764,Z2149,Z2149⟩,⟨(R u121 Z2934 121),(R Z6941 u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3352,(R Z7252 u108 108),(R u68 Z162 68)⟩,⟨(R u68 Z1002 68),Z4266,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u64 Z1615 64),(R Z5250 u87 87),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z6170,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩⟩,⟨⟨(R u68 Z377 68),Z3586,Z7522,(R u68 Z377 68)⟩,⟨Z1222,Z4431,Z1222,Z1222⟩,⟨(R u103 Z1808 103),Z5427,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2659,Z6453,Z2659,Z2659⟩⟩,⟨⟨Z599,Z3784,Z599,Z599⟩,⟨Z1366,Z4605,Z1366,Z1366⟩,⟨(R u103 Z2014 103),Z5593,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2781 117),Z6742,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z4126,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1500,Z5109,Z1500,Z1500⟩,⟨(R Z2185 u108 108),Z5824,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z2954 57),Z7005,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 (R u121 Z3027 121) 124),Z7099,(R u65 Z22 65)⟩,⟨Z885,Z4173,Z885,Z885⟩,⟨(R u78 Z1534 78),Z5153,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2236 u108 108),Z5994,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨(R u65 Z207 65),Z3424,Z7337,(R u65 Z207 65)⟩,⟨Z1087,Z4318,Z1087,Z1087⟩,⟨(R Z1655 u128 128),(R Z5308 u87 87),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u112 Z2495 112),Z6236,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨(R Z461 u14 14),Z3637,Z7644,(R Z461 u14 14)⟩,⟨(R u121 Z1268 121),Z4462,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u53 Z1879 53),Z5479,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2704,Z6546,Z2704,Z2704⟩⟩,⟨⟨(R u78 Z688 78),Z3829,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1392,Z4676,Z1392,Z1392⟩,⟨(R u112 (R u103 Z2065 103) 112),Z5645,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨Z2866,Z6886,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u121 (R u117 Z3149 117) 121),Z7177,(R u4 (R u1 Z38 1) 4)⟩,⟨Z918,(R Z4206 u87 87),Z918,Z918⟩,⟨Z1558,(R Z5196 u87 87),Z1558,Z1558⟩,⟨(R Z2319 u61 61),Z6054,(R Z2319 u61 61),(R Z2319 u61 61)⟩⟩,⟨⟨(R u78 Z263 78),Z3495,Z7428,(R u78 Z263 78)⟩,⟨Z1115,Z4361,Z1115,Z1115⟩,⟨Z1726,Z5344,Z1726,Z1726⟩,⟨Z2576,Z6312,Z2576,Z2576⟩⟩,⟨⟨Z517,Z3692,Z7738,Z517⟩,⟨Z1305,Z4498,Z1305,Z1305⟩,⟨Z1931,Z5519,Z1931,Z1931⟩,⟨(R (R u53 Z2736 53) u61 61),Z6588,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u78 Z704 78),Z3877,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u124 Z1427 124),Z4716,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u121 Z2119 121),Z5694,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2917 57),Z6920,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R u64 (R u63 Z3273 63) 64),Z7206,(R u4 Z150 4)⟩,⟨Z970,(R Z4240 u87 87),Z970,Z970⟩,⟨Z1580,(R Z5227 u87 87),Z1580,Z1580⟩,⟨(R u112 Z2375 112),Z6122,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u4 Z346 4),Z3566,Z7490,(R u4 Z346 4)⟩,⟨Z1182,Z4405,Z1182,Z1182⟩,⟨Z1764,Z5393,Z1764,Z1764⟩,⟨Z2610,Z6370,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z560 4),Z3737,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1336,Z4576,Z1336,Z1336⟩,⟨Z1972,Z5562,Z1972,Z1972⟩,⟨Z2753,Z6658,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z721 15),Z3915,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R Z1469 u61 61),Z5082,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2157,Z5779,Z2157,Z2157⟩,⟨(R u121 Z2938 121),Z6949,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3359,Z7261,(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),Z4281,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1623,(R Z5268 u87 87),Z1623,Z1623⟩,⟨Z2391,Z6186,Z2391,Z2391⟩⟩,⟨⟨(R u1 Z389 1),Z3593,(R Z7557 u108 108),(R u1 Z389 1)⟩,⟨Z1228,Z4436,Z1228,Z1228⟩,⟨(R u4 Z1825 4),Z5435,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,Z6462,Z2665,Z2665⟩⟩,⟨⟨(R Z624 u14 14),Z3792,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1370,Z4613,Z1370,Z1370⟩,⟨(R u103 Z2025 103),Z5609,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2785 117),Z6783,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u112 Z803 112),Z4137,(R u112 Z803 112),(R u112 Z803 112)⟩,⟨Z1505,Z5115,Z1505,Z1505⟩,⟨Z2189,Z5833,Z2189,Z2189⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7028 u108 108),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 Z2979 121),Z7050,(R u1 Z8 1)⟩,⟨(R u65 Z843 65),Z4144,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1515,Z5123,Z1515,Z1515⟩,⟨Z2207,Z5954,Z2207,Z2207⟩⟩,⟨⟨(R u68 Z171 68),Z3378,(R Z7284 u108 108),(R u68 Z171 68)⟩,⟨Z1023,Z4293,Z1023,Z1023⟩,⟨Z1633,(R Z5281 u87 87),Z1633,Z1633⟩,⟨(R u63 Z2413 63),Z6200,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R u65 Z421 65),Z3604,Z7579,(R u65 Z421 65)⟩,⟨(R Z1233 u87 87),Z4445,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u4 Z1836 4),Z5445,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2689,Z6493,Z2689,Z2689⟩⟩,⟨⟨(R u78 Z635 78),Z3800,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1376,Z4628,Z1376,Z1376⟩,⟨Z2030,Z5620,Z2030,Z2030⟩,⟨Z2805,Z6810,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z3041 121),Z7145,(R u65 Z27 65)⟩,⟨Z899,Z4183,Z899,Z899⟩,⟨Z1541,Z5166,Z1541,Z1541⟩,⟨Z2241,Z6006,Z2241,Z2241⟩⟩,⟨⟨(R u65 Z218 65),Z3465,Z7385,(R u65 Z218 65)⟩,⟨Z1097,Z4337,Z1097,Z1097⟩,⟨Z1680,Z5328,Z1680,Z1680⟩,⟨(R (R u112 (R Z2505 u108 108) 112) u128 128),Z6260,(R (R u112 (R Z2505 u108 108) 112) u128 128),(R (R u112 (R Z2505 u108 108) 112) u128 128)⟩⟩,⟨⟨(R u78 Z473 78),Z3645,Z7649,(R u78 Z473 78)⟩,⟨(R u121 Z1277 121),Z4477,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u117 Z1905 117),Z5497,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2715,Z6553,Z2715,Z2715⟩⟩,⟨⟨(R u78 Z693 78),Z3839,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1405,Z4686,Z1405,Z1405⟩,⟨(R u112 Z2073 112),Z5667,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2882,Z6902,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u64 Z3174 64),Z7185,(R u68 (R u65 Z65 65) 68)⟩,⟨Z938,(R Z4220 u87 87),Z938,Z938⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5208 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2334,Z6070,Z2334,Z2334⟩⟩,⟨⟨Z281,Z3527,Z7449,Z281⟩,⟨Z1125,Z4370,Z1125,Z1125⟩,⟨Z1743,Z5353,Z1743,Z1743⟩,⟨Z2585,Z6328,Z2585,Z2585⟩⟩,⟨⟨(R Z540 u79 79),Z3713,Z7773,(R Z540 u79 79)⟩,⟨Z1314,Z4553,Z1314,Z1314⟩,⟨Z1942,Z5528,Z1942,Z1942⟩,⟨(R u117 Z2741 117),(R Z6610 u108 108),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u15 Z710 15),Z3882,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u124 Z1433 124),(R Z5063 u87 87),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u121 Z2128 121),Z5753,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),Z6928,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3323,Z7229,(R u4 Z155 4)⟩,⟨(R u4 Z982 4),Z4254,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5237 u87 87),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨Z2380,Z6136,Z2380,Z2380⟩⟩,⟨⟨(R u68 Z361 68),Z3574,Z7497,(R u68 Z361 68)⟩,⟨Z1191,Z4415,Z1191,Z1191⟩,⟨(R Z1788 u39 39),Z5408,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2635,Z6409,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z574 68),Z3763,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1341,Z4592,Z1341,Z1341⟩,⟨(R u103 Z2004 103),Z5577,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u53 Z2758 53),Z6718,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u15 Z729 15),Z3954,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1476,Z5096,Z1476,Z1476⟩,⟨Z2171,Z5802,Z2171,Z2171⟩,⟨(R u121 Z2943 121),Z6973,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2999,Z7079,(R u1 Z14 1)⟩,⟨Z859,Z4156,Z859,Z859⟩,⟨Z1527,Z5130,Z1527,Z1527⟩,⟨Z2226,Z5970,Z2226,Z2226⟩⟩,⟨⟨(R u1 Z176 1),Z3412,Z7297,(R u1 Z176 1)⟩,⟨(R u117 Z1056 117),Z4300,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1638,(R Z5288 u87 87),Z1638,Z1638⟩,⟨(R u112 Z2428 112),Z6212,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R u65 Z428 65),Z3619,Z7597,(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z4449,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u68 Z1851 68),Z5452,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2693,Z6537,Z2693,Z2693⟩⟩,⟨⟨(R u78 Z681 78),Z3806,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1384,Z4634,Z1384,Z1384⟩,⟨(R (R Z2055 u39 39) u48 48),Z5627,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u63 (R u53 Z2817 53) 63),Z6823,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u124 Z3100 124) u128 128),Z7149,(R u65 Z31 65)⟩,⟨Z908,(R Z4196 u87 87),Z908,Z908⟩,⟨(R u78 Z1546 78),Z5179,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2267 u48 48) u60 60),Z6022,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩⟩,⟨⟨Z238,Z3471,Z7401,Z238⟩,⟨Z1101,Z4348,Z1101,Z1101⟩,⟨(R u65 Z1698 65),Z5334,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6278,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z485 78),Z3671,Z7656,(R u78 Z485 78)⟩,⟨Z1294,Z4482,Z1294,Z1294⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5509,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2725 53),Z6564,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z697 78),Z3861,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R Z1419 u60 60),Z4701,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R u57 Z2089 57),Z5674,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2904,Z6907,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3207 u128 128),Z7196,(R u4 (R u1 Z92 1) 4)⟩,⟨Z943,(R Z4232 u87 87),Z943,Z943⟩,⟨(R u15 Z1567 15),(R Z5217 u87 87),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2346,(R Z6082 u108 108),Z2346,Z2346⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3536,Z7458,(R (R Z328 u79 79) u87 87)⟩,⟨Z1134,Z4381,Z1134,Z1134⟩,⟨Z1750,Z5361,Z1750,Z1750⟩,⟨Z2601,Z6342,Z2601,Z2601⟩⟩,⟨⟨(R Z545 u79 79),Z3726,(R Z7810 u108 108),(R Z545 u79 79)⟩,⟨Z1325,Z4560,Z1325,Z1325⟩,⟨Z1950,Z5546,Z1950,Z1950⟩,⟨(R u117 Z2745 117),Z6622,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z714 15),Z3886,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u124 Z1439 124),(R Z5071 u87 87),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2141,Z5759,Z2141,Z2141⟩,⟨(R u121 Z2931 121),Z6936,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3339,Z7249,(R u68 Z159 68)⟩,⟨(R u4 Z989 4),Z4262,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1611,(R Z5245 u87 87),Z1611,Z1611⟩,⟨(R u78 Z2384 78),(R Z6150 u108 108),(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u68 Z371 68),Z3582,Z7504,(R u68 Z371 68)⟩,⟨Z1207,Z4424,Z1207,Z1207⟩,⟨(R u103 Z1797 103),Z5419,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2647,Z6422,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z586 68),Z3780,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1358,Z4601,Z1358,Z1358⟩,⟨(R u103 Z2010 103),Z5589,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2762 53),Z6734,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u15 Z766 15),Z3967,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1497,Z5105,Z1497,Z1497⟩,⟨Z2182,Z5809,Z2182,Z2182⟩,⟨(R u57 Z2951 57),(R Z6996 u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z3013 57),Z7092,(R u1 Z18 1)⟩,⟨Z877,Z4168,Z877,Z877⟩,⟨Z1531,Z5149,Z1531,Z1531⟩,⟨Z2233,Z5982,Z2233,Z2233⟩⟩,⟨⟨(R u1 Z186 1),Z3418,Z7304,(R u1 Z186 1)⟩,⟨(R u117 Z1069 117),Z4308,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1646,(R Z5301 u87 87),Z1646,Z1646⟩,⟨(R u112 Z2482 112),Z6222,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z440,Z3632,Z7627,Z440⟩,⟨(R u57 Z1253 57),Z4454,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u68 Z1863 68),Z5471,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u124 Z2700 124),Z6542,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u78 Z685 78),Z3826,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1389,Z4644,Z1389,Z1389⟩,⟨(R u112 (R u103 Z2061 103) 112),Z5639,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z6859,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩⟩,⟨⟨⟨Z35,(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7167,Z35⟩,⟨Z915,(R Z4202 u87 87),Z915,Z915⟩,⟨Z1555,(R Z5193 u87 87),Z1555,Z1555⟩,⟨Z2310,Z6042,Z2310,Z2310⟩⟩,⟨⟨(R Z253 u14 14),Z3489,Z7415,(R Z253 u14 14)⟩,⟨Z1105,Z4354,Z1105,Z1105⟩,⟨Z1715,Z5340,Z1715,Z1715⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6304,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u15 Z505 15),Z3679,Z7674,(R u15 Z505 15)⟩,⟨Z1301,Z4494,Z1301,Z1301⟩,⟨Z1925,Z5515,Z1925,Z1925⟩,⟨(R u53 Z2731 53),(R Z6582 u108 108),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z701 78),Z3874,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1423,Z4713,Z1423,Z1423⟩,⟨(R u121 Z2112 121),Z5682,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2910 u128 128),Z6913,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u63 (R Z3237 u61 61) 63),Z7202,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z966 u87 87),(R Z4236 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u63 Z1571 63),(R Z5223 u87 87),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2354,Z6110,Z2354,Z2354⟩⟩,⟨⟨(R u4 Z340 4),Z3546,(R Z7480 u108 108),(R u4 Z340 4)⟩,⟨Z1153,Z4400,Z1153,Z1153⟩,⟨Z1761,Z5380,Z1761,Z1761⟩,⟨Z2607,Z6362,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z554 4),Z3732,(R Z7835 u108 108),(R u4 Z554 4)⟩,⟨Z1330,Z4570,Z1330,Z1330⟩,⟨Z1963,Z5555,Z1963,Z1963⟩,⟨(R u117 Z2750 117),Z6642,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z718 15),Z3910,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1455,Z5078,Z1455,Z1455⟩,⟨Z2151,Z5766,Z2151,Z2151⟩,⟨(R u121 Z2935 121),Z6942,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3353,Z7253,(R u68 Z163 68)⟩,⟨(R u68 Z1004 68),Z4273,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u64 Z1616 64),(R Z5253 u87 87),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u112 Z2388 112),Z6174,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u68 Z378 68),Z3587,Z7531,(R u68 Z378 68)⟩,⟨Z1223,Z4432,Z1223,Z1223⟩,⟨Z1815,Z5429,Z1815,Z1815⟩,⟨Z2660,Z6454,Z2660,Z2660⟩⟩,⟨⟨(R u15 Z612 15),Z3786,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1367,Z4606,Z1367,Z1367⟩,⟨(R u103 Z2020 103),Z5594,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2782 117),Z6744,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z798 78),Z4128,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1501,Z5110,Z1501,Z1501⟩,⟨(R Z2186 u108 108),Z5826,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z2955 57),Z7006,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 (R u121 Z3028 121) 124),Z7108,(R u65 Z23 65)⟩,⟨Z887,Z4174,Z887,Z887⟩,⟨(R u78 Z1536 78),Z5155,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2237 u108 108),Z5996,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u65 Z208 65),Z3427,Z7359,(R u65 Z208 65)⟩,⟨Z1088,Z4321,Z1088,Z1088⟩,⟨(R Z1656 u128 128),Z5319,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),Z6246,(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩⟩,⟨⟨(R Z462 u14 14),Z3639,Z7645,(R Z462 u14 14)⟩,⟨(R u121 Z1270 121),Z4463,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u53 Z1888 53),Z5482,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u124 Z2706 124),Z6548,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u78 Z689 78),Z3830,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1393,Z4677,Z1393,Z1393⟩,⟨(R u112 Z2067 112),Z5648,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u64 Z2876 64),Z6887,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3158,Z7178,(R u4 (R u1 Z39 1) 4)⟩,⟨Z924,(R Z4208 u87 87),Z924,Z924⟩,⟨(R u15 Z1559 15),(R Z5200 u87 87),(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨(R Z2320 u61 61),Z6061,(R Z2320 u61 61),(R Z2320 u61 61)⟩⟩,⟨⟨(R u78 Z268 78),Z3498,Z7434,(R u78 Z268 78)⟩,⟨Z1116,Z4362,Z1116,Z1116⟩,⟨Z1729,Z5346,Z1729,Z1729⟩,⟨Z2581,Z6316,Z2581,Z2581⟩⟩,⟨⟨Z522,Z3696,Z7744,Z522⟩,⟨Z1309,Z4500,Z1309,Z1309⟩,⟨Z1933,Z5522,Z1933,Z1933⟩,⟨(R u117 Z2737 117),Z6589,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u15 Z706 15),Z3878,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u124 Z1429 124),(R Z5057 u87 87),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u121 Z2121 121),Z5696,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),Z6921,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R u64 Z3279 64),Z7211,(R u4 Z151 4)⟩,⟨(R u4 Z973 4),(R Z4245 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z5230 u87 87),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u112 Z2376 112),Z6129,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3568,Z7491,(R u4 Z347 4)⟩,⟨Z1183,Z4406,Z1183,Z1183⟩,⟨Z1765,Z5395,Z1765,Z1765⟩,⟨Z2611,Z6372,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z561 4),Z3738,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1337,Z4581,Z1337,Z1337⟩,⟨Z1973,Z5564,Z1973,Z1973⟩,⟨(R u53 Z2754 53),(R Z6674 u108 108),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z722 15),Z3919,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1470 u61 61),Z5084,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2160,Z5781,Z2160,Z2160⟩,⟨(R u121 Z2939 121),Z6950,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3372,Z7262,(R u68 Z167 68)⟩,⟨(R u68 Z1012 68),Z4282,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u64 Z1624 64),(R Z5269 u87 87),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u78 Z2392 78),Z6193,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨(R u1 Z392 1),Z3594,Z7561,(R u1 Z392 1)⟩,⟨(R Z1229 u87 87),Z4437,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u4 Z1827 4),Z5437,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,Z6466,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z631 78),Z3793,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1372,Z4615,Z1372,Z1372⟩,⟨(R u103 Z2026 103),Z5611,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2786 117),Z6793,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u112 Z804 112),Z4138,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1507,Z5117,Z1507,Z1507⟩,⟨Z2194,Z5855,Z2194,Z2194⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7031,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z2980 121),Z7069,(R u1 Z9 1)⟩,⟨(R u65 Z845 65),Z4149,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1518,Z5125,Z1518,Z1518⟩,⟨Z2210,Z5958,Z2210,Z2210⟩⟩,⟨⟨(R u68 Z172 68),Z3380,Z7287,(R u68 Z172 68)⟩,⟨(R u53 Z1027 53),Z4294,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1634,(R Z5283 u87 87),Z1634,Z1634⟩,⟨(R u15 Z2414 15),Z6202,(R u15 Z2414 15),(R u15 Z2414 15)⟩⟩,⟨⟨(R u65 Z422 65),Z3613,Z7580,(R u65 Z422 65)⟩,⟨Z1234,Z4446,Z1234,Z1234⟩,⟨(R u4 Z1837 4),Z5446,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2690 u60 60),Z6502,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z651 u79 79),Z3801,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1377,Z4629,Z1377,Z1377⟩,⟨(R (R Z2051 u39 39) u48 48),Z5621,(R (R Z2051 u39 39) u48 48),(R (R Z2051 u39 39) u48 48)⟩,⟨(R u53 Z2807 53),Z6819,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3087 124),Z7146,(R u65 Z28 65)⟩,⟨Z901,Z4184,Z901,Z901⟩,⟨(R u78 Z1542 78),Z5168,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R Z2264 u48 48),(R Z6010 u108 108),(R Z2264 u48 48),(R Z2264 u48 48)⟩⟩,⟨⟨(R u65 Z219 65),Z3467,(R Z7388 u108 108),(R u65 Z219 65)⟩,⟨Z1098,Z4338,Z1098,Z1098⟩,⟨(R u65 Z1689 65),Z5330,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u112 (R Z2506 u108 108) 112) u128 128),Z6262,(R (R u112 (R Z2506 u108 108) 112) u128 128),(R (R u112 (R Z2506 u108 108) 112) u128 128)⟩⟩,⟨⟨Z476,Z3647,Z7650,Z476⟩,⟨(R u121 Z1279 121),Z4478,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u117 Z1907 117),Z5499,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2721 53),Z6554,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u78 Z694 78),Z3840,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1406,Z4688,Z1406,Z1406⟩,⟨(R u112 Z2076 112),Z5668,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2891,Z6903,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3183 u61 61),Z7191,(R u4 (R u1 Z89 1) 4)⟩,⟨Z940,(R Z4221 u87 87),Z940,Z940⟩,⟨Z1564,(R Z5210 u87 87),Z1564,Z1564⟩,⟨Z2342,Z6074,Z2342,Z2342⟩⟩,⟨⟨(R u15 Z289 15),Z3530,Z7450,(R u15 Z289 15)⟩,⟨Z1126,Z4372,Z1126,Z1126⟩,⟨Z1744,Z5354,Z1744,Z1744⟩,⟨Z2598,(R Z6330 u108 108),Z2598,Z2598⟩⟩,⟨⟨(R Z541 u79 79),Z3715,Z7800,(R Z541 u79 79)⟩,⟨Z1316,Z4556,Z1316,Z1316⟩,⟨Z1945,Z5530,Z1945,Z1945⟩,⟨(R u117 Z2742 117),(R Z6612 u108 108),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z711 15),Z3883,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u124 Z1435 124),(R Z5065 u87 87),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2131,Z5755,Z2131,Z2131⟩,⟨(R u57 Z2928 57),Z6929,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3325,Z7238,(R u4 Z156 4)⟩,⟨(R u4 Z984 4),Z4258,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R Z5239 u87 87),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u78 Z2381 78),Z6138,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u68 Z365 68),Z3575,Z7501,(R u68 Z365 68)⟩,⟨Z1195,Z4416,Z1195,Z1195⟩,⟨Z1789,Z5410,Z1789,Z1789⟩,⟨Z2639,Z6412,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z577 68),Z3775,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1344,Z4597,Z1344,Z1344⟩,⟨(R u103 Z2005 103),Z5579,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2759 53),Z6721,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u15 Z731 15),Z3958,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1487,Z5098,Z1487,Z1487⟩,⟨Z2179,Z5803,Z2179,Z2179⟩,⟨(R u121 Z2944 121),Z6976,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 (R u57 Z3010 57) 63),Z7082,(R u1 Z15 1)⟩,⟨Z864,Z4158,Z864,Z864⟩,⟨Z1528,Z5132,Z1528,Z1528⟩,⟨Z2228,Z5972,Z2228,Z2228⟩⟩,⟨⟨(R u1 Z180 1),Z3413,Z7298,(R u1 Z180 1)⟩,⟨(R u117 Z1058 117),Z4305,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1640,(R Z5290 u87 87),Z1640,Z1640⟩,⟨(R u112 (R u103 Z2429 103) 112),(R Z6214 u108 108),(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩⟩,⟨⟨(R u65 Z430 65),Z3620,Z7599,(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),Z4450,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u68 Z1854 68),Z5464,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2694 124),Z6538,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u78 Z682 78),Z3808,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1386,Z4636,Z1386,Z1386⟩,⟨(R Z2056 u48 48),Z5628,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2819 53),Z6825,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7150,(R u65 Z32 65)⟩,⟨Z911,(R Z4198 u87 87),Z911,Z911⟩,⟨Z1548,Z5181,Z1548,Z1548⟩,⟨(R (R Z2268 u48 48) u60 60),Z6030,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩⟩,⟨⟨Z244,Z3472,Z7403,Z244⟩,⟨Z1102,Z4349,Z1102,Z1102⟩,⟨(R u65 Z1700 65),Z5335,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6294,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z490,Z3674,Z7657,Z490⟩,⟨Z1296,Z4489,Z1296,Z1296⟩,⟨(R u117 Z1914 117),Z5511,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2726 53),Z6570,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z698 78),Z3866,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1420 u60 60),Z4702,(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u57 Z2095 57),Z5675,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2906 u128 128),Z6908,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3208 u128 128),(R Z7197 u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨Z952,(R Z4233 u87 87),Z952,Z952⟩,⟨(R u63 Z1568 63),(R Z5218 u87 87),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2347,(R Z6084 u108 108),Z2347,Z2347⟩⟩,⟨⟨Z334,Z3538,Z7465,Z334⟩,⟨Z1135,Z4382,Z1135,Z1135⟩,⟨Z1752,Z5374,Z1752,Z1752⟩,⟨Z2602,Z6350,Z2602,Z2602⟩⟩,⟨⟨Z546,Z3727,Z7812,Z546⟩,⟨Z1326,Z4565,Z1326,Z1326⟩,⟨Z1951,Z5547,Z1951,Z1951⟩,⟨(R u117 Z2747 117),Z6630,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u15 Z715 15),Z3891,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1441,Z5074,Z1441,Z1441⟩,⟨Z2145,Z5762,Z2145,Z2145⟩,⟨(R u121 Z2932 121),Z6937,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3341,Z7250,(R u68 Z160 68)⟩,⟨(R u4 Z990 4),Z4264,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1612,(R Z5248 u87 87),Z1612,Z1612⟩,⟨(R u112 Z2385 112),Z6154,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u68 Z372 68),Z3583,Z7513,(R u68 Z372 68)⟩,⟨Z1208,Z4429,Z1208,Z1208⟩,⟨Z1799,Z5423,Z1799,Z1799⟩,⟨Z2648,Z6426,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z589 68),Z3782,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1363,Z4602,Z1363,Z1363⟩,⟨(R u103 Z2011 103),Z5590,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2763 53),Z6736,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R Z4122 u87 87),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1498,Z5106,Z1498,Z1498⟩,⟨(R Z2183 u108 108),Z5812,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z2952 57),Z6997,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 Z3014 57),Z7096,(R u65 Z20 65)⟩,⟨Z879,Z4169,Z879,Z879⟩,⟨(R u78 Z1532 78),Z5151,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2234,Z5989,Z2234,Z2234⟩⟩,⟨⟨(R u65 Z202 65),Z3420,Z7333,(R u65 Z202 65)⟩,⟨Z1076,Z4314,Z1076,Z1076⟩,⟨Z1649,(R Z5303 u87 87),Z1649,Z1649⟩,⟨(R u112 Z2484 112),Z6226,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z450,Z3633,Z7633,Z450⟩,⟨(R u57 Z1254 57),Z4456,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1871,Z5476,Z1871,Z1871⟩,⟨(R u124 Z2701 124),Z6544,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u78 Z686 78),Z3827,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1390,Z4673,Z1390,Z1390⟩,⟨(R u103 Z2062 103),Z5641,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6860,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u121 (R u117 Z3136 117) 121),Z7173,(R u4 (R u1 Z36 1) 4)⟩,⟨Z916,(R Z4204 u87 87),Z916,Z916⟩,⟨(R u15 Z1556 15),(R Z5194 u87 87),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨(R Z2316 u61 61),Z6044,(R Z2316 u61 61),(R Z2316 u61 61)⟩⟩,⟨⟨(R Z254 u14 14),Z3491,Z7424,(R Z254 u14 14)⟩,⟨Z1113,Z4355,Z1113,Z1113⟩,⟨Z1720,Z5342,Z1720,Z1720⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6309,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u15 Z506 15),Z3689,Z7708,(R u15 Z506 15)⟩,⟨Z1302,Z4496,Z1302,Z1302⟩,⟨Z1928,Z5516,Z1928,Z1928⟩,⟨(R u53 Z2732 53),(R Z6584 u108 108),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z702 78),Z3875,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u124 Z1424 124),Z4714,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u121 Z2115 121),Z5683,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2911 u128 128),Z6914,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R u64 (R u63 Z3266 63) 64),Z7203,(R u4 Z148 4)⟩,⟨Z967,(R Z4237 u87 87),Z967,Z967⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5225 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2356,Z6114,Z2356,Z2356⟩⟩,⟨⟨(R u4 Z341 4),Z3550,Z7483,(R u4 Z341 4)⟩,⟨Z1154,Z4402,Z1154,Z1154⟩,⟨Z1762,Z5386,Z1762,Z1762⟩,⟨Z2608,Z6364,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z555 4),Z3733,(R Z7843 u108 108),(R u4 Z555 4)⟩,⟨Z1334,Z4573,Z1334,Z1334⟩,⟨Z1968,Z5557,Z1968,Z1968⟩,⟨(R u117 Z2751 117),Z6646,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z719 15),Z3911,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1459,Z5079,Z1459,Z1459⟩,⟨Z2152,Z5775,Z2152,Z2152⟩,⟨(R u121 Z2936 121),Z6943,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3355,Z7254,(R u68 Z164 68)⟩,⟨(R u68 Z1006 68),Z4274,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u64 Z1621 64),(R Z5254 u87 87),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6178,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩⟩,⟨⟨(R u68 Z379 68),Z3589,Z7542,(R u68 Z379 68)⟩,⟨Z1224,Z4433,Z1224,Z1224⟩,⟨Z1818,Z5431,Z1818,Z1818⟩,⟨Z2661,Z6456,Z2661,Z2661⟩⟩,⟨⟨(R u15 Z614 15),Z3787,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1368,Z4607,Z1368,Z1368⟩,⟨(R u103 Z2021 103),Z5596,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2783 117),Z6751,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4130,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1502,Z5111,Z1502,Z1502⟩,⟨Z2187,Z5828,Z2187,Z2187⟩,⟨(R u57 Z2956 57),Z7013,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 (R u121 Z3029 121) 124),Z7109,(R u65 Z24 65)⟩,⟨Z888,Z4176,Z888,Z888⟩,⟨Z1537,Z5159,Z1537,Z1537⟩,⟨(R Z2238 u108 108),Z5998,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u65 Z212 65),Z3430,Z7367,(R u65 Z212 65)⟩,⟨Z1090,Z4322,Z1090,Z1090⟩,⟨(R Z1657 u128 128),Z5323,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u112 (R Z2502 u108 108) 112),Z6253,(R u112 (R Z2502 u108 108) 112),(R u112 (R Z2502 u108 108) 112)⟩⟩,⟨⟨Z464,Z3641,Z7646,Z464⟩,⟨(R u121 Z1271 121),Z4464,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u53 Z1891 53),Z5484,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u124 Z2707 124),(R Z6549 u108 108),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u78 Z690 78),Z3833,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1394,Z4678,Z1394,Z1394⟩,⟨(R u112 Z2070 112),Z5663,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u64 Z2877 64),Z6888,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u64 Z3170 64),Z7179,(R u68 (R u65 Z62 65) 68)⟩,⟨Z926,(R Z4213 u87 87),Z926,Z926⟩,⟨(R u63 Z1560 63),(R Z5203 u87 87),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2321 u61 61),Z6062,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u78 Z269 78),Z3500,(R Z7439 u108 108),(R u78 Z269 78)⟩,⟨Z1118,Z4363,Z1118,Z1118⟩,⟨Z1734,Z5347,Z1734,Z1734⟩,⟨Z2582,Z6318,Z2582,Z2582⟩⟩,⟨⟨Z523,Z3707,Z7763,Z523⟩,⟨Z1310,Z4505,Z1310,Z1310⟩,⟨Z1935,Z5523,Z1935,Z1935⟩,⟨(R u117 Z2738 117),Z6592,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u15 Z707 15),Z3879,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u124 Z1430 124),(R Z5059 u87 87),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u121 Z2123 121),Z5698,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),Z6922,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R u64 (R (R Z3290 u48 48) u60 60) 64),Z7219,(R u4 Z152 4)⟩,⟨(R u4 Z976 4),(R Z4246 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5231 u87 87),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u112 Z2377 112),Z6130,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R u4 Z351 4),Z3569,Z7492,(R u4 Z351 4)⟩,⟨Z1184,Z4408,Z1184,Z1184⟩,⟨Z1773,Z5403,Z1773,Z1773⟩,⟨Z2613,Z6374,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z563 4),Z3739,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1338,Z4582,Z1338,Z1338⟩,⟨Z1974,Z5572,Z1974,Z1974⟩,⟨(R u53 Z2755 53),(R Z6678 u108 108),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u15 Z723 15),Z3922,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1471 u61 61),Z5086,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2161,Z5784,Z2161,Z2161⟩,⟨(R u121 Z2940 121),Z6951,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3373,Z7269,(R u68 Z168 68)⟩,⟨(R u68 Z1013 68),Z4289,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u64 Z1625 64),(R Z5272 u87 87),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u78 Z2393 78),Z6194,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u1 Z398 1),Z3595,Z7568,(R u1 Z398 1)⟩,⟨(R Z1230 u87 87),Z4438,(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u4 Z1831 4),Z5439,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2667,Z6470,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z632 78),Z3794,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1373,Z4616,Z1373,Z1373⟩,⟨(R u103 Z2027 103),Z5612,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2787 117),Z6796,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z811,Z4140,Z811,Z811⟩,⟨Z1509,Z5119,Z1509,Z1509⟩,⟨Z2196,Z5858,Z2196,Z2196⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7038,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z2981 121),Z7074,(R u1 Z11 1)⟩,⟨(R u65 Z849 65),Z4150,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1521 u14 14),Z5128,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2212,Z5962,Z2212,Z2212⟩⟩,⟨⟨(R u68 Z173 68),Z3382,Z7290,(R u68 Z173 68)⟩,⟨(R u53 Z1032 53),Z4297,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1635,(R Z5286 u87 87),Z1635,Z1635⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6206,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u65 Z424 65),Z3614,Z7588,(R u65 Z424 65)⟩,⟨Z1235,Z4447,Z1235,Z1235⟩,⟨(R u4 Z1838 4),Z5449,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2691 u60 60),Z6533,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u78 Z679 78),Z3803,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1379,Z4632,Z1379,Z1379⟩,⟨(R (R Z2052 u39 39) u48 48),Z5623,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u63 (R u53 Z2808 53) 63),Z6820,(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3093 124),(R Z7147 u108 108),(R u65 Z29 65)⟩,⟨Z903,(R Z4190 u87 87),Z903,Z903⟩,⟨(R u78 Z1543 78),Z5170,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2265 u48 48) u60 60),Z6014,(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩⟩,⟨⟨Z225,Z3469,Z7398,Z225⟩,⟨Z1099,Z4345,Z1099,Z1099⟩,⟨(R u65 Z1692 65),Z5331,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6270,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u78 Z478 78),Z3649,Z7652,(R u78 Z478 78)⟩,⟨(R u121 Z1280 121),Z4480,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5501,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2722 53),Z6557,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z695 78),Z3841,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1415,Z4693,Z1415,Z1415⟩,⟨Z2083,Z5670,Z2083,Z2083⟩,⟨Z2892,Z6905,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3205 u128 128),Z7192,(R u4 (R u1 Z90 1) 4)⟩,⟨Z941,(R Z4229 u87 87),Z941,Z941⟩,⟨(R u15 Z1565 15),(R Z5212 u87 87),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2344,Z6078,Z2344,Z2344⟩⟩,⟨⟨(R u15 Z295 15),Z3531,Z7453,(R u15 Z295 15)⟩,⟨Z1127,Z4373,Z1127,Z1127⟩,⟨Z1746,Z5358,Z1746,Z1746⟩,⟨Z2599,Z6336,Z2599,Z2599⟩⟩,⟨⟨Z543,Z3719,(R Z7803 u108 108),Z543⟩,⟨Z1317,Z4557,Z1317,Z1317⟩,⟨Z1946,Z5543,Z1946,Z1946⟩,⟨(R u117 Z2743 117),Z6614,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u15 Z712 15),Z3884,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u124 Z1436 124),(R Z5067 u87 87),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2136,Z5756,Z2136,Z2136⟩,⟨(R (R u57 Z2929 57) u61 61),Z6934,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3331,(R Z7243 u108 108),(R u4 Z157 4)⟩,⟨(R u4 Z986 4),Z4260,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1606,(R Z5241 u87 87),Z1606,Z1606⟩,⟨Z2382,Z6140,Z2382,Z2382⟩⟩,⟨⟨(R u68 Z366 68),Z3577,Z7502,(R u68 Z366 68)⟩,⟨Z1197,Z4421,Z1197,Z1197⟩,⟨(R Z1790 u39 39),Z5413,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2645,Z6416,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z580 68),Z3776,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1349,Z4598,Z1349,Z1349⟩,⟨(R u103 Z2008 103),Z5582,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2760 53),Z6727,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z758,Z3959,Z758,Z758⟩,⟨Z1495,Z5102,Z1495,Z1495⟩,⟨Z2180,Z5805,Z2180,Z2180⟩,⟨(R u121 Z2945 121),Z6982,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u63 (R u57 Z3011 57) 63),Z7083,(R u1 Z16 1)⟩,⟨Z869,Z4165,Z869,Z869⟩,⟨(R u78 Z1529 78),Z5134,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2230,Z5974,Z2230,Z2230⟩⟩,⟨⟨(R u1 Z181 1),Z3415,Z7301,(R u1 Z181 1)⟩,⟨(R u117 Z1059 117),Z4306,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1643,(R Z5298 u87 87),Z1643,Z1643⟩,⟨(R u112 (R u103 Z2432 103) 112),Z6217,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩⟩,⟨⟨(R u65 Z431 65),Z3625,(R Z7600 u108 108),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),Z4452,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u68 Z1857 68),Z5465,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2697 124),Z6540,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u78 Z683 78),Z3809,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1387,Z4641,Z1387,Z1387⟩,⟨(R u112 (R u103 Z2058 103) 112),Z5630,(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u63 (R u53 Z2821 53) 63),Z6839,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u124 (R Z3102 u108 108) 124),Z7154,(R u65 Z33 65)⟩,⟨Z913,(R Z4200 u87 87),Z913,Z913⟩,⟨Z1553,Z5185,Z1553,Z1553⟩,⟨Z2295,Z6034,Z2295,Z2295⟩⟩,⟨⟨(R Z249 u14 14),Z3473,Z7413,(R Z249 u14 14)⟩,⟨Z1103,Z4350,Z1103,Z1103⟩,⟨(R u65 Z1703 65),Z5336,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6298,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z493,Z3675,Z7661,Z493⟩,⟨Z1299,Z4490,Z1299,Z1299⟩,⟨(R u117 Z1917 117),Z5512,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2728 53),Z6572,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z699 78),Z3868,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1421,Z4703,Z1421,Z1421⟩,⟨(R u57 Z2097 57),Z5676,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2907 u128 128),Z6911,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3209,Z7198,(R u68 (R u65 Z116 65) 68)⟩,⟨Z958,(R Z4234 u87 87),Z958,Z958⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5220 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2348,Z6086,Z2348,Z2348⟩⟩,⟨⟨(R u4 Z335 4),Z3539,Z7470,(R u4 Z335 4)⟩,⟨Z1146,Z4397,Z1146,Z1146⟩,⟨Z1755,Z5376,Z1755,Z1755⟩,⟨Z2605,Z6353,Z2605,Z2605⟩⟩,⟨⟨(R u4 Z548 4),Z3729,Z7815,(R u4 Z548 4)⟩,⟨Z1328,Z4566,Z1328,Z1328⟩,⟨Z1961,Z5549,Z1961,Z1961⟩,⟨(R u117 Z2748 117),(R Z6634 u108 108),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 Z716 15),Z3892,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1447,Z5075,Z1447,Z1447⟩,⟨Z2147,Z5763,Z2147,Z2147⟩,⟨(R u121 Z2933 121),Z6940,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3351,Z7251,(R u68 Z161 68)⟩,⟨(R u68 Z999 68),Z4265,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u64 Z1613 64),(R Z5249 u87 87),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u112 Z2386 112),Z6162,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u68 Z373 68),Z3585,Z7514,(R u68 Z373 68)⟩,⟨Z1219,Z4430,Z1219,Z1219⟩,⟨Z1805,Z5426,Z1805,Z1805⟩,⟨Z2649,(R Z6430 u108 108),Z2649,Z2649⟩⟩,⟨⟨(R Z595 u108 108),Z3783,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1364,Z4604,Z1364,Z1364⟩,⟨(R u103 Z2012 103),Z5592,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2780 117),Z6740,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u78 Z796 78),(R Z4124 u87 87),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1499,Z5107,Z1499,Z1499⟩,⟨(R Z2184 u108 108),Z5823,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u57 Z2953 57),Z6998,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3015 57),Z7098,(R u65 Z21 65)⟩,⟨Z882,Z4170,Z882,Z882⟩,⟨Z1533,Z5152,Z1533,Z1533⟩,⟨Z2235,Z5990,Z2235,Z2235⟩⟩,⟨⟨(R u65 Z206 65),Z3422,Z7334,(R u65 Z206 65)⟩,⟨Z1082,Z4317,Z1082,Z1082⟩,⟨Z1653,(R Z5305 u87 87),Z1653,Z1653⟩,⟨(R u112 Z2489 112),Z6234,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨Z456,Z3635,Z7643,Z456⟩,⟨(R u121 Z1265 121),Z4461,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u53 Z1877 53),Z5477,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u124 Z2703 124),Z6545,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u78 Z687 78),Z3828,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1391,Z4674,Z1391,Z1391⟩,⟨(R u112 (R u103 Z2064 103) 112),Z5643,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,⟨Z2859,Z6878,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u121 (R u117 Z3148 117) 121),Z7176,(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,(R Z4205 u87 87),Z917,Z917⟩,⟨(R u63 Z1557 63),(R Z5195 u87 87),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2318 u61 61),Z6046,(R Z2318 u61 61),(R Z2318 u61 61)⟩⟩,⟨⟨(R u78 Z262 78),Z3493,Z7425,(R u78 Z262 78)⟩,⟨Z1114,Z4356,Z1114,Z1114⟩,⟨Z1724,Z5343,Z1724,Z1724⟩,⟨Z2560,Z6310,Z2560,Z2560⟩⟩,⟨⟨(R u15 Z512 15),Z3691,Z7714,(R u15 Z512 15)⟩,⟨Z1303,Z4497,Z1303,Z1303⟩,⟨Z1929,Z5517,Z1929,Z1929⟩,⟨(R u53 Z2735 53),Z6586,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z703 78),Z3876,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1426,Z4715,Z1426,Z1426⟩,⟨(R u121 Z2117 121),Z5685,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2914 57),Z6917,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R u64 (R u63 Z3268 63) 64),Z7205,(R u4 Z149 4)⟩,⟨(R Z968 u87 87),(R Z4238 u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5226 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2365,Z6118,Z2365,Z2365⟩⟩,⟨⟨(R u4 Z345 4),Z3563,Z7489,(R u4 Z345 4)⟩,⟨Z1155,Z4404,Z1155,Z1155⟩,⟨Z1763,Z5388,Z1763,Z1763⟩,⟨Z2609,Z6368,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z557 4),Z3735,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1335,Z4574,Z1335,Z1335⟩,⟨Z1971,Z5560,Z1971,Z1971⟩,⟨(R u117 Z2752 117),(R Z6654 u108 108),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u15 Z720 15),Z3914,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1464,Z5080,Z1464,Z1464⟩,⟨Z2154,Z5777,Z2154,Z2154⟩,⟨(R u121 Z2937 121),Z6946,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3357,Z7255,(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),Z4276,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u64 Z1622 64),(R Z5256 u87 87),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u112 (R u78 Z2390 78) 112),Z6182,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩⟩,⟨⟨Z387,Z3591,Z7548,Z387⟩,⟨Z1226,Z4434,Z1226,Z1226⟩,⟨(R u4 Z1822 4),Z5433,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2663,Z6460,Z2663,Z2663⟩⟩,⟨⟨(R u15 Z615 15),Z3789,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1369,Z4608,Z1369,Z1369⟩,⟨(R u103 Z2024 103),Z5608,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2784 117),Z6754,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u112 (R u78 Z800 78) 112),Z4134,(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨Z1504,Z5113,Z1504,Z1504⟩,⟨(R Z2188 u108 108),Z5830,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7027 u108 108),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3039 121),Z7137,(R u65 Z25 65)⟩,⟨Z895,Z4181,Z895,Z895⟩,⟨(R u78 Z1538 78),Z5161,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R Z2239 u108 108),Z6000,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R u65 Z213 65),Z3441,Z7371,(R u65 Z213 65)⟩,⟨Z1093,Z4329,Z1093,Z1093⟩,⟨(R Z1658 u128 128),Z5325,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R u112 (R Z2503 u108 108) 112) u128 128),Z6254,(R (R u112 (R Z2503 u108 108) 112) u128 128),(R (R u112 (R Z2503 u108 108) 112) u128 128)⟩⟩,⟨⟨(R Z466 u14 14),Z3642,(R Z7647 u108 108),(R Z466 u14 14)⟩,⟨(R u121 Z1274 121),Z4473,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5486,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u124 Z2709 124),(R Z6550 u108 108),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u78 Z691 78),Z3835,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1395,Z4680,Z1395,Z1395⟩,⟨(R u112 Z2071 112),Z5664,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2878,Z6898,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u64 Z3171 64),Z7182,(R u68 (R u65 Z63 65) 68)⟩,⟨Z930,(R Z4214 u87 87),Z930,Z930⟩,⟨(R u15 Z1561 15),(R Z5204 u87 87),(R u15 Z1561 15),(R u15 Z1561 15)⟩,⟨Z2325,Z6064,Z2325,Z2325⟩⟩,⟨⟨(R u78 Z274 78),Z3505,Z7445,(R u78 Z274 78)⟩,⟨Z1123,Z4364,Z1123,Z1123⟩,⟨Z1735,Z5348,Z1735,Z1735⟩,⟨Z2583,Z6322,Z2583,Z2583⟩⟩,⟨⟨Z529,Z3710,Z7770,Z529⟩,⟨Z1312,Z4506,Z1312,Z1312⟩,⟨Z1937,Z5524,Z1937,Z1937⟩,⟨(R u117 Z2739 117),Z6602,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u15 Z708 15),Z3880,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1431,(R Z5060 u87 87),Z1431,Z1431⟩,⟨(R u121 Z2125 121),Z5700,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),Z6923,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3317,Z7224,(R u4 Z153 4)⟩,⟨(R u4 Z978 4),(R Z4247 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5233 u87 87),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6132,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩⟩,⟨⟨(R u4 Z352 4),Z3570,Z7493,(R u4 Z352 4)⟩,⟨Z1185,Z4413,Z1185,Z1185⟩,⟨Z1779,Z5404,Z1779,Z1779⟩,⟨Z2623,Z6378,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z564 4),Z3741,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1339,Z4584,Z1339,Z1339⟩,⟨Z1975,Z5573,Z1975,Z1975⟩,⟨(R u53 Z2756 53),(R Z6682 u108 108),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u15 Z725 15),Z3927,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1472 u61 61),Z5089,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2162,Z5792,Z2162,Z2162⟩,⟨(R u121 Z2941 121),Z6961,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3375,Z7275,(R u68 Z169 68)⟩,⟨(R u68 Z1015 68),Z4290,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u64 Z1626 64),(R Z5273 u87 87),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u78 Z2394 78),Z6196,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u65 Z415 65),Z3596,Z7569,(R u65 Z415 65)⟩,⟨(R Z1231 u87 87),Z4439,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u4 Z1833 4),Z5441,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,(R Z6474 u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u78 Z633 78),Z3797,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1374,Z4625,Z1374,Z1374⟩,⟨(R u103 Z2028 103),Z5613,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2788 117),Z6797,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z814 1),Z4141,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1511,Z5121,Z1511,Z1511⟩,⟨Z2198,Z5864,Z2198,Z2198⟩,⟨(R u121 Z2977 121),Z7040,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34590 ok34590)
