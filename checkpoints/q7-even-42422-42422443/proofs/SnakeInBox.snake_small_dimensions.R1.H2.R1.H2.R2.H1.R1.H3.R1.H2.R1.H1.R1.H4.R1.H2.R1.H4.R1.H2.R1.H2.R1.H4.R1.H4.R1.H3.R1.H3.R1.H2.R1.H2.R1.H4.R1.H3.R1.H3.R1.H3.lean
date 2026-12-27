import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s31387 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 8560226086891635212320) (lf 90117)) (node (lf 8191210140627843104918) (lf 126452763689062) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953832472922519257092) (lf 117656066375758) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1958115) (lf 7674485122781442850828) (lf 1958115) (lf 1958115))) (node (node (lf 1646725) (lf 3408249) (lf 1153030368606601272) (lf 1646725)) (node (lf 12416589993) (lf 6862999539014284247086) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 9372063008604333998182) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 6125039686479826386958) (lf 958547) (lf 958547))) (node (node (lf 14026940557) (lf 95666572329006) (lf 14026940557) (lf 14026940557)) (node (lf 7583703057) (lf 1116991671688069172) (lf 7583703057) (lf 7583703057)) (node (lf 122609976631495) (lf 1022407285433204758) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905775325369) (lf 1153018271562596372) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12416458905) (lf 9060483150) (lf 12416458905) (lf 12416458905)) (node (lf 12416622761) (lf 8486466146488078221370) (lf 12416622761) (lf 12416622761)) (node (lf 1892455) (lf 140754334040102) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 140752387751958) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597573) (lf 3424599) (lf 1153029267752779812) (lf 1597573)) (node (lf 2886000675) (lf 139646433460231) (lf 2886000675) (lf 2886000675)) (node (lf 118210990497987) (lf 1117010363385856086) (lf 118210990497987) (lf 118210990497987)) (node (lf 1974509) (lf 8559964867118130970636) (lf 1974509) (lf 1974509))) (node (node (lf 13624254603) (lf 3408255) (lf 8560226106682844512324) (lf 13624254603)) (node (lf 12550758563) (lf 9150422825756193669166) (lf 12550758563) (lf 12550758563)) (node (lf 101553901350691461164236816) (lf 1022424876948422668) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056403) (lf 7010591488410552565774) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 1080962875676033076) (lf 10403111059) (lf 10403111059)) (node (lf 1532083) (lf 9371909858729212428340) (lf 1532083) (lf 1532083)) (node (lf 66526963769417) (lf 1022421579353014298) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056315) (lf 140752387735572) (lf 2056315) (lf 2056315))) (node (node (lf 837756402512576650) (lf 1026938371845161046) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 483381) (lf 102262903668794) (lf 483381) (lf 483381)) (node (lf 66527500755045) (lf 1022435875017654328) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211543) (lf 1153025968546758682) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3408225) (lf 1153040263003439142) (lf 1155205)) (node (lf 8412526037914533249156) (lf 7896044219945569435678) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 125352647884890) (lf 5973352521) (lf 5973352521)) (node (lf 17114718439) (lf 7674638245168773726220) (lf 17114718439) (lf 17114718439))) (node (node (lf 43433863553039) (lf 963857190602063902) (lf 140752388292696) (lf 43433863553039)) (node (lf 26941189349391) (lf 1116988373153300526) (lf 26941189349391) (lf 26941189349391)) (node (lf 1777875) (lf 1022418280012775438) (lf 1777875) (lf 1777875)) (node (lf 2007269) (lf 1044957168870948878) (lf 2007269) (lf 2007269))) (node (node (lf 1253525) (lf 102261024309253) (lf 1253525) (lf 1253525)) (node (lf 828761849185206420) (lf 9371972909123995729972) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1558312547386998810) (lf 1022425977802244128) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 141304358887647) (lf 1153009475603660822) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 18144022421519) (lf 131950455947354) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325087) (lf 1144016568390221882) (lf 12819325087) (lf 12819325087)) (node (lf 132506789404901) (lf 1022435875822960708) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260709) (lf 7674593220167616217120) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335877) (lf 3391851) (lf 7674737344151785357360) (lf 335877)) (node (lf 3288670247) (lf 8412679154799943008286) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 131949717749856) (lf 6107553867) (lf 6107553867)) (node (lf 132507057856721) (lf 7674512145478718750734) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1140973581) (lf 837765197262700590) (lf 1140973581) (lf 1140973581)) (node (lf 131404458762415) (lf 837768491972378676) (lf 131404458762415) (lf 131404458762415)) (node (lf 1098997070428668052) (lf 1022408384810631188) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2089207) (lf 7231844334202947633172) (lf 2089207) (lf 2089207))) (node (node (lf 2214797335) (lf 9060433996) (lf 2214797335) (lf 2214797335)) (node (lf 12013854871) (lf 1080966172667117626) (lf 12013854871) (lf 12013854871)) (node (lf 1876195) (lf 138003608797220) (lf 1876195) (lf 1876195)) (node (lf 3195139) (lf 7674674279463350894614) (lf 3195139) (lf 3195139))) (node (node (lf 122606352326807) (lf 139647037456480) (lf 122606352326807) (lf 122606352326807)) (node (lf 466977) (lf 8322236492) (lf 466977) (lf 466977)) (node (lf 9150634525732254580904) (lf 1044959922079203408) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178809) (lf 7231979448788838760480) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 286727) (lf 3359055) (lf 140752387833888) (lf 286727)) (node (lf 1318945) (lf 1117024658043895920) (lf 1318945) (lf 1318945)) (node (lf 13490495683) (lf 8322285646) (lf 13490495683) (lf 13490495683)) (node (lf 1859787) (lf 6051198665889813790732) (lf 1859787) (lf 1859787))) (node (node (lf 1384601) (lf 3506553) (lf 140752388030520) (lf 1384601)) (node (lf 1400875) (lf 8486313017503677579310) (lf 1400875) (lf 1400875)) (node (lf 44535523155985) (lf 1144050653250683000) (lf 44535523155985) (lf 44535523155985)) (node (lf 679987) (lf 999887087736193038) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252850316) (lf 98964972601396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16174686383) (lf 98962489589812) (lf 16174686383) (lf 16174686383)) (node (lf 122609976533143) (lf 1022424877619511318) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641238713) (lf 1153022669609173012) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1269787) (lf 126452763508814) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 9371909862027747311674) (lf 16711622809) (lf 16711622809)) (node (lf 108203214782563297027211302) (lf 1022424879364341808) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3162383) (lf 7674566195271317061658) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3211609) (lf 140752387866660) (lf 1597575)) (node (lf 8338730055520019054755) (lf 7895990176750040891422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035937878814244998) (lf 117656066457686) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523751535) (lf 6493974566855176880140) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476885643) (lf 3539327) (lf 999913479773749318) (lf 11476885643)) (node (lf 11879620749) (lf 95663954690094) (lf 11879620749) (lf 11879620749)) (node (lf 16107839632) (lf 124809469067276) (lf 16107839632) (lf 16107839632)) (node (lf 1728691) (lf 8560117990604973473806) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 98965107212340) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 1080962874132348980) (lf 12550824083) (lf 12550824083)) (node (lf 103972048137830297584074776) (lf 1022435873004388378) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1007675) (lf 7010456384819777716246) (lf 1007675) (lf 1007675))) (node (node (lf 10403094669) (lf 1080981567373705302) (lf 10403094669) (lf 10403094669)) (node (lf 1564735) (lf 9150611983537613340730) (lf 1564735) (lf 1564735)) (node (lf 62129454243913) (lf 140752723574840) (lf 62129454243913) (lf 62129454243913)) (node (lf 3326231) (lf 1153040262198132762) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3514795) (lf 7231952435987167510576) (lf 1105927)) (node (lf 10847144904496058220550) (lf 8855274911780210950174) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399367) (lf 1117024657037197402) (lf 14027399367) (lf 14027399367)) (node (lf 62129454063665) (lf 7674674273965792755724) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81605370723237347941498886) (lf 1026907585385365534) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 25841409253391) (lf 1116988373153349678) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728661) (lf 936826794463068174) (lf 1728661) (lf 1728661)) (node (lf 8523817079) (lf 6789077440436839301140) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256524826167014998022) (lf 1035930177802911802) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1098977826827436180) (lf 9371981916323250487348) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967029918) (lf 1044959918857977888) (lf 14967029918) (lf 14967029918)) (node (lf 9445881521099734106302) (lf 1153011674626949142) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 34636696870935) (lf 8322236423) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819226783) (lf 8322138188) (lf 12819226783) (lf 12819226783)) (node (lf 132506789404841) (lf 140754334285892) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227943) (lf 6789194540624220913696) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598033) (lf 3375473) (lf 1153035865627951152) (lf 598033)) (node (lf 3825541157) (lf 1116979577060278302) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386436) (lf 8855473108646722584676) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507057660081) (lf 5903633721598635327502) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214731789) (lf 963865986829303854) (lf 2214731789) (lf 2214731789)) (node (lf 105015105872015) (lf 8412553066105004310580) (lf 105015105872015) (lf 105015105872015)) (node (lf 12618104419557713788998) (lf 1022425976996937748) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2039929) (lf 8560009907512451268628) (lf 2039929) (lf 2039929))) (node (node (lf 3825410069) (lf 126452763508812) (lf 3825410069) (lf 3825410069)) (node (lf 16577257623) (lf 963872580610670650) (lf 16577257623) (lf 16577257623)) (node (lf 1876069) (lf 1022413883576811558) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 7674701301061115166742) (lf 3416479) (lf 3416479))) (node (node (lf 87421577519247) (lf 1117018060839911524) (lf 87421577519247) (lf 87421577519247)) (node (lf 1597507) (lf 125352647884876) (lf 1597507) (lf 1597507)) (node (lf 893003) (lf 124809469689944) (lf 893003) (lf 893003)) (node (lf 3522875) (lf 999903581618815008) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3490127) (lf 6789194542823244169252) (lf 548875)) (node (lf 6509830169) (lf 1144046255204073479) (lf 6509830169) (lf 6509830169)) (node (lf 1026930679425286276) (lf 1080990361923141710) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023323630321834) (lf 8559955859918876213260) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1138699) (lf 3391869) (lf 7969930293024530235454) (lf 1138699)) (node (lf 10994520702000933650442) (lf 837765193303277614) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62127843434513) (lf 1022399588180606988) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007267) (lf 8560027918612425900046) (lf 2007267) (lf 2007267))) (node (node (lf 3422724115) (lf 963869285364187188) (lf 3422724115) (lf 3422724115)) (node (lf 16174686353) (lf 1116991671688085556) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061571222) (lf 124809469149206) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956054201) (lf 7674728321559367811092) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10404369013426299748362) (lf 131950455947342) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1531963) (lf 1080966172667232314) (lf 1531963) (lf 1531963)) (node (lf 135805189808295) (lf 1044959919931719728) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326223) (lf 1153012774407028762) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3359067) (lf 1153018272770555942) (lf 1335443)) (node (lf 88255274414891845003001860) (lf 6862999530218191224862) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 1080981566635507798) (lf 1646665) (lf 1646665)) (node (lf 7449927759) (lf 8560009903114404757516) (lf 7449927759) (lf 7449927759))) (node (node (lf 1206973497100812292) (lf 125353386082309) (lf 1044957172629045318) (lf 1206973497100812292)) (node (lf 129754184630436) (lf 1035923578652573742) (lf 129754184630436) (lf 129754184630436)) (node (lf 6107619411) (lf 140754333827084) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 1153025967741452302) (lf 8121131109) (lf 8121131109))) (node (node (lf 1243006692703223812) (lf 102263641702458) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 3825639445) (lf 1026919677798645812) (lf 3825639445) (lf 3825639445)) (node (lf 14564384921) (lf 1022407286104293408) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 6493974572352735019030) (lf 2089087) (lf 2089087))) (node (node (lf 1319061) (lf 1144031962022789206) (lf 1319061) (lf 1319061)) (node (lf 4228243487) (lf 9150620990736868098106) (lf 4228243487) (lf 4228243487)) (node (lf 66528037642341) (lf 1022431477373730878) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277083) (lf 7010501426313609642016) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581639) (lf 3408231) (lf 1153022671488221232) (lf 581639)) (node (lf 127005338443943) (lf 86866653708318) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270277) (lf 139646433460314) (lf 14564270277) (lf 14564270277)) (node (lf 13577312605488242360368) (lf 1153029266142167052) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 96217938927759) (lf 1116979578067157022) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 9150611976940543574062) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1777813) (lf 138003608616974) (lf 1777813) (lf 1777813)) (node (lf 8523800663) (lf 5903651739295679725588) (lf 8523800663) (lf 8523800663))) (node (node (lf 10671562903) (lf 1116994971229945914) (lf 10671562903) (lf 10671562903)) (node (lf 12416606359) (lf 9372062981116543303732) (lf 12416606359) (lf 12416606359)) (node (lf 139652943757470) (lf 1022418281489170468) (lf 139652943757470) (lf 139652943757470)) (node (lf 141304358969585) (lf 6789194535126662774806) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10551816850933027094542) (lf 125351037239301) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 1144019321196232862) (lf 1080981565829988428) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 132506789388489) (lf 138003609075782) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359023) (lf 999895885037305888) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760605869320014184452) (lf 3482023) (lf 1153049059767681072) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 1116979577060327454) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 9150666049822886068324) (lf 44535523106831) (lf 44535523106831)) (node (lf 141303419117745) (lf 7674521152677973508110) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5436088337) (lf 1026916381478387758) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 837768495059386420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110882003) (lf 124809469132820) (lf 122610110882003) (lf 122610110882003)) (node (lf 13872496543863466033208) (lf 7674584206371291693076) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5973155865) (lf 136348502523980) (lf 5973155865) (lf 5973155865)) (node (lf 1107986675349635222) (lf 1035930175722340410) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 107598678076771388835266596) (lf 1022425978204897318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178761) (lf 999906879482658838) (lf 3178761) (lf 3178761))) (node (node (lf 122606218076303) (lf 1144039658604183652) (lf 122606218076303) (lf 122606218076303)) (node (lf 13624713411) (lf 136347764326476) (lf 13624713411) (lf 13624713411)) (node (lf 909355) (lf 140754334449752) (lf 909355) (lf 909355)) (node (lf 3195205) (lf 8560172043696106668064) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 8560118002699601379364) (lf 77978150488493595035746308)) (node (lf 10805829777) (lf 1144050653250650119) (lf 10805829777) (lf 10805829777)) (node (lf 56630687948871) (lf 131949717749838) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389501029) (lf 6493929530858903093260) (lf 8389501029) (lf 8389501029))) (node (node (lf 2885804043) (lf 3506557) (lf 1153040264614051902) (lf 2885804043)) (node (lf 1400971) (lf 837765194645454894) (lf 1400971) (lf 1400971)) (node (lf 62128917192777) (lf 1022408384273760268) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023651) (lf 1153012773601722382) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 98965106982964) (lf 10134659219) (lf 10134659219)) (node (lf 1482931) (lf 8412679166894570913844) (lf 1482931) (lf 1482931)) (node (lf 1777753) (lf 1022405086678351898) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 1153030366190682132) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12550627475) (lf 139647037456462) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078618) (lf 1026922976333529146) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076843046387410583718) (lf 1022424879901212728) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277077) (lf 7674674281662374150170) (lf 3277077) (lf 3277077)))) (node (node (node (lf 106501) (lf 3490139) (lf 7674728331454972461094) (lf 106501)) (node (lf 125906229436579) (lf 810734802667208734) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 125351037239386) (lf 7047028807) (lf 7047028807)) (node (lf 7449731119) (lf 1153012773467504652) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155211) (lf 810734803405406238) (lf 1153040265822011472) (lf 1155211)) (node (lf 129754184581260) (lf 9150548926545760272430) (lf 129754184581260) (lf 129754184581260)) (node (lf 1728707) (lf 1022405085873045518) (lf 1728707) (lf 1728707)) (node (lf 7852564533) (lf 8560226076996030562318) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147925139) (lf 963872583764852794) (lf 12147925139) (lf 12147925139)) (node (lf 93091568007182266614972436) (lf 1144013269855109172) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711884953) (lf 1022418281220735008) (lf 16711884953) (lf 16711884953)) (node (lf 1720444884832075838) (lf 7674566193072293806102) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1302559) (lf 125353251864666) (lf 1302559) (lf 1302559)) (node (lf 69823216705583) (lf 1080966173472718906) (lf 69823216705583) (lf 69823216705583)) (node (lf 66528037642281) (lf 140752723623998) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244321) (lf 6494001599448057430048) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3178857) (lf 1153025970023153712) (lf 1630343)) (node (lf 15503581351) (lf 86867861684254) (lf 15503581351) (lf 15503581351)) (node (lf 15638143177) (lf 1144039658134208608) (lf 15638143177) (lf 15638143177)) (node (lf 141303419363537) (lf 1153040261258608652) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 783705509597364358) (lf 1144001175831429150) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524510351) (lf 1116988373421981742) (lf 97318524510351) (lf 97318524510351)) (node (lf 2007237) (lf 1022399588717477908) (lf 2007237) (lf 2007237)) (node (lf 16712130775) (lf 6125039689778361270292) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429708439) (lf 102263642095674) (lf 14429708439) (lf 14429708439)) (node (lf 12416508055) (lf 102260621803578) (lf 12416508055) (lf 12416508055)) (node (lf 193520556703776) (lf 936838889090973732) (lf 193520556703776) (lf 193520556703776)) (node (lf 17249059056) (lf 7969786155846221561878) (lf 17249059056) (lf 17249059056))) (node (node (lf 105014166282395) (lf 131950455947360) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228325425) (lf 6443188300) (lf 4228325425) (lf 4228325425)) (node (lf 136905372803241) (lf 1022435876628267088) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522863) (lf 7674674284960909033504) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646727) (lf 3424627) (lf 7674728341350577111096) (lf 1646727)) (node (lf 15637749927) (lf 1035914784036143134) (lf 15637749927) (lf 15637749927)) (node (lf 100949364581849158054887438) (lf 1144039658134405220) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9445818464107209818288) (lf 6493947546356924235790) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11879456911) (lf 1080959577141149742) (lf 11879456911) (lf 11879456911)) (node (lf 8781505959233624260750) (lf 98962086920244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653084887) (lf 140754333892628) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303956299993) (lf 7010555462912068419604) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14563877015) (lf 139646903238732) (lf 14563877015) (lf 14563877015)) (node (lf 8120639541) (lf 1144016568389845050) (lf 8120639541) (lf 8120639541)) (node (lf 9003074085041039229124) (lf 124809469280294) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293449) (lf 999913476552523798) (lf 3293449) (lf 3293449))) (node (node (lf 122608365592727) (lf 1080990361923141639) (lf 122608365592727) (lf 122608365592727)) (node (lf 8338874188302428700867) (lf 117654187327566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941731) (lf 17181925598) (lf 1941731) (lf 1941731)) (node (lf 3342661) (lf 999907979665391648) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3375437) (lf 1153035864554209312) (lf 155653)) (node (lf 8191210140627843104910) (lf 126452897906790) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681079912863791333380) (lf 6443188302) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056431) (lf 1152999579327774732) (lf 2056431) (lf 2056431))) (node (node (lf 1253521) (lf 3424633) (lf 999913478834225208) (lf 1253521)) (node (lf 15637815465) (lf 810743595673223214) (lf 15637815465) (lf 15637815465)) (node (lf 44535523156041) (lf 1144040757646032998) (lf 44535523156041) (lf 44535523156041)) (node (lf 974931) (lf 6493974567954688507918) (lf 974931) (lf 974931))) (node (node (lf 11879587985) (lf 1144009971924451374) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 98964368621620) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609976631447) (lf 1022408384944848918) (lf 122609976631447) (lf 122609976631447)) (node (lf 141303956283625) (lf 7231952420594004721684) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14563942553) (lf 125353251864654) (lf 14563942553) (lf 14563942553)) (node (lf 12416622745) (lf 8855401027962940342330) (lf 12416622745) (lf 12416622745)) (node (lf 57731273252903) (lf 1022418282294476848) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260685) (lf 1153049058022850582) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1138823) (lf 3473751) (lf 1153030367264423972) (lf 1138823)) (node (lf 11208532131) (lf 139647037456508) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 117656066408534) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941733) (lf 1153003977374351372) (lf 1941733) (lf 1941733))) (node (node (lf 10403045515) (lf 3441023) (lf 1153035866970128452) (lf 10403045515)) (node (lf 12550758539) (lf 837765196524503086) (lf 12550758539) (lf 12550758539)) (node (lf 16107839688) (lf 1022425976460066828) (lf 16107839688) (lf 16107839688)) (node (lf 2056371) (lf 7231952417295469838350) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 1116991672560844852) (lf 12013723795) (lf 12013723795)) (node (lf 1466531) (lf 98962489688116) (lf 1466531) (lf 1466531)) (node (lf 66526963769369) (lf 1022424877887946778) (lf 66526963769369) (lf 66526963769369)) (node (lf 1024123) (lf 1153049057888632852) (lf 1024123) (lf 1024123))) (node (node (lf 10805797013) (lf 1035945570965700694) (lf 10805797013) (lf 10805797013)) (node (lf 1024059) (lf 1144016568389992506) (lf 1024059) (lf 1024059)) (node (lf 57731273498697) (lf 124809469427768) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227927) (lf 999913476820959258) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1220741) (lf 3440993) (lf 140752387883046) (lf 1220741)) (node (lf 1368103) (lf 837756398149779486) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1080990361923141722) (lf 7047094345) (lf 7047094345)) (node (lf 16040911023) (lf 8560081960708442816524) (lf 16040911023) (lf 16040911023))) (node (node (lf 43433863667727) (lf 86870344810526) (lf 1153049062452035672) (lf 43433863667727)) (node (lf 34637904994343) (lf 95665833852974) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564352197) (lf 1022421578547707918) (lf 14564352197) (lf 14564352197)) (node (lf 16443547829) (lf 140752387686414) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147957909) (lf 102263641866298) (lf 12147957909) (lf 12147957909)) (node (lf 1098979476296319140) (lf 8855473082258443518004) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12765696388194831515674) (lf 1022431475360464928) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304358756543) (lf 6789140491931134230550) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 34636831121431) (lf 136348502523994) (lf 34636831121431) (lf 34636831121431)) (node (lf 17114325179) (lf 6443089996) (lf 17114325179) (lf 17114325179)) (node (lf 136904835916005) (lf 124809469526084) (lf 136904835916005) (lf 136904835916005)) (node (lf 3309861) (lf 999890387479085088) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598021) (lf 3457387) (lf 1153030368069730352) (lf 598021)) (node (lf 3825541159) (lf 9150548917749667250206) (lf 3825541159) (lf 3825541159)) (node (lf 13624688778) (lf 136347764326496) (lf 13624688778) (lf 13624688778)) (node (lf 132507057856689) (lf 999880490666328078) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214731791) (lf 95666437718062) (lf 2214731791) (lf 2214731791)) (node (lf 131403519221903) (lf 7896044232040197341236) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 1022418280415428628) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 7674566191972782178324) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410071) (lf 9060483148) (lf 3825410071) (lf 3825410071)) (node (lf 12819161239) (lf 1116994970222952506) (lf 12819161239) (lf 12819161239)) (node (lf 1892579) (lf 1044959919126413348) (lf 1892579) (lf 1892579)) (node (lf 3227907) (lf 999900282412793878) (lf 3227907) (lf 3227907))) (node (node (lf 105014166282383) (lf 1035953265466703877) (lf 105014166282383) (lf 105014166282383)) (node (lf 401441) (lf 125351037239372) (lf 401441) (lf 401441)) (node (lf 9150666052579047833768) (lf 140751447810128) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3277113) (lf 7305766425083811184672) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548871) (lf 3408207) (lf 1153049058693939232) (lf 548871)) (node (lf 2214846489) (lf 131950321827952) (lf 2214846489) (lf 2214846489)) (node (lf 125907571876035) (lf 1035953265466703950) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859755) (lf 6493920523659648335884) (lf 1859755) (lf 1859755))) (node (node (lf 1646745) (lf 3187075) (lf 1153029269497610302) (lf 1646745)) (node (lf 3154468899) (lf 8855247898978539700270) (lf 3154468899) (lf 3154468899)) (node (lf 53331750412361) (lf 124805308178464) (lf 53331750412361) (lf 53331750412361)) (node (lf 111830139851395718072385586) (lf 1153009475066789902) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1204243) (lf 98965106819124) (lf 1204243) (lf 1204243)) (node (lf 132503030849705) (lf 1026919677798498356) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804116066455) (lf 1022425977131155478) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641107641) (lf 7674701299961603538964) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 50031738740763) (lf 126452897726542) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614280873) (lf 102261024571450) (lf 136901614280873) (lf 136901614280873)) (node (lf 135805324288199) (lf 1022431476434206768) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211535) (lf 999887088541499418) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3227993) (lf 1153049058962374692) (lf 1204363)) (node (lf 1351717) (lf 8486285987109820284958) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 9150611998930776129622) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 7010483400919983849484) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 98965106622469) (lf 1153035867104346182) (lf 13624369291)) (node (lf 15906250917) (lf 1116988373153185838) (lf 15906250917) (lf 15906250917)) (node (lf 131955422724240) (lf 138003608600588) (lf 131955422724240) (lf 131955422724240)) (node (lf 9224480056518695862450) (lf 1153022669206519822) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7748434236364146507923) (lf 1144013270325116980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 1116991671688183860) (lf 1482805) (lf 1482805)) (node (lf 12691900407449987383320) (lf 138003608715290) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2089211) (lf 999883789738131478) (lf 2089211) (lf 2089211))) (node (node (lf 1269909) (lf 1117010364392734806) (lf 1269909) (lf 1269909)) (node (lf 4228341807) (lf 1026922977944174650) (lf 4228341807) (lf 4228341807)) (node (lf 62129454243881) (lf 140754334187576) (lf 62129454243881) (lf 62129454243881)) (node (lf 3162395) (lf 140752387784730) (lf 3162395) (lf 3162395)))) (node (node (node (lf 122887) (lf 3391845) (lf 7674674293757002055728) (lf 122887)) (node (lf 10847144907794660253702) (lf 9150422816960100646942) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14564270279) (lf 131949717749850) (lf 14564270279) (lf 14564270279)) (node (lf 13577312605488510992464) (lf 8560117989505461846028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81605370723245044590043142) (lf 1026907585519583262) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34637770743823) (lf 95665833902126) (lf 34637770743823) (lf 34637770743823)) (node (lf 14161584277) (lf 1022431474152505358) (lf 14161584277) (lf 14161584277)) (node (lf 8121147495) (lf 7231799298206673846292) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517438318590189256710) (lf 1035930177937129530) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098979476296204436) (lf 9150666023434607001652) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 139652943757470) (lf 140752723378208) (lf 139652943757470) (lf 139652943757470)) (node (lf 9445881521099733975230) (lf 6789149499130388987926) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 34636696870927) (lf 9060712538) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 117653784674380) (lf 17114325167) (lf 17114325167)) (node (lf 136904835915977) (lf 1022431477910601798) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260711) (lf 7010555469509138186272) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335897) (lf 3408241) (lf 999917876343930928) (lf 335897)) (node (lf 7046766629) (lf 86869740830750) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386380) (lf 9150621013826612281444) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303419314385) (lf 6493929531958414721038) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3288473613) (lf 95666572050478) (lf 3288473613) (lf 3288473613)) (node (lf 131403384938639) (lf 8486340042399976734772) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419557713788950) (lf 936830092997951508) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66527500640313) (lf 1153009475469443092) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972893717) (lf 131948912148487) (lf 5972893717) (lf 5972893717)) (node (lf 855785096216887446) (lf 102260621819962) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 57731139018789) (lf 1022418281623388198) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 999903580947726358) (lf 3514795) (lf 3514795))) (node (node (lf 105014032031895) (lf 1117018059967332359) (lf 105014032031895) (lf 105014032031895)) (node (lf 4765294659) (lf 126452159529036) (lf 4765294659) (lf 4765294659)) (node (lf 892971) (lf 138003609223256) (lf 892971) (lf 892971)) (node (lf 3350935) (lf 8560145022098342395936) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3539279) (lf 8560081973902582349860) (lf 286739)) (node (lf 6509830161) (lf 1144046255808168048) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 1117019159478976590) (lf 1630279) (lf 1630279)) (node (lf 7584194661) (lf 1153002877862707212) (lf 7584194661) (lf 7584194661))) (node (node (lf 1006739467) (lf 3416479) (lf 999913479236878398) (lf 1006739467)) (node (lf 1433771) (lf 837765193437495342) (lf 1433771) (lf 1433771)) (node (lf 62127843418185) (lf 1022401787203895308) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007251) (lf 1153011674090078222) (lf 2007251) (lf 2007251))) (node (node (lf 5570207763) (lf 98964972716084) (lf 5570207763) (lf 5570207763)) (node (lf 1080961229026295952) (lf 98964368638004) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076770979996205891734) (lf 138003608682518) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136904835801273) (lf 7969876226739257507860) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10671579283) (lf 136348502523982) (lf 10671579283) (lf 10671579283)) (node (lf 4228341787) (lf 1116994970223067194) (lf 4228341787) (lf 4228341787)) (node (lf 9076870068535266394310) (lf 140752723509296) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178773) (lf 7010555466210603302938) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3391835) (lf 7674674288259443916838) (lf 1597587)) (node (lf 10773348927599102173188) (lf 810734800788160542) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 4899528773) (lf 1117010363654537302) (lf 4899528773) (lf 4899528773)) (node (lf 7449927727) (lf 1153009474932572172) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797105876965343236) (lf 126452897726469) (lf 140752388145222) (lf 9887797105876965343236)) (node (lf 1062946280492531852) (lf 1080959575597367342) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 6107586627) (lf 1022398488803180558) (lf 6107586627) (lf 6107586627)) (node (lf 8121131061) (lf 1153029266276384782) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182836929063844724740) (lf 102263507501114) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 1035926877187604532) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043081) (lf 1022408385615937568) (lf 136903762043081) (lf 136903762043081)) (node (lf 1720444884832141422) (lf 6789122477532624715798) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1319053) (lf 1144031962157006934) (lf 1319053) (lf 1319053)) (node (lf 8523341871) (lf 1035930177198932026) (lf 8523341871) (lf 8523341871)) (node (lf 62129454227497) (lf 1022435875420307518) (lf 62129454227497) (lf 62129454227497)) (node (lf 3408159) (lf 7231862355198526914592) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1171591) (lf 3424615) (lf 7674701315354766327856) (lf 1171591)) (node (lf 15503532199) (lf 963857187447865374) (lf 15503532199) (lf 15503532199)) (node (lf 15638012101) (lf 1035953265466703968) (lf 15638012101) (lf 15638012101)) (node (lf 13577312604388730732592) (lf 1153030365653811212) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 96217938911371) (lf 86870345089054) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 8855473078959908634670) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443449541) (lf 1044959917650018318) (lf 16443449541) (lf 16443449541)) (node (lf 7986798679) (lf 7674539170375017906196) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429659287) (lf 102262903357445) (lf 14429659287) (lf 14429659287)) (node (lf 12819308711) (lf 1144013269855338548) (lf 12819308711) (lf 12819308711)) (node (lf 53332287299617) (lf 1022421580024102948) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304291852528) (lf 7010555464011580047382) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 10551816850382935736334) (lf 126450683084805) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516153) (lf 1117010363385823308) (lf 516153) (lf 516153)) (node (lf 132506789388457) (lf 1044959921408114758) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408175) (lf 8560081971703559094304) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1187975) (lf 3506545) (lf 7674701319752812838968) (lf 1187975)) (node (lf 11342766245) (lf 86869740879902) (lf 11342766245) (lf 11342766245)) (node (lf 43435743043599) (lf 1080989263216902244) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445818464107210014928) (lf 999881590177972238) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5436219409) (lf 1035923580733145134) (lf 5436219409) (lf 5436219409)) (node (lf 8781442908838841073806) (lf 9371783757939645825076) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441748167) (lf 138003608666132) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872496543862660726840) (lf 8560027921910960783380) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10268893333) (lf 8322121733) (lf 10268893333) (lf 10268893333)) (node (lf 1107989974287171734) (lf 1080966172667134010) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 130307766132901) (lf 936839988602601510) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211529) (lf 8560172038198548529174) (lf 3211529) (lf 3211529))) (node (node (lf 122608365592731) (lf 1144039658134208519) (lf 122608365592731) (lf 122608365592731)) (node (lf 13624729795) (lf 1144050653250650188) (lf 13624729795) (lf 13624729795)) (node (lf 614443) (lf 127558584352872) (lf 614443) (lf 614443)) (node (lf 3227973) (lf 1153029267484344352) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 7674701308757696561188) (lf 1138821)) (node (lf 88521290481808) (lf 1144050653854679160) (lf 88521290481808) (lf 88521290481808)) (node (lf 98530627489893313900199942) (lf 136347764326478) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693645) (lf 6789077436038792790028) (lf 7315693645) (lf 7315693645))) (node (node (lf 9597722763) (lf 3539325) (lf 140752388079678) (lf 9597722763)) (node (lf 11745452195) (lf 8412553062806469427246) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192721) (lf 1022413881831981068) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023635) (lf 7010555459613533536270) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 1026919677798285319) (lf 10403094675) (lf 10403094675)) (node (lf 12550840499) (lf 8855401024664405458996) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348809) (lf 1022407285701640218) (lf 53332287348809) (lf 53332287348809)) (node (lf 9187586568371679461560) (lf 999913476418306068) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550627467) (lf 117656804606038) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998013082) (lf 1035930175722487866) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076870067985174806694) (lf 1022425979412856888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293461) (lf 1153022670011826202) (lf 3293461) (lf 3293461)))) (node (node (node (lf 172037) (lf 3539291) (lf 1153030367398641702) (lf 172037)) (node (lf 12148088997) (lf 9371756724247253647390) (lf 12148088997) (lf 12148088997)) (node (lf 5436416069) (lf 136347495694426) (lf 5436416069) (lf 5436416069)) (node (lf 16175194343) (lf 6789194529629104635916) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187981) (lf 837756401169678366) (lf 1044957173300133968) (lf 1187981)) (node (lf 1433647) (lf 963865986091106350) (lf 1433647) (lf 1433647)) (node (lf 1728659) (lf 1022407284896333838) (lf 1728659) (lf 1728659)) (node (lf 16712114405) (lf 1153035863346249742) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220755) (lf 963872580610506759) (lf 1220755) (lf 1220755)) (node (lf 101716973740197) (lf 8855464075059188760628) (lf 101716973740197) (lf 101716973740197)) (node (lf 1117012018962432152) (lf 1022421579755667488) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14093884496544902529086) (lf 7969714098252183502870) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18144022454295) (lf 125353386082394) (lf 18144022454295) (lf 18144022454295)) (node (lf 69823216705567) (lf 9372026955618059157562) (lf 69823216705567) (lf 69823216705567)) (node (lf 108807751456828358694338600) (lf 140754334236734) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178789) (lf 6789149504627947126816) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204807) (lf 3211625) (lf 7674728336952530599984) (lf 204807)) (node (lf 8486285992611741450374) (lf 1035914782559551518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 1080990361923141728) (lf 1663051) (lf 1663051)) (node (lf 141303419363505) (lf 140752387670028) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 783713206245908614) (lf 810743599498428462) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 105015240155303) (lf 9372062977818008420398) (lf 105015240155303) (lf 105015240155303)) (node (lf 1613973) (lf 1022401787740766228) (lf 1613973) (lf 1613973)) (node (lf 2040055) (lf 6493974571253223391252) (lf 2040055) (lf 2040055))) (node (node (lf 7895918115861830975622) (lf 1144016568994218042) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16577405095) (lf 102261024456762) (lf 16577405095) (lf 16577405095)) (node (lf 1585320401054597152) (lf 1022431475628900388) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 141304291852528) (lf 999895884366217238) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 122606352326811) (lf 8322285573) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228325409) (lf 125351037190220) (lf 4228325409) (lf 4228325409)) (node (lf 9150666052579048063176) (lf 122059750137936) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211569) (lf 999900283083882528) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1187973) (lf 3506547) (lf 8560172056890246201400) (lf 1187973)) (node (lf 11879653541) (lf 1080950780309930014) (lf 11879653541) (lf 11879653541)) (node (lf 12322920481182758551566) (lf 1080990362728530022) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 9445818464106941382832) (lf 7010456380421731205134) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14026940559) (lf 1116988373152940039) (lf 14026940559) (lf 14026940559)) (node (lf 1450033) (lf 98962489573428) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 1022401787874983958) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303956299961) (lf 7231916391796985692180) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10805780629) (lf 139647037456460) (lf 10805780629) (lf 10805780629)) (node (lf 66524279119913) (lf 963872580879171642) (lf 66524279119913) (lf 66524279119913)) (node (lf 9003074085041039229092) (lf 138003608813606) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326217) (lf 1153035863883120662) (lf 3326217) (lf 3326217))) (node (node (lf 122608365592719) (lf 1080990363466727526) (lf 122608365592719) (lf 122608365592719)) (node (lf 1613893) (lf 1026938369496236110) (lf 1613893) (lf 1613893)) (node (lf 2056429) (lf 140753059471464) (lf 2056429) (lf 2056429)) (node (lf 3162439) (lf 1153030366995988512) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 999917875270189088) (lf 90119)) (node (lf 8191210140627843072142) (lf 1144040758250029158) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11953940559313576148996) (lf 131948912263246) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1958091) (lf 5534689831825006821388) (lf 1958091) (lf 1958091))) (node (node (lf 1384593) (lf 3449251) (lf 8560226100085774745656) (lf 1384593)) (node (lf 15637881001) (lf 810743596478529582) (lf 15637881001) (lf 15637881001)) (node (lf 53331750412365) (lf 1117024657305698416) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 7010483402019495477262) (lf 974899) (lf 974899))) (node (node (lf 14027071633) (lf 837768495663366196) (lf 14027071633) (lf 14027071633)) (node (lf 11879702697) (lf 1144013269854945332) (lf 11879702697) (lf 11879702697)) (node (lf 118211661586583) (lf 1022413882503069718) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283609) (lf 7674674278363839266836) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14564139161) (lf 125353386082382) (lf 14564139161) (lf 14564139161)) (node (lf 16711622837) (lf 9150548933142830039098) (lf 16711622837) (lf 16711622837)) (node (lf 108203214782563847118798918) (lf 1022421580829409328) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293453) (lf 6493974574551758274586) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3490135) (lf 999913477492047908) (lf 1204359)) (node (lf 11476967587) (lf 6862972508620426952734) (lf 11476967587) (lf 11476967587)) (node (lf 127008023044291) (lf 1144031961552732246) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 1153006176397639692) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3473791) (lf 140752388128836) (lf 11476787339)) (node (lf 11879669925) (lf 9371783754641110941742) (lf 11879669925) (lf 11879669925)) (node (lf 14027391120) (lf 1022431474018287628) (lf 14027391120) (lf 14027391120)) (node (lf 1859795) (lf 7674674275065304383502) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 1116991671687872519) (lf 14161207443) (lf 14161207443)) (node (lf 1466515) (lf 1026919677798596660) (lf 1466515) (lf 1466515)) (node (lf 12691792317210438467608) (lf 1022425977399590938) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1040507) (lf 5903651740395191353366) (lf 1040507) (lf 1040507))) (node (node (lf 10805797005) (lf 1035945571099918422) (lf 10805797005) (lf 10805797005)) (node (lf 8389091381) (lf 8486529196882861523002) (lf 8389091381) (lf 8389091381)) (node (lf 57731273498665) (lf 138003608961080) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277079) (lf 8560226083593100328986) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3473761) (lf 1153049059096592422) (lf 1351813)) (node (lf 10846892702916925472774) (lf 837756398552432670) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047159881) (lf 126452159529050) (lf 7047159881) (lf 7047159881)) (node (lf 17114718383) (lf 1153018271025725452) (lf 17114718383) (lf 17114718383))) (node (node (lf 81604190059559036492267526) (lf 86870479028254) (lf 140753059430504) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 1026916379263762478) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564352149) (lf 1022424877082640398) (lf 14564352149) (lf 14564352149)) (node (lf 2007221) (lf 1153049057485979662) (lf 2007221) (lf 2007221))) (node (node (lf 1482901) (lf 1026922978548154426) (lf 1482901) (lf 1482901)) (node (lf 1098979476296319124) (lf 9150620987438333214772) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140202699579551) (lf 1022435873407041568) (lf 140202699579551) (lf 140202699579551)) (node (lf 140203773386943) (lf 7231862349700968775702) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 34636831121423) (lf 8322236421) (lf 34636831121423) (lf 34636831121423)) (node (lf 105015911243935) (lf 125351037091916) (lf 105015911243935) (lf 105015911243935)) (node (lf 136905372803303) (lf 1044959921273897028) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162407) (lf 8560036935707285307424) (lf 3162407) (lf 3162407)))) (node (node (node (lf 204817) (lf 3506539) (lf 999913478297354288) (lf 204817)) (node (lf 7046766631) (lf 963857189998084126) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 1144050653250650208) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419347153) (lf 1153002877996924942) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3288473615) (lf 95666571952174) (lf 3288473615) (lf 3288473615)) (node (lf 96218744414351) (lf 837768492777685044) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 1022421578950361108) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023655) (lf 7969714097152671875092) (lf 2023655) (lf 2023655))) (node (node (lf 5972893719) (lf 125353251864652) (lf 5972893719) (lf 5972893719)) (node (lf 16577454247) (lf 102262903504954) (lf 16577454247) (lf 16577454247)) (node (lf 1859779) (lf 140752723410980) (lf 1859779) (lf 1859779)) (node (lf 3260675) (lf 8560117995003019984918) (lf 3260675) (lf 3260675))) (node (node (lf 122606352326799) (lf 1035953267547095140) (lf 122606352326799) (lf 122606352326799)) (node (lf 3825606689) (lf 8322285644) (lf 3825606689) (lf 3825606689)) (node (lf 9150666052578913616040) (lf 140752723771472) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3309881) (lf 7674701306558673305632) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 155659) (lf 3440975) (lf 7674593222366639472676) (lf 155659)) (node (lf 2214846481) (lf 131950456045680) (lf 2214846481) (lf 2214846481)) (node (lf 15369543875) (lf 1117018059967332430) (lf 15369543875) (lf 15369543875)) (node (lf 2056363) (lf 7231790286609372577804) (lf 2056363) (lf 2056363))) (node (node (lf 1646761) (lf 3219847) (lf 7969885257028256448574) (lf 1646761)) (node (lf 3959808043) (lf 9150395804158429397038) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192783) (lf 1022395190134030348) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023669) (lf 6789140487533087719438) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 98965106835508) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849681) (lf 1035926877187457076) (lf 132503030849681) (lf 132503030849681)) (node (lf 9076798002144061571270) (lf 1022431474689376278) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956185305) (lf 7969849205141493235732) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10404224882845061103626) (lf 131950321729614) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 136901614280857) (lf 1026922976333479994) (lf 136901614280857) (lf 136901614280857)) (node (lf 128108608413863) (lf 1022435874480783408) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244303) (lf 1153009475872096282) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3277145) (lf 6789194543922755797030) (lf 1335435)) (node (lf 10773132748219717271556) (lf 783713204902936606) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1035945575462789254) (lf 1026938371106963542) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584210991) (lf 7231844329804901122060) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 9060335621) (lf 999917877820325958) (lf 7453250302387237781643)) (node (lf 15906250893) (lf 95665833738286) (lf 15906250893) (lf 15906250893)) (node (lf 131955422724240) (lf 1044959917515800588) (lf 131955422724240) (lf 131955422724240)) (node (lf 2007157) (lf 7674701296663068655630) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 1144013270459334708) (lf 1220629) (lf 1220629)) (node (lf 3557187605) (lf 98964368736308) (lf 3557187605) (lf 3557187605)) (node (lf 14564384969) (lf 1044959918455324698) (lf 14564384969) (lf 14564384969)) (node (lf 2056379) (lf 1153006177068728342) (lf 2056379) (lf 2056379))) (node (node (lf 1269901) (lf 117656670666838) (lf 1269901) (lf 1269901)) (node (lf 4228341791) (lf 9371972912422530613306) (lf 4228341791) (lf 4228341791)) (node (lf 66527500755017) (lf 1022424880303865918) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195163) (lf 1153049058291286042) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3424613) (lf 999900284157624368) (lf 188423)) (node (lf 10847144907794593103878) (lf 837756400431480862) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638012103) (lf 136347764326490) (lf 15638012103) (lf 15638012103)) (node (lf 13577312605488510992432) (lf 1153022669072302092) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 81605370723245044522893318) (lf 1080950780913909790) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 34637770711055) (lf 1144009971320225838) (lf 34637770711055) (lf 34637770711055)) (node (lf 1777861) (lf 1022435872199081998) (lf 1777861) (lf 1777861)) (node (lf 8121147479) (lf 7969669061156398088212) (lf 8121147479) (lf 8121147479))) (node (node (lf 10256777027746147745798) (lf 1080966174076698682) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308723) (lf 1080962874937835572) (lf 12819308723) (lf 12819308723)) (node (lf 17047478430) (lf 140754333990944) (lf 17047478430) (lf 17047478430)) (node (lf 9445881521099197104318) (lf 999890386807996438) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 34636696838159) (lf 139646903238746) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325151) (lf 117654187327564) (lf 17114325151) (lf 17114325151)) (node (lf 136904835915945) (lf 1022435875957178438) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309863) (lf 7231916398394055458848) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598041) (lf 3441009) (lf 1153040263674527792) (lf 598041)) (node (lf 3825606697) (lf 1026907583170740254) (lf 3825606697) (lf 3825606697)) (node (lf 12249124496039062568972) (lf 1035953266943115364) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419314353) (lf 7010438366023221690382) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5435957261) (lf 95666437881902) (lf 5435957261) (lf 5435957261)) (node (lf 131404458745999) (lf 8855274923874838855732) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511405016791359471638) (lf 1022431474555158548) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13872496543863466164312) (lf 6789140490831622602772) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3825475609) (lf 131950455947340) (lf 3825475609) (lf 3825475609)) (node (lf 1107989974287270054) (lf 102261024473146) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 107598678076773038304280644) (lf 1022421580158320678) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 1153025968278323222) (lf 3547567) (lf 3547567))) (node (node (lf 122606218076311) (lf 125353252061284) (lf 122606218076311) (lf 122606218076311)) (node (lf 5033746499) (lf 1144040757645852748) (lf 5033746499) (lf 5033746499)) (node (lf 909411) (lf 1044959922616074328) (lf 909411) (lf 909411)) (node (lf 3522881) (lf 1153025968949411872) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3178833) (lf 1153018272636338212) (lf 548883)) (node (lf 10625756950164884619280) (lf 136348502556792) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 56630151028807) (lf 126452159529038) (lf 56630151028807) (lf 56630151028807)) (node (lf 8389533805) (lf 5903633720499123699724) (lf 8389533805) (lf 8389533805))) (node (node (lf 1812045835) (lf 3441021) (lf 1153035866567475262) (lf 1812045835)) (node (lf 1400995) (lf 7896044228741662457902) (lf 1400995) (lf 1400995)) (node (lf 62128917192781) (lf 1022405085738827788) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007219) (lf 7674593210272011567118) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 98965106933812) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 963869282344288308) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 1044959918186889238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812360920) (lf 1153029266679037972) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10671579275) (lf 8926494798) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124557991190806554) (lf 102262903619642) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076870068535266394278) (lf 140754334122032) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195157) (lf 7674638252865355120666) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3440987) (lf 8560118003799113007142) (lf 1597603)) (node (lf 12148056227) (lf 8412526032412612132894) (lf 12148056227) (lf 12148056227)) (node (lf 5436416071) (lf 9372062999808240975958) (lf 5436416071) (lf 5436416071)) (node (lf 8523735119) (lf 6789140486433576091660) (lf 8523735119) (lf 8523735119))) (node (node (lf 1207006482650996740) (lf 131950455947269) (lf 1153049061244076102) (lf 1207006482650996740)) (node (lf 129754184630412) (lf 95665833754670) (lf 129754184630412) (lf 129754184630412)) (node (lf 6107586579) (lf 1022399588314824718) (lf 6107586579) (lf 6107586579)) (node (lf 8389566565) (lf 1153030365788028942) (lf 8389566565) (lf 8389566565))) (node (node (lf 1243022085866012676) (lf 102263641718842) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 3557072917) (lf 1080962874132398132) (lf 3557072917) (lf 3557072917)) (node (lf 136903762043033) (lf 1022413883174158368) (lf 136903762043033) (lf 136903762043033)) (node (lf 14093884496544902529086) (lf 7010483406417541988374) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1220749) (lf 8926265434) (lf 1220749) (lf 1220749)) (node (lf 8523341855) (lf 9371981919621785370682) (lf 8523341855) (lf 8523341855)) (node (lf 66527500738633) (lf 138003609010238) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490079) (lf 7674584212968361459744) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1237127) (lf 3457383) (lf 7969849220534656024624) (lf 1237127)) (node (lf 11745419427) (lf 86867861667870) (lf 11745419427) (lf 11745419427)) (node (lf 14564335817) (lf 1080989262411497568) (lf 14564335817) (lf 14564335817)) (node (lf 141303419363561) (lf 999913475881435148) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6420178585566483398790) (lf 86870479306782) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943850287122137102) (lf 1035923580129165358) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14564237461) (lf 140752723230734) (lf 14564237461) (lf 14564237461)) (node (lf 17114800375) (lf 1153006176934510612) (lf 17114800375) (lf 17114800375))) (node (node (lf 10671546515) (lf 102263507877946) (lf 10671546515) (lf 10671546515)) (node (lf 12819308695) (lf 102259816497210) (lf 12819308695) (lf 12819308695)) (node (lf 193520556769360) (lf 1022424878559035428) (lf 193520556769360) (lf 193520556769360)) (node (lf 141304291852528) (lf 7231916392896497319958) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 88521357615255) (lf 126452897726560) (lf 88521357615255) (lf 88521357615255)) (node (lf 516145) (lf 117656066375756) (lf 516145) (lf 516145)) (node (lf 136904835899593) (lf 140752723689542) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457327) (lf 1153018272367902752) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253511) (lf 3359091) (lf 999903583229427768) (lf 1253511)) (node (lf 11879653543) (lf 9150611968144450551838) (lf 11879653543) (lf 11879653543)) (node (lf 12322920481182758551622) (lf 1117018060235931748) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 9445818464107210014896) (lf 1153003977508569102) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9731956877) (lf 1035923580867362862) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715651726) (lf 98961281613876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441748119) (lf 1044959918052671508) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496542763149099064) (lf 6789149498030877360148) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10805780631) (lf 8926494796) (lf 10805780631) (lf 10805780631)) (node (lf 1107989973884518550) (lf 1116994970222968890) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 134705812644005) (lf 1022431475763118118) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227913) (lf 999907978994302998) (lf 3227913) (lf 3227913))) (node (node (lf 105014031999119) (lf 1144039658738401380) (lf 105014031999119) (lf 105014031999119)) (node (lf 14161600707) (lf 139646433460300) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133264657432618) (lf 138004280361064) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3260741) (lf 7674737335355692335136) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1153025969217847332) (lf 1204357)) (node (lf 1335331) (lf 139646433460229) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 139646433460302) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501005) (lf 7231799293808627335180) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403029131) (lf 3359103) (lf 1153049060707205182) (lf 10403029131)) (node (lf 12550791339) (lf 8486340039101441851438) (lf 12550791339) (lf 12550791339)) (node (lf 101553901283135817486237712) (lf 1022418279878557708) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023603) (lf 7674638246268285353998) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 1035926877187244037) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 9150548929844295155764) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 1022408385213284378) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302006923448) (lf 1153035863748902932) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 102815008776339) (lf 117656670437462) (lf 102815008776339) (lf 102815008776339)) (node (lf 1126002723126591642) (lf 1080966172667281466) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1908841) (lf 936849884207251512) (lf 1908841) (lf 1908841)) (node (lf 3326229) (lf 7674701303260138422298) (lf 3326229) (lf 3326229)))) (node (node (node (lf 303109) (lf 3318163) (lf 999913477626265638) (lf 303109)) (node (lf 125906229469349) (lf 837756397210255390) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286981) (lf 8322285658) (lf 5973286981) (lf 5973286981)) (node (lf 17114734831) (lf 7010555458514021908492) (lf 17114734831) (lf 17114734831))) (node (node (lf 1171471) (lf 86870344695838) (lf 140752388227152) (lf 1171471)) (node (lf 26941189349415) (lf 95663954804782) (lf 26941189349415) (lf 26941189349415)) (node (lf 14430134467) (lf 1022408384407977998) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 999917874062229518) (lf 2040053) (lf 2040053))) (node (node (lf 12147925139) (lf 963872583899070522) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 9150611980239078457396) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547387064394) (lf 1130507970812559392) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 141304358953183) (lf 999887088273063958) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 18144022454287) (lf 126452897726554) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216607263) (lf 1116994970491748410) (lf 69823216607263) (lf 69823216607263)) (node (lf 108807751488355205487591464) (lf 1022425980218163268) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3195173) (lf 7010510433512864399392) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335879) (lf 3309929) (lf 8560172052492199690288) (lf 335879)) (node (lf 1384489) (lf 1116979577060179998) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 126452159529056) (lf 5302231115) (lf 5302231115)) (node (lf 132507191877809) (lf 1153049057351761932) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 783713206178758790) (lf 837765192095219717) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524477583) (lf 1144009971320455214) (lf 97318524477583) (lf 97318524477583)) (node (lf 2007189) (lf 1022405086275698708) (lf 2007189) (lf 2007189)) (node (lf 17114783975) (lf 6789122476433113088020) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 9060335692) (lf 1253401) (lf 1253401)) (node (lf 16577405079) (lf 1026922976333365306) (lf 16577405079) (lf 16577405079)) (node (lf 827491) (lf 936838890701586468) (lf 827491) (lf 827491)) (node (lf 17249009904) (lf 1153018271696814102) (lf 17249009904) (lf 17249009904))) (node (node (lf 88521357582479) (lf 8926494816) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228259873) (lf 131948912263244) (lf 4228259873) (lf 4228259873)) (node (lf 9150666052579048063144) (lf 124809469624400) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309873) (lf 8560118000500578123808) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253509) (lf 3252619) (lf 7674737348549831868472) (lf 1253509)) (node (lf 12416524453) (lf 1116979577328959518) (lf 12416524453) (lf 12416524453)) (node (lf 12322920481182758518798) (lf 9372026979807314968678) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 9445818463007429755056) (lf 999883789201260558) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10805715085) (lf 1116988374160179246) (lf 10805715085) (lf 10805715085)) (node (lf 3288719401) (lf 1026919677798481972) (lf 3288719401) (lf 3288719401)) (node (lf 135804250415303) (lf 1022405086409916438) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456473) (lf 7674638249566820237332) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416393365) (lf 117656804573262) (lf 12416393365) (lf 12416393365)) (node (lf 8120639529) (lf 963872581281824826) (lf 8120639529) (lf 8120639529)) (node (lf 9003056068993060733092) (lf 1044959919260631078) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178765) (lf 1153040261929697302) (lf 3178765) (lf 3178765))) (node (node (lf 7010483411371519295630) (lf 1117019160485757030) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 55530236715075) (lf 1035945568885194830) (lf 55530236715075) (lf 55530236715075)) (node (lf 1941707) (lf 140754334580840) (lf 1941707) (lf 1941707)) (node (lf 3211591) (lf 7969930276531855818784) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155655) (lf 3457357) (lf 1153040262600785952) (lf 155655)) (node (lf 8191210140077751713934) (lf 1117024657909678192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940561512800755716) (lf 8322236494) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1958059) (lf 5903624713299868942348) (lf 1958059) (lf 1958059))) (node (node (lf 1646737) (lf 3473785) (lf 1153035866164822072) (lf 1646737)) (node (lf 8560118009301034123428) (lf 8412526041208705155118) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843434573) (lf 1144046255204171888) (lf 62127843434573) (lf 62127843434573)) (node (lf 811091) (lf 7674566188674247294990) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 837768495797583924) (lf 14027202705) (lf 14027202705)) (node (lf 11879702673) (lf 963869282075787316) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068487) (lf 1022418280549646358) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303956283577) (lf 8560117993903508357140) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7969822190145161576596) (lf 126450682937349) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622825) (lf 963872583160873018) (lf 16711622825) (lf 16711622825)) (node (lf 108203214782563847118798886) (lf 1130507971886301232) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326221) (lf 7010483408616565243930) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3178841) (lf 1153035864822644772) (lf 1335431)) (node (lf 12013838499) (lf 783713201815928862) (lf 12013838499) (lf 12013838499)) (node (lf 963880284776317062) (lf 1026938369496318038) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584211047) (lf 6051252709085342334988) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 3506559) (lf 1153049061109858372) (lf 13624270987)) (node (lf 11879669901) (lf 963865983540887598) (lf 11879669901) (lf 11879669901)) (node (lf 131955422724240) (lf 1022435872064864268) (lf 131955422724240) (lf 131955422724240)) (node (lf 1859763) (lf 999900281875922958) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 98964972994612) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 1035926877187555380) (lf 12550824099) (lf 12550824099)) (node (lf 12691900403601495359512) (lf 1022431474957811738) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007707) (lf 6789095455934860443670) (lf 1007707) (lf 1007707))) (node (node (lf 1319067) (lf 1080981567239487574) (lf 1319067) (lf 1319067)) (node (lf 1024053) (lf 8855464078357723643962) (lf 1024053) (lf 1024053)) (node (lf 66528037642343) (lf 1044959920468590648) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293463) (lf 1153035864151556122) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1613957) (lf 3490145) (lf 7010591507102250238000) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 8486340030305348829214) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 1144040757645852762) (lf 13490512069) (lf 13490512069)) (node (lf 1974385) (lf 7231952416195958210572) (lf 1974385) (lf 1974385))) (node (node (lf 81605370651179753903570950) (lf 86870479077406) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34637904994319) (lf 1035923578652721198) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728709) (lf 1022425976594284558) (lf 1728709) (lf 1728709)) (node (lf 2023543) (lf 5903633724897170210836) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1026922978682372154) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1035926878664048692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17047478486) (lf 138003608764448) (lf 17047478486) (lf 17047478486)) (node (lf 9445881521099734106334) (lf 8560027923010472411158) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 17044242358287) (lf 8926494810) (lf 17044242358287) (lf 17044242358287)) (node (lf 140200551866527) (lf 136347495546956) (lf 140200551866527) (lf 140200551866527)) (node (lf 132506789404873) (lf 140752723673156) (lf 132506789404873) (lf 132506789404873)) (node (lf 3211559) (lf 1153012774809681952) (lf 3211559) (lf 3211559)))) (node (node (node (lf 335889) (lf 3285391) (lf 8560226095687728234544) (lf 335889)) (node (lf 3288670245) (lf 86867861782558) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 139646433460320) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419347121) (lf 5682272792713718054926) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5435957263) (lf 963865986695086126) (lf 5435957263) (lf 5435957263)) (node (lf 105015105904783) (lf 837768493180338228) (lf 105015105904783) (lf 105015105904783)) (node (lf 48934106488855) (lf 1022424877485293588) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023639) (lf 999887088138846228) (lf 2023639) (lf 2023639))) (node (node (lf 2214797333) (lf 126450682920965) (lf 2214797333) (lf 2214797333)) (node (lf 16577454231) (lf 1144016568389828666) (lf 16577454231) (lf 16577454231)) (node (lf 1859747) (lf 140754334023716) (lf 1859747) (lf 1859747)) (node (lf 3293443) (lf 1153022669743390742) (lf 3293443) (lf 3293443))) (node (node (lf 122608365609119) (lf 1035953267681312868) (lf 122608365609119) (lf 122608365609119)) (node (lf 1441185969377509408) (lf 1117018059967332428) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 909421) (lf 140754334384208) (lf 909421) (lf 909421)) (node (lf 3391803) (lf 7969849211738563002400) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286731) (lf 3457359) (lf 1153012775078117412) (lf 286731)) (node (lf 6509830175) (lf 1144046255673950320) (lf 6509830175) (lf 6509830175)) (node (lf 15369576645) (lf 125352647884878) (lf 15369576645) (lf 15369576645)) (node (lf 1663147) (lf 7305577262904345001996) (lf 1663147) (lf 1663147))) (node (node (lf 7379454317793767374980) (lf 3375485) (lf 1153030369009254462) (lf 7379454317793767374980)) (node (lf 3154468875) (lf 810743598760230958) (lf 3154468875) (lf 3154468875)) (node (lf 53331750412305) (lf 1022398488668962828) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056437) (lf 7674584203072756809742) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 963869285229969460) (lf 1812111379) (lf 1812111379)) (node (lf 16174686377) (lf 1080962874132250676) (lf 16174686377) (lf 16174686377)) (node (lf 8191327264458147414166) (lf 1022435872735952918) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185273) (lf 1153025968144105492) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10404368998033136959498) (lf 131948912164871) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1116994424494424216) (lf 1035930175722438714) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 131407143297191) (lf 138003608895536) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260687) (lf 7674584209669826576410) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3342681) (lf 8560081975002093977638) (lf 1597579)) (node (lf 10773348921001831055364) (lf 9371729702649489375262) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035945575395639430) (lf 1035945570361720918) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8523735143) (lf 7674566187574735667212) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 117656804573189) (lf 1153040265150922822) (lf 1155085)) (node (lf 96768433094796) (lf 95663954706478) (lf 96768433094796) (lf 96768433094796)) (node (lf 1728595) (lf 140752723214348) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 999903580410855438) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182836929063844724740) (lf 102263507484730) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825639461) (lf 1144013269855060020) (lf 3825639461) (lf 3825639461)) (node (lf 16711885015) (lf 140752723329050) (lf 16711885015) (lf 16711885015)) (node (lf 1711436586065756268) (lf 6125039690877872898070) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805747853) (lf 117656804884566) (lf 10805747853) (lf 10805747853)) (node (lf 8523341883) (lf 8855473085556978401338) (lf 8523341883) (lf 8523341883)) (node (lf 66527500754985) (lf 936853182742134846) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244315) (lf 6789140497428692369440) (lf 3244315) (lf 3244315)))) (node (node (node (lf 319495) (lf 3457381) (lf 8560118009296671146032) (lf 319495)) (node (lf 11745435815) (lf 9371783745845017919518) (lf 11745435815) (lf 11745435815)) (node (lf 14027399365) (lf 1144050653250650202) (lf 14027399365) (lf 14027399365)) (node (lf 13577312605488510795824) (lf 1153025967607234572) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 87420906365067) (lf 1080950781048127518) (lf 87420906365067) (lf 87420906365067)) (node (lf 91276186993368266130636814) (lf 8855464071760653877294) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 2007257) (lf 124809469083662) (lf 2007257) (lf 2007257)) (node (lf 8523800679) (lf 1153003977911222292) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777031044749778950) (lf 1080966174210916410) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416606375) (lf 1116991671956865076) (lf 12416606375) (lf 12416606375)) (node (lf 139652943757470) (lf 1022408385884373028) (lf 139652943757470) (lf 139652943757470)) (node (lf 9408965512754617893054) (lf 1153012774138593302) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551816850933027127310) (lf 139647037456474) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 140200551768223) (lf 1026938369496236108) (lf 140200551768223) (lf 140200551768223)) (node (lf 136905372803301) (lf 124809469542470) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244331) (lf 7674638256163890004000) (lf 3244331) (lf 3244331)))) (node (node (node (lf 598057) (lf 3457393) (lf 140752387964976) (lf 598057)) (node (lf 7046832169) (lf 1080950779504492574) (lf 7046832169) (lf 7046832169)) (node (lf 44535523139599) (lf 9371981942711529554020) (lf 44535523139599) (lf 44535523139599)) (node (lf 132506789224625) (lf 7231799294908138962958) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288604689) (lf 95666572099630) (lf 3288604689) (lf 3288604689)) (node (lf 7010555477762724118670) (lf 9150422829054728552500) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12618104419007622332438) (lf 1022435872601735188) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496543863466164280) (lf 7231862348601457147924) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5972959257) (lf 136348368306252) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974287270038) (lf 1026922976333381690) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 107598678076773038304280612) (lf 1022424878693253158) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3383707) (lf 7674728322658879438870) (lf 3383707) (lf 3383707))) (node (node (lf 105014032031887) (lf 125353386279012) (lf 105014032031887) (lf 105014032031887)) (node (lf 13356277955) (lf 131949717749836) (lf 13356277955) (lf 13356277955)) (node (lf 909387) (lf 140752723837016) (lf 909387) (lf 909387)) (node (lf 3547567) (lf 7674728328156437577760) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3211601) (lf 7674674287159932289060) (lf 548899)) (node (lf 10805829785) (lf 1144050653720461432) (lf 10805829785) (lf 10805829785)) (node (lf 56630687899719) (lf 1117024657037197390) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584194637) (lf 6051207673089068548108) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812062219) (lf 3473789) (lf 999917877283455038) (lf 1812062219)) (node (lf 1532075) (lf 837765194242801710) (lf 1532075) (lf 1532075)) (node (lf 62127843418129) (lf 1022407284762116108) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056439) (lf 999890386271125518) (lf 2056439) (lf 2056439))) (node (node (lf 3422740499) (lf 98962489376775) (lf 3422740499) (lf 3422740499)) (node (lf 3959857203) (lf 963869282746941492) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 140754333909014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 999907978860085268) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550660251) (lf 9060712526) (lf 12550660251) (lf 12550660251)) (node (lf 1126004372998078634) (lf 1144016568389943354) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8781695141208057757862) (lf 1022421581366280248) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227925) (lf 1153018271965249562) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 1153025969352065062) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 9150395795362336374814) (lf 15369281699) (lf 15369281699)) (node (lf 5973286983) (lf 1144031961553010774) (lf 5973286983) (lf 5973286983)) (node (lf 8523735087) (lf 1153011673955860492) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731940491) (lf 783713205641134110) (lf 999917878491414608) (lf 9731940491)) (node (lf 129753781928076) (lf 963865984212058158) (lf 129753781928076) (lf 129753781928076)) (node (lf 1761491) (lf 1022401787338113038) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 999913476015652878) (lf 8389566517) (lf 8389566517))) (node (node (lf 1243022086067363844) (lf 963872580610506757) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 7852171285) (lf 98964368785460) (lf 7852171285) (lf 7852171285)) (node (lf 16711885001) (lf 1130500274231050272) (lf 16711885001) (lf 16711885001)) (node (lf 1720444884832141374) (lf 7231844335302459260950) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 87971266199692) (lf 9060483162) (lf 87971266199692) (lf 87971266199692)) (node (lf 34638576082975) (lf 9150666026733141884986) (lf 34638576082975) (lf 34638576082975)) (node (lf 66527500738601) (lf 1044959920871243838) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211553) (lf 8560027928508030550048) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3506535) (lf 999903582692556848) (lf 1368199)) (node (lf 15503515811) (lf 86869740716062) (lf 15503515811) (lf 15503515811)) (node (lf 15638077641) (lf 125352647884896) (lf 15638077641) (lf 15638077641)) (node (lf 132507192074417) (lf 1153035863212032012) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 711647915559436422) (lf 1144001175697211422) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015240155307) (lf 1080959576402952238) (lf 105015240155307) (lf 105015240155307)) (node (lf 16443449493) (lf 140754333843470) (lf 16443449493) (lf 16443449493)) (node (lf 16712130791) (lf 6051252713483388846100) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 102262903357447) (lf 14429642899) (lf 14429642899)) (node (lf 16577454265) (lf 963872580610654266) (lf 16577454265) (lf 16577454265)) (node (lf 193520556769312) (lf 1022425978070679588) (lf 193520556769312) (lf 193520556769312)) (node (lf 17249059064) (lf 7674638250666331865110) (lf 17249059064) (lf 17249059064))) (node (node (lf 88521357615247) (lf 131950321729632) (lf 88521357615247) (lf 88521357615247)) (node (lf 516129) (lf 1144031961552699468) (lf 516129) (lf 516129)) (node (lf 136905372803273) (lf 140754334302278) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506479) (lf 7010591498306157215776) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1384583) (lf 3391859) (lf 1153025970560024632) (lf 1384583)) (node (lf 12416524455) (lf 1026907584781385758) (lf 12416524455) (lf 12416524455)) (node (lf 12322785372643846045710) (lf 9372063007504822370404) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8892402629997261095088) (lf 5903651735997144842254) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805715087) (lf 1080959577006932014) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959783715618958) (lf 963869282075770932) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110881991) (lf 140752723279892) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303956300009) (lf 6789194534027151147028) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12416393367) (lf 9060712524) (lf 12416393367) (lf 12416393367)) (node (lf 1515577) (lf 102262903521338) (lf 1515577) (lf 1515577)) (node (lf 128108474179749) (lf 1022435873809694758) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260681) (lf 1153030366324899862) (lf 3260681) (lf 3260681))) (node (node (lf 122606218043535) (lf 1080990363332509798) (lf 122606218043535) (lf 122606218043535)) (node (lf 14161633475) (lf 117653784674382) (lf 14161633475) (lf 14161633475)) (node (lf 1958125) (lf 17181728990) (lf 1958125) (lf 1958125)) (node (lf 3293509) (lf 7969885240535582031904) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 7674728330355460833316) (lf 1335429)) (node (lf 2617548835) (lf 139646903238780) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821732469624815622) (lf 117654187360342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177957) (lf 999881590043754508) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476770955) (lf 3383707) (lf 7674737355146901635140) (lf 11476770955)) (node (lf 11745452171) (lf 8855274920576303972398) (lf 11745452171) (lf 11745452171)) (node (lf 101553901350691461298454544) (lf 1022421578413490188) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056419) (lf 1153018271159943182) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 1035926879402246196) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 963869284625989684) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348761) (lf 1022418280818081818) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445854496202495295672) (lf 1153040261795479572) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102815008776331) (lf 117656804655190) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224227823600260169882) (lf 1116994970223116346) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 62129454243941) (lf 1022431476971077688) (lf 62129454243941) (lf 62129454243941)) (node (lf 3162391) (lf 999903581216161818) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3375457) (lf 1153035864956862502) (lf 565253)) (node (lf 15369412773) (lf 837756397344473118) (lf 15369412773) (lf 15369412773)) (node (lf 7047028805) (lf 1117018059967332442) (lf 7047028805) (lf 7047028805)) (node (lf 16175194287) (lf 7231916387398939181068) (lf 16175194287) (lf 16175194287))) (node (node (lf 43432789811215) (lf 86870478929950) (lf 1153049061915164752) (lf 43432789811215)) (node (lf 34637904994347) (lf 1080959575597465646) (lf 34637904994347) (lf 34637904994347)) (node (lf 14430134419) (lf 1022413881966198798) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 1153040261392826382) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147957909) (lf 102263641817146) (lf 12147957909) (lf 12147957909)) (node (lf 134702591025317) (lf 1026919679409291316) (lf 134702591025317) (lf 134702591025317)) (node (lf 1558312547387064346) (lf 1022424878290599968) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 141304358953151) (lf 8560009908611962896406) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 34636831121435) (lf 131950321729626) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819325103) (lf 9372062984415078187066) (lf 12819325103) (lf 12819325103)) (node (lf 108807751488355205353373736) (lf 1022431477776384068) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3227941) (lf 7305658338692754096160) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598023) (lf 3359083) (lf 1153029268558086192) (lf 598023)) (node (lf 2751782949) (lf 86869740732446) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 1144040757645852768) (lf 6107537483) (lf 6107537483)) (node (lf 141303419347177) (lf 5903624714399380570126) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1187857) (lf 837765192095219719) (lf 1187857) (lf 1187857)) (node (lf 105015240155279) (lf 837768491838160948) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443285653) (lf 1022407285298987028) (lf 16443285653) (lf 16443285653)) (node (lf 17114783959) (lf 7010483405318030360596) (lf 17114783959) (lf 17114783959))) (node (node (lf 1677910037) (lf 117656670355532) (lf 1677910037) (lf 1677910037)) (node (lf 12819259543) (lf 1035930175722324026) (lf 12819259543) (lf 12819259543)) (node (lf 843875) (lf 1022435873675477028) (lf 843875) (lf 843875)) (node (lf 3162371) (lf 7231952421693516349462) (lf 3162371) (lf 3162371))) (node (node (lf 105014166282391) (lf 9060712544) (lf 105014166282391) (lf 105014166282391)) (node (lf 466993) (lf 136347495645260) (lf 466993) (lf 466993)) (node (lf 8855486620552901755048) (lf 138003609157712) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3424565) (lf 1153022670414479392) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384581) (lf 3375481) (lf 7969885253729721565240) (lf 1384581)) (node (lf 15637749925) (lf 1144001175227432990) (lf 15637749925) (lf 15637749925)) (node (lf 12322920480632667160590) (lf 1117019159747559526) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974965) (lf 1153006176531857422) (lf 974965) (lf 974965))) (node (node (lf 11879456909) (lf 95666438111278) (lf 11879456909) (lf 11879456909)) (node (lf 7583703087) (lf 1080962874132234292) (lf 7583703087) (lf 7583703087)) (node (lf 119311441649815) (lf 1130491477466808342) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456441) (lf 8560081965106489327636) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563877013) (lf 9060433998) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 8412679170193105797178) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9003074083391570215076) (lf 140752723427366) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195149) (lf 1044957169407819798) (lf 3195149) (lf 3195149))) (node (node (lf 8191075032088930599054) (lf 126452159528965) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 55530505183301) (lf 1117010363385823310) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941675) (lf 5903597691702104670220) (lf 1941675) (lf 1941675)) (node (lf 3260743) (lf 999913477223612448) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p31387 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c4ac83a1125147961d58adca3c7205c8f0c88d0efd477e8de91dd8e2647128edc1f906e147660ac8370a39f060c8e5c103011d471e02a805706e146f648391d70d3e1a5c301868f0cea19cc38b91c70502041c8e591cf011e141c02c8595237a280a8e5d1cb239f01140238dfd1ace15ac6e451cb820e1a3c34b87170502471c04785070c061a7c34b859500b21cb48de83a3129546f66fe8d810b06375a483d1d70d3e1a5c301868f239646f42e786750ce615e438b857b0502041c023808f239e1cb41d383a3047e241a8e7c72d12b20e8411f8928a37b475c30191bd239e0a042ec8674a3af1a5c301868f0bae19cc8e9c4550e29473e8e5860d0c06473c33c91d313da27bc04791d582020ad28e9c72d1b2a0e8c1f18947128a35348e8c105011d473e8e5872d239e0e8c4a38945236d473e8e589ed13de46da8ded1cb0d2e1a3c38b85d90bae36ac1f083df1a9a365433791bca39b02ec15a51cb8d2e1cb434791c723961c646d5818307c235328e5c5cf071a472c5d583a1167d472e1c685cf23930e9c1d18ae8a38f1a5c3478715030a1c5a8dec6030cf2379c8de8103011e44040298dd719ae11c44c251c58d1e1a5c38c872b0a5e26ee2a38df8937326ec4dc808ea3871ef43b947778eee04c44338798a38314ac893c071224e20b28dfc77510fa20628decde7008e01046e48cb108ce25923dfc87d0f7d46ee4f889f5011d46e607d808ea36f0c4404751b5830a023a8d9c3090c7e0bd28d8c16302e213aa8d7c1050436022c25551ad8e561b743208748a3571564634cc69106146a6081821a9043221441051a7a14615ac8134811909220428d2c1850502041c04751a38fde1fa242ac87110a94686258853ca33f1ca40c58540a33b224c420519b911e202644f8808a27b157c89e51998d9e18bc399519781f2035a8cac4190b0945663b79158a3270a041c7519188a6023a3d5c88b0f55463e8938070a31b09fc2f147e5907a1f928c5c6290e65218e43185f4a31318f43a351878c7e0bc28c2c6df0e8d1da63b48890a307121c327512b864244aa86ac72d21a9452e393845f0c3a452a8c0c29d0c2145fe44f8830a2b31c9c2a0853f0bde456239cc7250e7122761078558908f18d439c476f8e462274450876f0ed2223c419917e8ed71dac423517f8a8214fc2f486810e5d45f625b8510a2f70f8480451798546067c8bbc3c122b71cb48ad51378e5a0c8489b5175897212ec01b51738e5a0f1c3a751718dce05641ba45158dce0dd2287c5150d36143a8b7c7250e5e1f6439ac7250d9e18bc39a45898abe16228b6c3cb0e9145ae13c82730af545a62b1856704b5217e3b7885f0be9459e310910b05620c2412d48398ed620e28b2c61d22c71c948b0872f111e1dbc418889d21d1458623086350e4a19fc3408733095214f28afc893106512a6254883287ef02ac1fb8129006d45768a088a2a2b70c841cf51598d061cca8abc5650ace00da8aac6d10e65201e4388806a2a72244449886aa2a3433c434514f896e144a8a6c45f0e4a452e4508769106622743b7888f0e5e1a0429e51498e4a1cd2897c3210e5a0f0414e912ea28f0f048a2c29706421cb489751438ac2188c883512b8dce05641b747d9a25622723b6c76d0fb145064428852a27f0a34168486190c217d289ec4190b1144ee07f8312a27317d441b887110c544de1e08396a26b17ac2f9864f058211ea899c5f308f51cce3928732900714f42358831113e200a898c185071d44be0cb839ea25b20c4895c89f111d1f5643887d4a253037406d802b0106056a893c8670eed449619286ab024a0dba891c3ef085144860228273044609021a5c03f02d604da1a0c3410d2a0d2a88fc795023f22343db411d823e0474355406180ce018404a80b0a23b0c6c1cb51198dce056a865c31906dd3ff637290ca89f313c427c86aa9fef44647fb84351ff9446e88d8fc904e23f4a88dc26d04de3f7288cc43708823fd288bc04302fa023a88ac5630b1e1842889c6c50689444602b8293052a096a887cfe308723faa886d1070341442e13a8273056144268848ff108764002884c443087e3fba883c72d052e1842881c2932205000600880010801141e02b8277011d140628385010d55441622484aaa207190c179510180b2113404750ffa016192480150fd88ae1c3c33585e28f7b22343de50fb8302086a87cc0ff02023f3a3fdc88b0ff543de1db80c3039d43ce14b82b7035a0e7263ec457011d31a644f883e89531da445044a38946021c2544c43890a11742354c11890a15625a1cc7d1686223c3b78831113a310c8748c10968731ec63e8725074e2d0c87b814521e631a430c872ea1e71b1411f8349063643ca87bc6ad0d6a31a41d1823f028a2ebc87ac31b069143ce1d18baea1e3080416f81fea1df15842bc50ed8f4621f43c650eb8dce1aaa874c7250c6a118439986830a791fb63b687eca1cf114438a50e5a19e20fa871c23b011d438639682970739437e14b90dd8e5a0c841cb47e791261f9a86dc4850aa94366392883110661dbc3b4888f11421cbc2f3873287370a5c1cd50d78e5a062486ac29706420e72430c89310c1434e28e86cd21a31acc1bc86f0a19f227c44e50cd828a0d12865c5630c8609642cd50c987e610ba863c6e10e9d177622e841908e9176e2ed808d0bb9) (ReplayFast.packedGroup 6 0x1d7e445875e8ef7222c3e2468b90f61a2a3bcc8750d1517d643285f485231f3c14840718ef601c23b9c77900e11dc63b980708ecb1dc403840198eca00623b3c76700311d8e3b180188ec31d8400c47e98fd21fbc45491489067228444988330a85211e3928846872b1ca41ca472f8e461cba2a0c7270a8114f6393853c8a7f1c9c29f45438e4e150a2b7c55d0add15c62ae8570a46b016491a52078e56481a8dec72b2379465e02991969baf158c6eb439b8e5a0e6a8d9c293236546263959188a30b1cac8c2511980aa44628b5c56122d5448e02c9122a48b18d48aa511d8e5a447287cc0fd21f143f614290fc84b7015c12d442b80b210aa217c059085d10a602c8428884f0164213442d80b210b2864c05921911d2e395874a8e931cac3a4474d8e561d323a3c72b0e8d1d3e395874ea18f1cac863439f8e5a0e7a114c56704510fe62b283f881b3014c06c40dd80a603722cdc5630b35056e02a815a81b7014c06d40d580a6035206bc05301ad15ee2b0857a8afb15842be45998ac616622cbc5630b2d16562b185948b27158c2c94241808a0902208c04708210e5e396839687331cb41cc439d8e5a0e722bfc5610afd48c60299230a4571c8c9154f17808a3c5a483c61f120d480e3109202a2d3015c8b4475f8ebe0062921c0d5014a49060538610825f01c409791f50ee548fe56c82ff190948f6215856507ea1aaa91dc6ab025648e225fc60b05460a8435584bd897a12fc01b52398c1618240569156a3b7476c1b652378c5e161a918c0fb246148d61f98428a4671a4434c8714a463029c06b520f8ac60964907522f8d76173c38a522d86420f048b8522b8e4e1c94628521ba43648a602c850ea44f159c30582410565489622e848508f5488e84483e52011488636786d1185d485675882c5206d439e1c492148af31aec8738578a43f1b6435e852f0e31487631b862f15a9486e36c850f0a220fd4214471f896e138238ec71d0d1a1c7a90cc17902ee1c6290bc6bd098e1aaa90ac387011d3c5e03b80270481398e78d8e6308e23c5a909cfe31d0a11c47f2519d8d7a14dc38a4891a33a2242908c563241d481e36a91bca3ff47fc90391bf23e60e8c482520f8b8a1b5c6eb520d8b8a18ec33a520b878646f2904c6bd0e2d203e438880ea40f0e9c8ff52058e2613828dfc041008a46fa901c041008a0c2414982b2a3e71afc8f952018c0e19e28ffc6bd23e6249c8fd829712a947ee020884e92ab0e844aa51f38086011418c91f28fa3227c3e851f3870a0d1a8efc25f1af947768ef8070a3af0b6416f839ea38701c48ef80b4a37f0a5c15b51bd8c7a1d226ebc63b0b2936062a291889acf25541d08926906320c444f883f0aa9241e2b0890690a7214c442880c920f1aec2e78578909f011415b482b841e40221a5c60d237a0d2c0228041109e20ac02080470eea25d2427c34b237a171448386190d6a213c02080470e56359c3ba89789acf0104023872d0eea25a449783af22dd213e1a58041008a46f4306882b8cde0aca40cc52f0a191e56438884e8eeb379c6e4846719611c8631785848a6b21f43ba8070893f46fc038434b8696475c8de85d90c061c8433c8d810c8e477424f452980e2470c11644a1909a221444a449f9bce1a3c34b91f31a9a03c43748df1088205bc2a9849f103221f4415852a86971a3c34b91d7237a176430187210cf236048f985c50c8e1ba46f38d4d01e214d438c8df102de154c1a5842d1bae03e48fd434b9bce37c422086a10d2e138c294882b105221f444688190f2a12841a58dd70a2603e44ddc177011d0d2e8918dc908ce32c415481b51ace33e419a834a8a6b26ec29a808f01f2375c27b8df893771cac4dd51fd85b6096a8fdc389011d47ce8e78dab0e31209e413879f91161e7a8e5c855106d37463958dd09b5706048e54d8180a601648e287131b02375c6d54877912621dc3454dd79bce375c2388cd69b571a8402a80590d2e144c4be8df109ce375a6c0c0551a2d1cee273897c8e43241c39d91bd0bb216748eb866f1b5647cc6c086970d1e1c6435a86190aba1c84350911709c20fec2b6884d110a225439747778eee01c28f3c21523ce1e8a6c0cdf11b2a1a8434b860d0c060154029805700b2345c66b8d8105e6375c28991f9858a139c47451f7905247d64468794a3e7475c48391bd0e7636ac337859d01be040408280fb23e537462a38dd0a3e71ad430c855d0e4236546f88d4d1962335c0b780390126012c397889710e2213c2b7856d04ce10f48f7c0710162477e8f087729b5719bc38991ef020a36ac8ef8d94a3df1c4c33785d923dd47c602b8d7aa3df36ac6ca91c5011e060c8efc3e51a99471602b80550d2e1a8c1b8477f821a052a39dc73b2389047e08f877e8e77180c8ef8679237a17648eb860d0e760ea48f78389011e03ec17a872b0e5a47968f28bc107662a8a8f2c3af23c947be1d486a30d2e475602a805706e91cee8de860323be19e42e285d9120e475c306838923aa1c4c2ae872b0e421a8434b872d011e440402a89cb1446256450185130c5e1b3c4d784b1070a1cec49488a3062e47b635c8879910a21e434551eb90fa20aa3c4c88b0f11479e43e87b8a3bf46f48eb86970d1e477c38c838923cd47a6367862f0a26104c39d915d0b09479e2ec86970d1e1c641c2872d0622)) (q (ReplayFast.packedGroup 6 0x4dfa9c2c77f0f424e0e8fa8130a70310a42e084a6a6ff01b4037823126f604da9bec77b0f754dee3e1879aa6d3024c9b45379a3c21e2a9bbd36f1fd54dd6099932d02954dce218853126e63f9404184a4a6e710c421a843b1fc64a647f05371863e00da9b7c4ad0cd63fb29b6c09301914dae9a7878ca6d3031c9b4878a831f04540c7814b0f461eba9b4d1e101654d9e04d80f501ad4d96353869906e14d8e13d8240a6c31b6c1b6535f820643ea67fc16f02ca33fa8c8c0472321222640086ee904b2094444535d8d9a1474274535b8d8a45d4270535986ae0d4c6eb5357822a05229aac0e501c63f3a9a9c097018d4d4607880e71d054d3e3d18148a69b00ec01f803d1ddd4d2e14982f2a693098412553478dca166a9a2c4411bc14d0e6e68d770b0637b29a0c7c30ee516fe3b987dd0b7d4cfe2f3872ea67b1b3c39a915d0e4144a62239128a6771b3c39a927f267320044515337843e08b299accf526670cd46b150e5a1ca1562875c72d064243aa98fc321263d4cc607b80daa65f04cc996d1f50f414cae31b9148a653071c742532784d6463a985c32107864c2c98643998732456c34e86070e914c9605893238f061e62990c08306254c7e1df829d073d4c763648736a6031b6c980531b86420efc939531984b20dd28f1d1e301654c5e090815aa62b1a0c2f7853ca4cf0e149335313914e226439c87370bce4c4633f872ea61f2dcc2428b60a61b1b841e18748a617181c1cf530986421aaa983c519253d4c0635f9300a3471b2497846858d8a1aaa1cac83b1072468c45383bb0e721cdc2f8868507294c161de86370e71499e18c926690e31b843228870a6070c8c12d5301870a1c6297fc319070a0d0a97ec29305694bee14982f4a5f308fc1a44b0f95fe121458752f7828a444a97ac4610c7211fa8cfc45f233d4bce35b9250a4db1b0c93652f18e5e1f6439b52ef8daa1d2a976c6d70b35436686c9158a5d708fc2bd52e98dc61652973c31b07314b963b78736a5c71b140a284e0a5c302f417a45f383160e542f9919e85a7030c31c82d2a5bf1de444752dd8a6a1e3296dc0c30c72489296cc6af24a14b5e30782b4a5ab1184061863908f54b4e043821aa5a344b42a052cf8ed62222966c08309594b2e18d8344a59308fc963c6230afd4b1614b8396a5870c6c35552c1888609c424fc49f09394afe41c88a70e6d4af636486af25594aee30c86b50e5d4ae605280dca56f0a5c88e52b585424ace1519174a56308d415852af8dba19043a352ada1b214f42f485ef0e5e1f6439952ab876a1cda954c51d0aad4a9e420883f0ed2433c952c72f0bce1cca951d0cf0a7a4a862f78732a53f167438a529d8b3a4a6e2098592a5330fbc2135243a4a212149218898a52f190436e844b08b2164a94ac1bb1ed94a4e8018ffb08e23a2a948d15f0a794a3e20087eb00e14a368038ffb09ce3d022bcc5d50af14a2e43b88a0a5130ddc1a1468b90721a2a943c0a301a94a1635e85370e314a0e3b48880a5030a142ef527f8d621684377527d900220d293dc6bd0e2949e623084b110a2215c8af8811104a150c23f81c709dd49de3b987cd048949d62748821106949ce14e8396a4e3028c06e526fa44641ba936c23f068544d689a90c4a4d73db42739098a4d309c4131887a8ec31d843c552678d7e0d12932c10d24c70534930c79f0ec9497e36090eea4bb028c8cb525b8146035a92cc64524af1b543a352558c8a4612929c6450e99494630e872e8bbb12142ee524f8d5e493630e9237249744b4397524981f6036a923c80f106d490e3b58554a46f12c4913c45f0a79482e74581c31ce947f61078556a3d30a0c2ef51d788c214f28e1c45f0a8145be30e916ea34314743765195851a0e528b6c80d104213a28b3c0f901b545368208583215d44d684486eb218144a61f7842aa1e716843764dab8e4a47a26c0c0392385227e31c913490071c9c40148938e5a43ca446c0532485222e2b09226910b015c8b345798ac215e2441c6d3232921f630a914c8bbb18c42ee487b8abe48da43ac72b241521c6395916c90df1cb48eb477f809a1dfa390c55f0e41219e3958d8090cb015c8fe4863850236aa42ec7272341213602a912890971154252456d8aba15b22c2c55f0b0908be01e822e846300f4118422d807a08b2201c03f0805100601f8400880b00fc20240b1807202c2059c039016502d601c80b4829b01340a6414b809a052a0a7c04d029d05260268148826700ec09940c580960312064c04b0191031e02580c6819b012c06640cb8096032a123c04f048d09260278248848b013c122424d809e093209bc03b026d101e01f8406846700f4119424b809e092a09ac03b026904c601d8130883b014420e441f80a2107a20dc05108351cde39287368b0f157c2c3480591262012424c89310951de644f8778903b227c40e401990ce00623fac8670fe91f2e43387ca8f83219c3e0478390ce1e0a3c7c8670f1d206e433881a8fff219c3ff476390fa1d8a3f9c87d0fe51f2643e87c88f4721f43d1479790fa1e5a412c84910491ed642487b4907b21c4431482f90e221ba400c88511051f7e44287de8ff3221442647eb8fd61fe23f8c7eb105d1fbe3f588008fbb20f442e47cf907a1f723e6c83d0f991f0e41e87c28ec322343b047c5911a1fc23d6c88d0f59) (ReplayFast.packedGroup 6 0x1d34804820f24464e9c83782ff07ba426c43883cd144d28a62a990c0944f28a45158a27091a106485e844921654e9e911808d010e191c4388312a4471d34804910124464ddc85e8553218214ec0c2910ea4471d3488092af0c8e1b5492c842d2166128c80482130c8e42f424a855309324304911906f0d7a13349d390a51cb60fac05a93b388024e263f58786a4474e243899222a763178c9d7c0890a754eb637083cd0e954eae08384aca29b020c29d50c3a29a430a9d4c10109554e9e07f831305060a0438b532181124c829d2c149002609129cfc4550955461607d84aa8e9b1d3436a9185020603f43a393698c0e17dc15a51858e9a1b543a5918526d2060c10d81b903b2077c0f1939ea7471e2c9d0d1e101614e7e85e8fab1f023b0c246849b092a4d4c08a80970f1a1e2c3cb91e10f5a02cc0c68e5b035e3c841d08134a6d31d3492c864726d24e76189828105061c729b4c74d0daa4da29cdc28106254da69b487468e9b461488086472736060c9c78087011a116410d93890e9a0c4c837539ba30a44049cd90bd21821254323939d20de0bfc555851d154d4e6e85e849505761d340d9939aa73b040c18981b105020a0c13d83411e42422486283310dd62c029cdd0bd2182396c246849b016a1e043be81b1034e1e5c3c48f211f564db40b5810f1d8604cc07b833121f642229ccc44d08591d3632283cf0e994e5e3f5879ca71f060c29d538d82d64df28c2d18526ff1b843a551858c8e0f348d75101a6fe440417d918526d3181c2fb9368a71342f49c0c64921894dfe80483e322014dde32384a2a6df023404284aaa4ab1c4c2f151018c8e128c92a936f2202461430385f70c8e402408181b306264dce13d82b6a6df495488091850c0e17dc7ea936983660ad2880d06f0426083c323910106260a048875361887214d2887c3e12111440607f80f9217a396c761848d092a4da27f1c10709563f8604683129f630c649b047bf8dca190c12c859486e709a401e804d02c6463a1b5c3730d3a0daa3c2c28508b21c4c2f2475f82d60434273814c8dfb1bac1bf45a3843e019403387cd0fca1f0c124837f0b4208c2261c53b0d7a1b5c35542478986134c355405f848e3f9c02f8fcb0dfa041c2d146fd80be3f2c21886fd1fc210fc21d8feb0ebe3f9237ec05f1f964dcc02386fd1fca10d42218fe31fd60a0c88046fd80be3f2c21886fd0ebf19bc25646fda21e017c7e58431008e4dcc02c808f04f63ec413a8fbd043e0a047eb83ef048e3f9c20884d50ad24dfa02fc2471fce017c2d1cfe5087613347f0405f80be38ac2d1810108624dba2d1c4311fd6110c7f2812782021292036c1270d55017e02f806c8b170434098406da21e3fac21f8fe1086201b494c44fd853200da036c2471fce13dc7f4405f848e3f9c267805f1f6209fc1238fe726e610c469d8d3d00da3f8c2198fe1098615dc27986ab044e168c12044f38dfa1784371853a80db091c7f3843100da162c27e842c80db091c7f384311a7634f403684f30ebe1aaa279c3f509e6109a3afc05f1f62168e19d85a280db017c7d8827f048e3f9c69d8d3d00da3f8426185770d5608be113824080db017c7d8827f26e60114880822f1dbe10ec7f280fb1d0a1d7c1208093048e3f9c9b9806d00d210c405887810f2e04c40868f3509fe14ec2e1842c8ebf017c7d882471fce34ec69e822709821aaa2d1c3df1fad0ffe2bb85e480bf017c76f822f848e13447f3406382660034058405f80c6017c9b985a307fe08bc7f184331fc2464402a80531e6a3a14086809327110ffe0368069001e004c9c0422f80be018c9b980590b4646447f08431011e007401082471fce01b4034806f0ebe1e640988137001a0434087833301623cd47c38fd70f0213fc3df815b08560d6411781e90b023ef41ff93771d091d7e034806f0f061f0405a83ff045d168e036806f04f20a147de8fd7043e0ccc09b83fda6f608b2031c05f048e3f9c036806900de10c47f5910f087e3f841f784d51dbe018c3c080b1001a003c09884110f3215a43e0822e80c7091c7f3843f1fc2135476f804726e601b403784310f2e1f240988137001a004c199938f1fae168c28382491f79017e02f8feb221e110c21f8fe51fc203ec7428093048e3f9c21884d527123b7c0868f3509fe4a6202fd3971fc210ec7f280fb1d0a024c034938d010a4e5c7f0843b1fca03ec742805f002610cc7f182471fce01bc218822f0ad20ffc03185810b1a4ddc7de4063810a1784297842c80bf024c2198fe3048e3f9c034806f086202c43c087850efa1efc3e7805f045e087410f8fbd0b1a096c15d83030c8e10b429785e280bf10cc7f1806900c6017c03784310ad20ff43af821d043e3ef42c6825b0bbe0aec3238302a72f091c2668fe6a72b1e0c05a539386ba0d44355539186c21aaa9c7c06900de4e24009822f271b1efc9c5c78101614e261238fe700da01a426a8edf270302c49918130848f10f47f084371fc60fbc2208fe5088a3fac2188411048e3a1407d9380848f11147f5843d1fc210dc7f183ef086210442bb8fb10ad211047f2806f08524e042c0858d020e3ef47e5821f058a091a9c3c21f045d4df60878130848f091c9be822ea6ef01a403782c50126091c05991e10f8d4dce21893731fce11047f28083088a4dda9bfcedf0666))) (q (q (ReplayFast.packedGroup 6 0x33a2a54c4e71a29442e885886506dd529e1f083e31b05365e1f083d71b2d529601f918ea947028c8ab54a19a52154c69354958c165252a4fc3852881527602a805726c9526e029807305f20c4aa4cc20f146151bea378d51066a338a665c0e31995525e30581b3292b0adc9b182b4a92719246a1549188ce03b405a548f835a06cc68c548d866205a4099548b82be52260868148a90f1a64353837523aa055491c54858d321a9c0f181dd06e951b61f08ce2a8d351a46e2843b1bc1477ea3691df1ac5520e1098b30a903004c116547f866a4cdaa3ec66d0bb551ee0b7816719dd51e630591fb0d4a1a9c2b0869100ae44848ab834506b204aaa3bc0e928eb025405853638ac2159c9b1547381e60394665547183ca0be2a37c331065e337aa36c26b04ca353aa35c03f007a3552a34c443087e36faa33c21f0a515186a308770a8cb03a40788ca4a8c714d43b8878100c747d40315461a3ea04daa2fc03b007e339aa2ec33d2881516e6f085531bd9516604d80d8a8571924a154d699ad236441308d7c9ad309bc1328d68a85f112ca1754579bba154c6f4545599de154c67654538cde4a02a28cce909ce336208fc0e9012a047aa27d3a10f6d51360428083071d512e045808d071d163e03d858e904f052c4138524a89303848c7544781d202540dd811f8162047c10a54458f3e0522a21c5610ac60a142f0808b071d51062b085672509315662a8c530b62316a62ac5a10b4e315268dcd1f1a360ccc66d543f8ad634faa1ec1610295342e028804d1a1550ee0bb86990d4a158c2b284290a2550e62b0856704fe0902a1bc4b10a7d50d61888678911701ec0428101020e222aa19c5610ac64a048f48a18a8631f743b9542f8ac6159427b842aa85b040433c542b858a1f3a6f7cdef1bca154c6a55429889e1042a13c59f1bf5509618782850ce923ee02188faa847113c9d454218ac2158c03c80770bbd507e0ee836ea83b369c1f28d90a79735442b58d98a723448417851d38d321a4422b91d2a5d71dec3b2528584fa0902893cd391a620ccc66e4a199a9636a41f28d9293d7373c6f484e71a212496184867491f7046c04e91568b2315842b1808b0112177a2c7c085020603f4445450b88ae19bc9d544df8c521b248a444cb8d864baa02ec04d00ba39d21b4d1270a490176028804f1d6a3a641b4858d0b1e164426f805d0e2a4f2c38b405d99aa335c0278e9900a23ad41b4859109be163402e84cb1d7e0d8412394188997013c74c83591d560da41b18eb1235a142a02ec05d009e3a641ac8eab19aa335c0288eb506d2164426f858d1d8a448474988fb1d7e27ac375892506663994265939091f7013c74c805d22423a4c66a8cd700a23ad41b4859109be163476283610d56091c26288fa89bf014475a804f1d320da42c68ec50b22017466b8cd50d2a1b041ac91211d563a4c26f8ebf048e135c47dceb311f639921b4c05d009e3a640288eb500aa335c66a836906c20d64755928509fe141490f8ebf0d82448450c8e9309be3b12942ceab009e3a640288eb522523acc94286bd0d8244847498a191d8a137c2b58ebf1236135c3f24a1984f22862942c0511d6a44a4755804f1d32335c91e844b089a4a1475f89eb28374484a0cc62321dd27ae7628eb31d2615f44f54a19889a178226fc6c10d7a27ac3758eb3124a137c3f2c3331cc901760278e9900a23ad466b8cd50d8a01741b0850480bb0174362804f1d32014475a8cd719aa0da41b086ab0dfb12e4213405d828a014475a844d1d8a112c75f832b009e3a64003805b00ba3994099879b0fca0d6437e8eaa93d71bac2b589ea905b1fd441648fb866615ac48d450b809e3a640288eb50b1a096476286eb14320ecc47d45058a0a142c35554178f6e47d40995415a2324e429aec4b126b92a1e35b86b5150d504e19382a1072d504637d87070d55503e334865d0c2150362588542a8170f0c86353d9a7b221faa04c1f30a99501e2b186e30d0b12dc34254058db60dbaa01c6d109624ab2a00c5431072229c922467d896244b233dc67d0bee19ea441c55f11054ffe0ba815aa25b1cbc89691d6a7fb1b3428e92838e5e4a0c37653fb9f9e3f941ec8fd8a7f31b6c98453f78c460ad29b8c45d08e94c2639693088fb70a5414c9370860709bc07580b1060647843ed53f58dde200443653f38b8218ec33953f1a67245229f7c72b0dc24fb618c86aaa7d718a430b84950c954fa637286aaa5671aa49e192b307394a2645288a30f2a20042b786ef04564a229eed3dd1149222644488a2a7cf12dc29d4849909222029f2c18327c7041410d487d8c5221f439953e1863e04e41a244fd85720ad411a84fca7bf05141a053dd905e19329edc6db070a432a9ecd0cf0e654f5e0a29266a2a3454439952eb8c464baa9ead1510c954f4e1e6815aa7a317648ff808ea79f0b3412253cd866608b29e5c7130e020d642ca53c9824a048c35547918fde1e429e3d3b90ec94f160868132a5db177c97685e4a7870c9c150839ca78310cc1f58131272e10029dfc2370c4615ea9dec1b926cd4eee074803902ce04dc3cc8783231e001405953b98f3e1dec0a4824503724ede15d80d4a76b03a401c804d021a1dda9d3c70f071d488e3f787a8a2030fac2004a2b80a201347ba4a278c821d3a3e7c7730f9e0c0a3a6d2af2202) (ReplayFast.packedGroup 6 0x1b40d055b3875a0ec455152f98d864be2753c0c31d4d11b622e846cab6306a415b55af87e2118a8c1c62b230531ce6428c730b4231eaad6c5b118fd0ce61158338a08f411c1f18fd6ab571b5c2ca55a980b2109401b55a784ee096a98cc6e5263156962d38c6eab470bc48cb82f8ab4300bc06b516ba2d6096aacfd0dd0c0e431aa05d40b0c0e44daacec8550b110f1614e83c5073d566e1da8738a523455425892911141566642f8868ab2f188433c52b1852a4ac2acac17702b54f7617f93dcab2704640ad55918c7e0c24310867505621674115958f8c321ad42b7558d88be4b4495d4229846a08a2ac5c1972b130c6c87055878c420a5c15848899112137a9eec6290c26137c2d893dca61b4c343039550ab0b18fc14983090c420bc489082b0ab070a4c3108610ab033ff43df957f889a109a85bc637018642dc8a453f5a7ea1932a4bc5f9292d1a2e25a868aa7a3175c9e844c38ac6130a6d5c55f1b554ecea1793b2a70705ac9c154c584ca5312a4dc077293551e62fc9478a96b059ca5a44f388a213ca25fc72d097d48f602c923c9007117c401482d886e20b2203c43b080d45360e3914caa3f0994a8f552781ce549a9f4d16927d1543e21b950ea88b0454a2253b582c24ed29d8c459276155c60b29570aab705a4aad51d180aa4742a66c169299954ae073952aa9bb039ca6e54d981ce5362a3fc25f28fd511e0b09446a95f03e4a5754258c425092abec1670261440621b9100aaeb05949e253cd84d24f3292ac28524a949fe365927eaac71b74aba538984fe4e2209ec27f2ac5007609e801ca9cf09f4a7354f582e653d21ffc27f07fd538622994e0a66f097c99b458f8bf2163a445c5f9111552562fc94949f630e147d848838c62220a9f9c61f27e54db6070936ca6ab039c9aa535181e64d42934c6cf24d121ee367887a8eff057c3bf47218d9e1c82433c6df10cd219613a886490eb1b8443a405d80960172a2cc0f528b1289e36e8a26a5931b0c964557b889248d21a5c5fb0695448e2239122aaa30f0c86e431f863e5542abcc30925f9552e36a954aaaef086410b808eaaeb151451351b5850246d2ab9c6430b2d20b60b283eb09ce101441685268afb1b042be5519889210b29c4c4532a31101e0768467080e4e2405a557189ce04540a6556f83ee4922ab6c04d02ca14d2ab5c2650ad64e1aa5bc6bb0af5100e07c80d9296e4902037c06f00ce02d49c48402aad30a7c1759240aacf03ecab2c1f124b5558e2bb8240aac3188433b555f807e1fcc29a800b0801557607c9286aab70ccc09b5559837a52b2aabc5f70c0e0ac2aaac79726f9554e07d80d898fb0a0c63e40a9815602a43085551863a00daaa7c0fb094947460ba91d0aa9b1b7c8de554b8ea24622961c72d2585552632283cf0e91551e87091072a8b066c0cc9156aa870b64446c0f9111911a622e8468a6d71124214514da6a604549b542f7810e4532177c2f70c0e0bbaaa0c55f0c4e217aa9fc5c30f7d2b6e56d8ffd190115c644b87950ae142de85b81ceaa7b03dc92d50b78f6a229a856cebd216e11c4856553b8c76164aa9cc7ab0f25522608694888b17057c2c55119a23252f435555378a12056aa9ac6bd279154ce3bd824487fb0224042821a82530ff4099406d825201b2a98c0932a61547e166951eaa630384059552f843e0912a96c44b011d54ae04b94dca88b00e4078816103760134a228764aa530d6c355552783965372a92c1e10435548e0fb9366aa4303ec06b551f8b06092a382c7050df24f229d9c44b030613dc261842a8573119c9d994d6855f0abc2ff82b8a6b701443bb401d8056009400e803126b55476911841eaa1f0faca87875eaa37060ca6853e98062096c19293e8a707149c9c18828aa3315dc2f05417a82e0852a8bc449084d54560c294f0aa27116429d551181ee035aa87c7a10f8a1012a86d419048115d63628574aa171a341ae8344aa1304340af84e32709535e07694d6aa0f10d420d5505850a023aa81c18301ee086aa80c183043552260af9488a9ff024c07080c6a9fb173c30f8674a9f74f240ad54f986be0d9c355548982621e4c3cf9488a40f1d4490354f7821a52d2a7ac11903ea056aa79c357069a1aaa46bc8d911ae023aa78c285071d4d860289360a9df0074012808ea9db006c011808e867f0cfc19d86aaa9ab07b4a6a4063a3c2018a9f3c083010e4f9aa75c45529d3041425254e786760902a72c2850bc1538e0b3937c813f027c0508610a9ab13eca6a54e18aee1042a6fc2cd0189537623880c6a6a7071c9a9477780761ddaa6dc03b02d611043bb41ef83de4a1aa6cc09329af119c05954358c4250d2a6ac179262d534e25b8516a9a3010407e808ea3c710ec07384670126478c24e42d985b20b8c30854cf83da4c5aa66c10f066604caa65c08301161292a64c44d0b1a48d21ffc45307fd15d62ba9120a98f05e427d815aa98b013c21c85830ee6530e3e68248a98300f40b2804d088a4c9a8f3c161022a06ec8f38148a97f05ac09891f70a4952f6281812502b552ee216842f010e00bc06c52d383064b4c9c7423184be087c11854b9896e14bc35e84e08d17045408b868b0a8552de05282d901b152d610a911f026152ce2239298a9631c1c1c74c7d820e31f2a57c2dd04b600b406c54ad812e0312a55cce10b06)) (q (ReplayFast.packedGroup 6 0x252630e86830cfe492c913485f92922ed45af885f148e0ed45d98b71a2964c4c39b88390d06489a54ec841107e457c86792270d061cda4a4cb9b16be217c5238a9d16e22ec43a88bb3175e083c4a484952b692dc65af8b712d4a21025b8c85f148e2e6c1078b5f2d7e156254ecb7110be291c5cd820f16be12142ac8845101e4b6c54e51a58c3e173ca7e922f0af219cc8d28716ad7f12145b856bd8d6a1cbcadac8910ab1473631091cc815302a4ada56bba646162ab5cd1532bf55ade015815aad6b0484b59c0a303415ac62388f7a953b21c454e550588ae5412b57cec303823e02b56c3790d661bbab1ac63525212e9628e90d097031b448c5494b8db61c6a42fcbb310be223c4a4485f92962ed442f8b81219e49145b8494b92962eca575c3cd2c69252e4a58bb10d5e217c5c086cd173614745b88b8f2d1620d48bf8801107e1bc41f085569297252c5d787512c21252e30a8ba4929325244a583a725762baa5d2c85f170225244a58b71171e12c489683a70d6a2bae57587db17495aa6364873290bf2ecc5af96a9176a217cb55c63d2c115aa65b89165171d5a9e360857aad4b1da496c8bb2ad3f433cb13485f879a2dc45d78b9b16be128c30b845d0a8a2dc424691d9153a5a7cafd8869171e202439390931bb611ec165885ead4712dc2978510ad431a04397569f8c4a5a7c54e86372c122ed2b4fd1d9176a18d45b8569d8daa1d3aa33c25f28cd4e963d187c927495a6e04980c4ad33013c8c7569788a2011c02980f923695a561ee9076ad2705ac087812ead2300643d8818cad1f1b141a4568d828a4b2e36292caac4720e4b11568b8962475a250d58f09424aeab43d1dd28ed1f6e0a292c92d0e4be420687daad1304343bb5425861e50928c0c72d23014f761d993dcaa4f025ca93560f8c3e583a2c4c6cf0b11585636f9614833b182c0ce55b78c2a56da92ac45924a9539e11394e6a78f013c9e352898d624a22b43c623028a4b2411f82b725f2103405c831e8adf16842b7927e9093212493f568582ce1ddab41c80f25b55a0605395aeabff1b74aff567fa2be2172276c051009a13b2b3ec5b117d159ee2428468acf321042aa56778c56123432547d790221f5ab3aca790b4e29ea9bac10d26e9460e30b91828adf21242b7567389421cbab38c3092ac159be2ce84812ac159b61f78410a8331b04a0c547183ce51c2492c6210c7e2492b35c687244d59a63409226accf12343275665892a185c32756638c52192ab30c48d17dd4dc62429370acbf0fec971560f8c76583a413c165104d57ae30e95eaacbb157430d965b8e5218dc146883c978b123424a8bc495eb125457a561bac36594a2b7c6b10c3615bab2cc51d0aa9595e39a863518295956149863f06120bc2b29c6352291594631b9650854b0a941558610aca318d455a45978c76165ab27c5c70dc618ec2118592ac9b104c23a564b8c1a0bd29fbc29727ed4bd606192f4a2e7188433a515ba2b6181c8b956498c2a1cba96fc55d25be4aeaa12c27d2aae5092b23c45d0c964a7423a559dab3a208ab22c4570949590e146963ca2ab1b248c544a989524552b20c3bd229114fe254853eac7f02f417c563d8c72117442f55e988c257a23a5c5490e9558ee3119120ac73187c87756378c420acaae4c62105694cae2af95c88b1318bc2c44c5387724caa361c5b118a508f6361823d068d58d63709628a95f09d4a575633815206dab18cbe51812121c6304b0996122beaae3c2270d55564619195c6966b0a4cac84b09966a121c584562f8dbe1aaab14c74b2c521d3ab16c7d52bb558ae0228043069158a631e875cab2705ccac9562787664caab12cfcb1ea6070474d56239132494211ec23d0472096a1cac18b072a14fab10d61915ce0e9c5d0561f8dca375ab0ec27304b5586e25491d6959b2b345d183b3153158661d1961787422cda8c0c63f230145ee8bd9088ab0718fcac14acd875e0eac5664fe1810e3f82b0ac5450e95584e3708748ac231b841e691bcac1f170433b51738dbe15148b9560d879a431ab05c42508c558261e696078a8a431ab02c1fd0e8607faae9c10d02be574ab01c2972aa1580618c813f07060d12affc6410b25476636f864523b157f64178844abf70bfcafd51d98a8a4762afdc62d0c9d57e636f850ca28b0f1c8a2526d8c8a47661e7874e945f0eb41d58a2ea2ef0c64936419f8dce47620cec69906420f048bb819f23aa06748ab44bf8dce12fa973c19725cd57de0b7811eabeb051c12183748d7f1b6c35f83850e3557ce3e28816abe3110c29a55ef8dae164aaf6c6950d3a1c6aaf5c45d107957a631c883cabcf015c02c859aabcb183c15955e38afa23c23e5c2450f961e92af0c08d04b5577e22f846aabbb062498f55db87620b4aaecc22306e1575e111825aabab0f0c95b55d3a65e0522ae8c10f0265505e0878167282d447e88f8214ab9f169c36586eeab3f0f0cacf48798abe21e23b3c7cd0ecd4bfe35f92feab9b0f2498c55cb90aa220aae4c63110bd571e1928036ab8b1b942cc55c18c565702ae1c6e504b20dc2ae0c4870c9556fe13b82ee90f31b4c43c431d8b3a132a114c31d045156f632086dd0b2949e620c9279110508a614a8228ab77011402082aeab7319141e590c6ab6f185c3098be8ab6756cc52683ab145900ce01981a0ab6b) (q (ReplayFast.packedGroup 6 0x1a4434c86a70ac6159c1a2834302fe284c13d82a906125bf4188825b0232023c1b6853329ea5c24ac94a138d4e1a441a2970319024f844f9c1af034648e22c8c59111170e845e045a9adfe0dc22c8ca1f14465c022b6d6730ad9055e3ac81568b1f020403c86990d4a1a9c34f86910362069c91d415782ae1a6435286a70d3e15842b186910b1e50842ed859125021c4ca0f808108ae16a46f7821b1bee069c0f081e5036606c491d45a982ae158c2b0858f0bb60e1459c83a718cd163e50985610ac6163c62c942718bd163e0ab8a131bf631dc9198a130ac61584a198c6f0b5231dc1c289f513e2527c6b2826b0b1e14dc873458f8ac227cc06f858f1116352c6f28211092a360405d8caea86731dca4f8d650ad613346e341578d321a9c2b085630d22055c2ed8591283e1d6438c96f508b20db41b896ff2865076634c86a50d4e1a7c34881df03b248eaa0fc5610ac6021c04285dea6cb158c2b296d498ef158c63b4c81830603dc34c86a70436078ca0f4c7798ee16c42cf8c8098ef15842b195a518ed2b6e3248d9282af1a64348970b02ae1d5456d9365293a010c08c91572e1b182c2fc80b9056d5c260f59238a6cb1a6430586a70bf2158c2b3836f26ca21941584adb8d4e1a441a385610ac637ec6b28da919ee0ccc5a441578d321a9c34f85610ac6159c348970904824484046836d06e25c44090815702aa48f4b86875521c20f446fd8da91afe375415d8adaae230114a4e915701725c24a4a4adb96920de42c18adaae1f551c1e8570d8d321a44b85c7590e2d5c26022949d0d4e1a441a2970504f60aa4b7e81192e1248e40d1875917755c2607c970906255bf634c860b0d4e17e42b185672df95c2634c86a705be0b741b65707823248e2b82c6a70d220d1430585f9056a06bcb81d4a72df334e41ef8d34a9273524a498d34977736a41f08d4a9427283cb7c8bbb14265c0630086090d4e17e4aa356ff83be086ab7ed10b26c95a1e69f8ca11a4603a40b39686adf7463c3c0879901620034abe56f98746321ab7bc71908b247a2a51c12129455bd634c85610ac61a442ed82790e325bce22c85de86f70dec3b850eb8ac243aab78c45718c92d265a88b410b422d22895c5ff0c0e19d2151d12b078a0a8a875c4b70d8243aa8dcc455237148b630a9162a2570f140ce8bb7896e2eda1e2c07d0086011c91683c1225609dcac594b9071d0a8e91683c1225609dc373832123aa0564ac58197289651341e2839f2aee0a8c06c81fcaddf14bc38a56ed8bba214c44152e190d6202c3159183244a0bec97056eb89624af2b74c5d70bb2023a941c6af25055b9e2ce9638adcb42f485984711d855aa647080c3117559e603a80792a9654b429d563f890a4b6aa96c6df096e312296dd1cb2cf124c64988934a397457c3b492270d024942498c9430a32472c4ac92db0d0219fc2978931127a1554421883f1042433c2749245083254b2498c485126154b64ad8c8510bd472e4a891cb0d5e25628e5c9430a32472c4ac50f38d9643ca9fac6352d514b6e4a185192397490c49850b78b3e217a642c6410dba579a444c6af0c2a18a4364888907a60f549fa48898d5e185431486c909be222496d88a498e31714af74c4980aa016428b4c179322263401b4bb78d7a43aa1dec3bd216d2d2e02c952c85ab0b546244a09848658fa503c46110ba472c61d45f182ee533a16ac2d516960e9c64242d585aa0624ac48bb70746321216acc85140e282416a85411072226495d87db18e10b562308c16859f0b542f882ceac5b0eb43d98461051a062c2a183e32c5a20dab71c36d03d60dc2b70c4612d16491c23f56df8d6e4932b6ec1bd1d5d5b6e39a915d10f530ee3698c3aab370eac82c513d81f20c4a632c5630ac21782631d1ad04b52e7e6318a7194e20e8c5cf43278aba186c22e85f485430c9c150839e987718c489e4ac98da24ab2538cc63052e451c53883212636580c1ce8ac918ca062431b8c3b0ede566ab6cd589033606648ab92b706361b14396968d028a0d2411a917529e54afe04e8036a32b4afc2a047e98d121a0c1dc87e9232916262c4885308fd5b5e362804500860d1a3b1c4950c2e57ea02dc7970ec6016c0995467809e519ab5ec619090a5af287bc4b10316150a3d9c18b08c243dc3d9915f0fce150c3449194a3431b348d056d5889a10a2abcc6212af1590e3949642ab87570c1e8489191221562a9ec1d72a79401606d8e889d7b40149988ebcada7167420995fe9123224495d56d18b421c8289fc243227d5a7eb4f888eac8318dcb2052db905e4b6ab67c2692b1d4a8e8bf92a2ad9b0964b2a56cba1b62f82b64c6350c6e2a4ab63c18b039d4bae975824aad8b1efc55d56c38d924aaab60c63707661ce2b5fc3b90e7157d6afa84eead73229498256a58c42555c33c532f821a057c99756838f821f8aaced59d09dd074e27381d2ac6b193c1ee8558ab9718a439c55b58b3e220a93cc6d324f153f6b5c9250a863572c41b5313889a09fc2f246638cc6184296dc3df0c9944fe17d913e849f59543108309049e19d433c84570bc14a0e36586150b4e4a0a925d6831089469631a873298eb1184b1a4bb58b4e167c63a4bb38d7a1c625d8c6bb0c7a1b548d24bafa86216f25cdc44b08552e3e1078c1096bf0bfc8c1485f90be2e3a523c1b109c1) (ReplayFast.packedGroup 6 0x13c13d82a926c63284195837f0fc61eec6e349f381da03846df8cc500a631f23ddc03902060c4c33686711b7e51a4076918e82bb2d243dd815d02da058c69f8d0900aa04644f981dd23511eee3dd942904c6013c93b82a9194200e43b8876523c21dec122800f016149de0278d5528d6087c93b54298ac2158c2188dc7285210c4a349443820e19c4255543f9b7e10d46de4baf88622ebc21c943ba7c236f25a4c377169250d63538691068a4d8a5a4cce702d2517c1318243009e355410f8333048a1f1c3bd87bd0fc22d241bf87bb285a1d942da8dc4825f0434097543386564d8c1978d54a85b1ba42b0856328fa371a3ddc263285a355410f95330f7650b46aa832f266d50b6a1683df1b1150b61bb86a70d220aa49b18ca1068a0f841e980e11a7e36b4662817b03c646a2a14c2830cda177aa13c3e51b1150860ca9156a83f038c0778cbe93e7010c4f953d18b42167c16a53cb80a6015c17c53458d3215842b186912dee1c5a9a1d6d712554cd602185670aca028c08d8036a40b07d409551ff8d4e1a44b6b8343068a0aa4b8351d38d6a4932414d3430a5620a48fa8133295633d26eacc771b952efe5df8d409b531c443ab4d7f9afe11142218dd89aff4d146f64c779bc2160c6ba4bbf9a66160c6a44af395e637ea2b8c6190d6a15c495d4baf887e11146e04b499aaa08c46b74af39afe160c6ea484f9bf6371c2b58d64909315842b1845728a514ce0f190fa869311640abc28318c902de0ab8757016e14cc6fd40b782ae02dc14285630ac2178422c884f23a6510a0abc3491446212405b81570c0217e4579870f169203fca164af3869202dc1c28b53293e14cc99a8349016e0e145a98a23109223ec30586a7073a222a1a4c849036a0d22427c5610ac60a148ff4349909e15842b28349140b114c208484f909e0d264248041016e055c30086a70bf21a441d383a315e60e141a482a914092bce30086090d4e17e4579892d2a8d284e352869109c1213e05b82850d4a15842b18691175e02dc3528691240921266d480b7109e284c866822b06ee14cc2b183a318ee217c4248bbe975f2ebc2f04da9816e213c5098da9219a055cabc833d065614cc2b18bc115ba0eac9e8938927954f4667a8db706aa0f4468a81b92ba54f2e05b8da9219a055c2fc860b056a0e0c51191b7067a1a943488baea3ff114c2f051d38d4a4b8a866c60b0bf20ada6d4c0b70c1617e4a2082b6942702dc2fc860b293e0ada4fac5f923fe284a427c60b0bf2213c299860b0ac217e4a4a9589056e08ac4fa954490932124ac749f593ea12845114c81995a3454a238d2c975f11642704b4987124f422c8c1a7073902de05b85912e05286630585f9056527c613c825a8b2302dc29981570b2235243368d4a8b230f846d3866d1b5102de0ab85630ace02dc9e580b72dfa527434c86010c12182c35385f906da077c2c883d123f6551a2c8c157061202de2fc80b723a505fe17983d0816f055c05b817f26c650e4640417f808a52740ab86990c02182435385f92e0a5bf413d830922d20db45d781592e1d04e62308540816f1a64348817f0e3650e405b86912c0102de0ab86990d2205fc38c871b0cda175ca1c8045293a1a9c1a28139016d05fe2c88045293a055c30085f913e219dc0bf936293e30114a4e86990c0217e434885d70bb21c34a1a8679011e4864b7e459182ae27c4a0f859093e31a64348871b0cd61c622c8c1570a6627c434c86910b221c5c338941c93e335242c8c66f0cd62862299c1570d321a442ce89f116921c6c38b85330ce2164486696f9283f011422a949d0d321a9c0828183011e09cc2d4c5a906d9433634c859d0d22055c38b8671294d164634c859d13e21a445a481570e2e14cc33892328a6716445a481570d321a442ce89f10e361ba4a4e86010ac217e42b286772dfa05e486693e1236e104429951b7808a09ec8db45338c0217e42ce81570cee191c2b185670a664f2e13a830904b514ce9e5859d28d25bf434c86a706da438c29953e18ac6159427f842aa1c7040cb7f50cd8d3216744f88691169214dc38d4baf8ac6159c43296fd293a1a64353869126c60aa41a281192b2653d4b7192388a6709c4a35853302da433402790e31ab6355c0788583175d438e2b5821f1b7e36f407894c4a19b353c2b58d6e8b2331dc2c84b4993e2438c3538691169243349b14b498ac616444f886a70ac21a441a183a71691438e9f08156816f455c2fc856509fa02dc87153e18b3a32062fc8601140927c62ce81570c0217e44f88c810ce948ce2fc91d38c160ac2637c3a71609317e2b08565285128163ab867493e3317c2c88c8113e2158c50281570b3a17e43008673020e0a040ab859d0bf2180433986a50d4e15842b18691074e2d241c1962b011e115422792e293e3055c2ce85f90c02320433982810ac2158c2b38c6f13e237542c18d7f124a096a4f8c56113ea27c408382810d321a9c34f85630d2211248dd91b5287648f2640cc5f0ead31de2b089f513e2180430486a70bf20e8caa38bac940b28142d08a1a98bf16442fc838518ee47fc62f4c77874e24b262fc591070a180430486a70bf2551c62cc3a3074e2bca509c6010bf219cc8e9810721cd16460ab859d0ac231e42b18c830b4232242c88b531446287c0bf4533a87e34c20bfc6bf070a))))) (q (q (q (ReplayFast.packedGroup 6 0x134467340138026032c6cc812d04da09a46c494351aa9004e3af8dbf019636640b480131a1204343e3813302ba03ccb7e8d8882bb04340268dbf019636640b4803b0ac615943c987990f3e463c21884351b7a10ac271814c80271d7c6df80cb1b3205a401d884913e61e640ae8013198a012c3b887bd0a523554199948102652d262b3856500824afa294c75f1b7e057442480cb0026331409686a70d220d14065812d286a36240258d9902d200ec2b09121287235bca158dc4802727cc3cc8055019636640b480131aaa0114a518d23021e0cc4099401393e61e643af8dbf02ba21240658d9902d200ec1998133000e004c294415d819636640b480df01e6039c07680f11b1233146508d3f02ba026c0ee8d6f05ba03524f9c75f1b7e1f044f980f301ce2d246c48cc51ade2ebe13a89f585ba45a24f9c75f1b7e21240658d9902d200ec34c86010bf21a448c78051009e012c6de8d6f198a27cc046844b089a45a46e08dc50e360b743758d890cee192416a49f380761d7c6df8849019636640b4918f00a236f42b18565085121262188441086a50ec6e0475f819636644248d3f284e212469f875f1a46043c0658d9902d21f1c09987990f8204b4a1a8d550ac6159c1ed8dad10ca4cdc6b748498196041442496fd02ea086c0f08dc29093362406583df1b311f1e06583311b311d7e3af81a71a7d1d7e06583e11b3108b62b0856304ba09c41368dc51b1219bc22b85de83af220437640cb825a1a9434884e10ebe34fc0eb8d8901de032c11691e11096040407d884919411d7e0d3875e83af1d7c11691f503ae3284020809d0552355419a81a51a7e059c099810b021a455c02a8d0883af08b48f087c703ae212663e8cc483af1f1c4f9875f045a075c69f816700c5075e0c081d723511f1e06581070ebe03a40708d3f198a075c92d41ef85be07ba3afc0cb045a478469187c719421f3c6c489f510921d7c6e249f5845a348c08791f502691d7e11691e11a461f1c65087cf0ebe36223e7c0eb28e91d7e3af8d3f0656167406581050302348c3e38ca1045a4784140919328ea038466280530f9e0c4c16e948523511f3e33889f48f8f348c3e787c7021e08b48fa813313e70cac19a94411aa91f1e0c080cb0202010411687bd02d6057c6e08d0908aa141c8e88d6f04fa1f1a3e7cd3f0ebf348c11685a9a3ea538a065c22d0f7a04b401d86a50d4e159c2b280cb1ade013c5a48baf1b1209844f98d3f02ce0f746d6875f05760b1466280530f9e16a402080f5013600dc90280d48b531f3c4f980cb1ade2ebc6c48261009e16a401d96868f9f2ebc6c480cb1ade00ec027822d0f7a2d2413089f31a7e059c1ee8dad0ebe0b146628053057647d42b3856503de028c03d8037021655f23afcdbf0ebe16a43e7475f8ebe371a4f9c22d0f7a032c6b78b4923c227cc0d98ca093e751d44f94c7d812602c25d7cc7d198a2ebc6508093045a1ef40658d6f16924e825d7c2a9175d31f60658d6f045a1ef45a487c700a608b48f0804528820aa41958ca100c651d40af8d23294634225d7c22d0f7a032c3e38d6e969336fc07980ed1b12328415487c7a8fe3552065c5a91b7e09dc8b480cb01e6039c6c482dd198916a621887c68197032c1ac8d0902be09dc8b483531b5a16a401d86010c16463c3d28b48819709dc8b482bb06a636b41ac8d09175e1e943c78c7d1b120b7466281cd2d36032c6508471055236f46aa936504d6371263ec35307aa36b25a4cb4929160bd40e181c91b8634fc69180f72ac908b63d0822d175f0d641a98d091b5a522c0e181c91a7e27ce0d38d228f8f15842b18dbf088251a46e0871329c91d7e2b085630c8e19246e2870f0bb5105e0ee821a845b35bc20b822d1b8509160768770845b0d546d687c70d4a1a9c34f85610ac61594116806b02ce05ac69f8dc127660784a638dbd005609146e2871308b25392122d51f0b06331412580f7276d08b61aa8dad0f8e00ec3af822d13e637145d787bb048a087c6aa804528824adc8db8cc501ca038463e51b780aa158c2b294a31a460e4c42f85831b7a14242174245a79e091466282bb03ee036a4f9c75f06aa36b40bb8055009e1f1c14291b71aaa087c9e78245198a0aec16181f701aa362400d809b29da328421889f30ee146de1428045293e023cb7884311b7e1dc407680f318fb32841548d88845b09841328d89045a37123afc17700aa15842b180870ebe097c13082651aaa36246e291b725011d7e06f808706aa36b402787c70ac2158c3b88baf1b8a5394a4f87131aaa370410f8441279e36fc07d8cc4882f35bc02787c70f4200ec34c86a70d3e158c3488d0906ea057c086948b029a138c63e8d8904c2370c3af9429010e037ca16923d0ee233146de82c5082e4d22a14c1b92852086c66281c11a7d1d7e0af810d029a138c34c86a70d3e158c348808b030a48f46e0875f1b7950b634c86a70d3e158c348808701be03ec91e943f0ee150a60dc821b1a7e06ecab28d2298fb06e463e8cc524ef0b7c8b34c7d837207049af8d3e96930a041a9916906b20b746d68d09198a0734a4547bb809e09943b845a9809e01346b783591a1108b62b085631b8e1c3ca3e415d82060ddc121815d285a37143758dc103061a6435385a882bb05746aa821f04c650cc1bf9683045905760ae82bb04c6) (ReplayFast.packedGroup 6 0x154ca2a8ca51b9606b4a508345021e0cc45808b3d16564e0c30d84e51005333e00985610aca1a44208844718be1a6438d811100a237346e58553199d339e087877699971a6430586a70ac217e42b1856704ba339c137827104d609946c18d511ad60904a1a8057175e332c8854ce784ba15842b38da704da098c1348d911afa358c02b8baf048250d4b7e8ccb835647fa585cb0b022203a401c86990d221c6c5fd801318be35fc2b185671996369c26d8b9f19ea0f6ca0e83791b6e04dc43287992d3235f2665c01318be332c6d08b0b022203a401c8bfb1afe2d246cd805126c21ee410a81b906d2138c2a48da299972c2c34c86910e36004c6658ccf09b633ba665cb0b02221a64348871b17f6004c62f8d7f1692332c667c6eb173d332e6658dcc961704445fd801318be35fc2b1945728b6326ca2a8b0b1b4209c46658dcd225214249da8d0e999709c408880e9007201449b096fa961704440098c5f28b6326ca2a945701d200e45fd8d7f0aa6367c37582711616332c6e580510ee201c48fa87f10b16149c68684e303da1522665c1110026158c8948509276a3432585c1110026317c074856329422c2c087935a9937136c0094c8b992e517464e452589ce14923afc0550ebd31de07780e91935304e028804f1ae12fee0b7816d1b41286612e916923bd28163f1837e8b4b03c4665458f9bda52a46e941298ce21d72088c1290026317c2668111140a06cc0d885a5011602342238d7f01ee014c02385670aca2fec10d803703ba07940698d0b13d645a46bc8ca91bba37a46888df319e2099401c80ed02d64992088c1290222004c0d985a5010e022c2c7821b03c2333a413c115104d281668480128253004c0888cb90ac215945028c5f025127d61d7885e8253136c6a48d43088633740948c9501da28644fa816902d634e4b4b8d4493eb27d46988baf1a66087c0278d4904d600f4023877123ea304c9be8d1898272ebc69980f900a6159c2b280a3294600dc67e810b278d286609489f5143104a666e812902d613346a2412980a615942b38047013600dc0858cdd1a8635244fa8d3104d6304c0798d35175e34cc10f812919ba0cd46984c139a9227d4698826b1a86110c60980530aca159c023809b006e042c3bb8cdc982715842b280511a82111c20849f59a9227d469c8c5f0d321a442668d450e361bac60984db2869304e30085f9292619dc16a49f59a92317c6a184430ac2159413e944128ba0cac66e803b099a35140b589f50552104469a8447291e03cc1378d4100a25a4a4fac03b0886182c2fc8c95056a03b403187bb13ea34ca605c285222d2fee02986a50d4e086c5fd81dd025516962b08565082108b630085610bf2158c2ed81570cf1044600981110b4a004c6058563224608b405e85610aca06cc208858f010e022ca924c0b98be004a5fec15f26e92fee5fd821a961b051412045a58ac6448c6a084710b490446009856302222c348918d40961b004c62f8b0c97f7064ca104b0d802606c40d98b4919d22c3407385610aca328c049841108a237340b581a71a4a4c949be4b118f0602c2586c5631617448c6e54111802604442d281b11a12317c6f084390826180405e860b0ac633b45fd8db116162c346ea8d7505f20b345584b0d86b234340e69488961736c46cf8b0b07b2362a585cd9f19da378402386990d4e15842b18691286a356c1a38333161a2c2c4868c770b4209d4588871b08a2473a5fdcced017a1a9c2b185670d222fec4328dd517fa367ca1a8d5b068e0ccc5864bfd8ac6262c08180470366076487d4bfb9bc2012c05e86010bf219dc6c5947304de2fec43c83551a192fee2668d9f1bc21a642b085630d22376438d86eb18264f44606487982be5a22337c1752dfd044e2b085630225169662f8d42822719bc8f441118826012c00986990d4a15842b180e7086a339c2668d451a12352426d811119ba33f4289816b09ce5a245fd85a517f904466738013082634246a484cd1a8a1a642b085630d2204446058bbf06b234e438d86eb18190446009841319ce136c66e84cd1a1235246a28c8b01ce012c34c85630d22044460a8bbf0b42306c1ac871a822305ac01d84350d6a4aec2b8889504d6536c0388015022604443f7841d10f2541a684c5610aca2812673c013017a039c30585610bf215940d984110116163c15a91a903720784654809301624de4a6e4cc584d61dda650c7430a992d262b1912295b737ec56d8de48adb139c413422d9bba11c46e7415d8d6a18642b6411b80aa04845a440cb88964f82009c01319ce158c6e1811b09c6032c6e0815d0a1236f40288437035606c40da8d231a7e32840b7803901d251dc3c091eb0a6a14942a98dbf1b8e08b46cc945d06b243f48ef4c5580aa016428949f3822a052a3e3c7c7173d046e0098ce70236564c0aecd090026339c0d581b11a4634fc0ae89f28237370c08d81e103f234fc1eb8dac8237342408d8c551a45046e6e1801319ce010c34c86a7023606540f991d522ad31566e1801319ce010c352860b0d4e1a440c48c55035e07940f3839d1b5a0e4c09d8a47126248e262ac1b91a7e27ce0b081150026339c0da8ca128ee4d3c3c0484988aa14ea0aec01319ce06ec0e08d2302ba33123e3c5610ac631523afc11922ad14a60a2949482bb014c99a40cb8026)) (q (ReplayFast.packedGroup 6 0x2dc1a285a502360f5c6d8411b85be516205bc567068a158415480e300061a642b18691022602dc6698cbb0ad61d7c66384e5199a15b402b886519861ee408d8359196e1c6c66087b7037e1bac6068a750832056461547b999863334663820900061a643528561196a144c273950f038632cc53088fb03f915b607180b709ca1d7c6638003068a044c66982a9197615ac034806701be32f42c187b70f7216ec2b6885a8f730a04300860b0dd23354338831305f20f2c3aa47b7999a334c34c85610ac61a4438d8cc10dd631aa272c0e3016e1d7c6638003068a044c6698561055232ec2b5804101be158c22a87b709ca32f42c189e704611ede22a800301c602dc3af8cc707d60d140898cd3055232ec2b5804100d2037c02a8179011e09d465e85830f6e1fdc20247b7843e019ca61456d8f7a55aa272c057046346d4b7e40b7835a014c020809b22ae0d145d782a901be1a643538563232e036416f886f0ada1d7c2729523046249b46a78d571aa602dc2c189f489cb1a9435384e48ebf158c2b2936a846315b404d834500821d7ca918cf10136000c2b580530082455c0858baf066a019409987990f8208c46bc456d868a026c06f80d9057615b4029804122ae042c5d78113055201940338d151afa358c3af8cf50f6e04cc3c9877b2a5d1ede67a82a92665044e22b81128adb4ef404d80df0ada0362304c3eb083515b604d80530082455c2b6810b00ca05222b6c34505be0aec5d782a900ce1e9c3e683d71aa654bc6b645098f9605221a2c0ef01e21a94353941f18ee362c029809b0082455c1a28147035a13960da812a868b341402980410136455c00183fb0c1617e4a5382b102ee09f4a2091b90039004e3ff87988007004c26680028223043c0de94b480d710d48c740638872463a00ac3e11b3d000e0098d090026317c08882090ac6159c1a2800304ba018c6f6801504de09946c68d770552096c0359579293e1d746f740639936000c1a2801318be35fc08885610aca1394137826b00c61044223850906a60d642b682a907ae36122b6ccdf1ab6354c6808d570aa604340e1856c8a1335a415491de80c7000c272826519360d140098c5f022214246ba855300c514260888c9b00061394135834504ba163c033801318be08242b1856704b60d642848def0aa6356ca4f95790eb9163e30585f9056914262b1856704b60aec1a98111175e01ac66f8c971aa6340465d81c32d3643b4a45406ba93e55e43e340638a1201ac0338ce11ad232648ef8d0328820cac03194470f6e347410a81c1038632f40f78d6c8a130d641eb83551ad9139664d800300d6019c1a2801318be044430585f928b633d427294410656142465682b500c61edc10a83d71b6e0d5468a8c810382334c0f7c0f903dd142664d8cf502220d14001801318be516c27282a907c63642272c06b00ce04448ef835306b236dc68a81c329ed00566f6826b1abd000e00984db000633bc088947b068a163c585801318be37640788d7f19ce34a400a81ad194d005600181110026317c6bf947b19de376407883450b1e2c2c6738d29007637b46e693610f72005402393b5042a343c02a94a306aa33340e28db2802b000c0098c5f1afe04442b1945709ca329c00a91290a12136c68793b528a900561a2837709ca2d240018ca70026317c6bf8b0b1b9a04440098c5f28ae376407885610aca104426d808b28f651543b88071276a339c8f087ef0eee343ca50800d002a533c05984e3090a541a272c1110026317c0018dd901e20d146bf85610aca136ca3d94550822111c5858ce7035a5282001c1110006084c08880030aa60d140098c5f1afe163c585816f09ca00ec3b8807123ea1fbc4018ce7294218240d68ca48c13372cabe93b5002a343420f83591ba9139608880030026317c26d945480070d140098c5f1afe163c585811102de0ddc2b085650822136c045860900062d2429a83690f72138c272945119e2533c66d8215037e322a272cb0b02de0ddc5a491c10dd21dc48fa81370656512a001c01318be35fc2c786090ac21594208807909b60d1458584e5022205bc0238563035a5c045fd8cdb193a000c4ed894113a2274c1d283930b4220a41a98ce4993b2c2c0b7836928a20f5c645c35519c92fee0b78ce710f233ec1eb83551a4118262b085650026104403c8c5f0222011c30086090d4e17e42b180f101de16946c58baf2a8e375442f83a318b92d2601d803d0072322c6474b0b98260d64685480389c604440b7801318be372c02884e71bba34340bb94cf1a4e339c26d8cec8b1f2d2400944e58026158c891811102de004c62f945b09ca32b46f080f11afe374c02880390a6a1ee410a81b90ee247d41a284db06d233d4271858f2afa05dc085815a89cb374c02881110026317c6f080f128b605bc6bf84db19ea00ec27243458026317c6bf81110ac215945fd8ccb16160d146f68de1195a516c07884db19ea104401d84471ba60144272c3690ee2163c8fa811b29c634b21a2c01319962c2c0888bfb18be35fc2b0856509b60d146d08d9f193a338c2a980f1007610442238d9b00a20da43b884e723ea341ca71811b1a3d0d1600984db19962c2c34c86910e3604445fd8c5f1afe15842b28411088e333c1a28dd919de329c07881ad0eee043c69443458d4e158434886eb173e) (ReplayFast.packedGroup 6 0x1ec021807f06260bfc77e44df878a0ee43ad807b00fe0ccc26f831305fe412a26fc4df07721d6c03e807b00fe0c4c1c782ff0b4a41a44f6870f0ad6419a26fc3b90eb601ec023807f06260bfc82d42bd8c2e0f1439186b70e5e121c30b863908ba01ec04083b9094e010400d875b01b20f1400f807f112e223c407882f0c9e192c2ce84df08f23324209963d2bfe0af412d8e9489bf121c30b8043008a0b1c16082c52c7a35cc6d78ceb1ab20d4c1998d9c80830f1402088c288cb07140e68f3087730ee41e2c927008224ac1d1960312090ee61d388c112a90106add80410eb601ec03f83128083010431091fb09ca0a5c6b3404192821d6c02180470082119444790cf11c62e044af94b912de1b2426f9641077222f41e2892e88cb01044a0964925761adc023896525922422020c04711ce010444b92d924a2244c49192c913d1010603d80811282191c256804111da125439888e70ea6395c02390a308ca01148138de30c52251430a87250eb620bc41e864b0c9e16742b5857d13d223c415f84de91cf23b44a08629128a2e0424a86150eb6010c02394b911ce47cc48786b729f9251624a8615114a20bc32782fb2b7523b64a086290086011c4768a712972267446489b491db1d6c47689410d921abcb4f9648928325144b482d50d5e2504928888f219e4fd44c649698eb6251447b86371282010c02394b9134e23244df494589ca0e8c31091fb052e0e9c482494189ca0e9c48449338c7631c2491c6af0d6e248a460c621237d1f663ec96488f6f18a432645a5808a011c2d2475b8eb61edc0218047297224cc4d686d112822294417894513ba480c50586290c2625a42ce859f118125a6325849512e9251649980470eb61af402292c713d925063ad87b723321ccc5008629241e282a499c9330eb647cc98d829323f6188c8e449338eb6011c02194b925761edc44790cf233224cc010958092671edc4d19203170227da43cc04d10f11b5e36b85c50e29244e35a92509193117c948475b80fe020446485690eb6480c2f2475b8eb623243db87bf12d24664499897490b70134931475b9192244c3ad85a10b3a23042d0859d0f6e4b6444790cf27ea216a3adc8c90ad21edc398807b00fe020490185e5095a1d6c0208047127339748538467217d24ce45087692575244e3db873111922e7c901896f0ad201ec022804700fe020416a85e5095a1d4c24a91a7217d23ee341918a9193011402388c911f627a2464c045008e232447dc6c1258d23263db896513da4b6444790cf27ea260a460c7bf1401216e3df89888f6f1edc4bc87b7139a23243db9203141e216c50b8a1f0d5e230422f9251112a223c400917f11f61a0c29e48fb92561b1402180470dda1bbc28c837709c21aa49a148c98f6e230e1d38a1e918301f403d8045008e01fc040859d0b6215f48dd485b8f6e011c02194b9136227348f9892b12f248dc41c889925e6287a3e5c55d23d91ede3db87ca9007147436686f08f6f19143db83cf240e200a414d1ab246d200e02380432972200c4d689dd138e26545058975246e457c14992e09007200c1d391f31225200e023804329720e8c89780471266253449c86150cfa1adc35a8905259225123dbc7b71186011c02194b911821af446987b7008a011c40192bb258e2322401c7b7111e45fc91b88bc8fef071c79e47b78f6e1f2e43892030eb91ee619a8fae8f6f011c02194b903721524adc475f9f0e4ca479a460f84d610fc9da45a58d764b1a2c4c6af27f915b604980e127465a6a272c6c5063258aa211c05700aa1aa434d837485d7015c029860f0c0a0be2052c4231c3e02940278f4d14561884311856d1efe162422484e51ef20bac4b54589814a188c310804b1ce628acb368f710b1246147bc45899456013c7a680a50c42188c2b68f7f0846387c175846712d5108e211804b28b239ca2b6c279089a16342ef44e58892111c7bc84671ee1108e0278f4d009639cc1748f6b05ba0f547ad42e5888e59b2052c04b1ce6029407b8f3d01f23d6c0278f4d05ca0d4c1f28f6285cb012c73980a501ee3cf407c8f5b07ba3daa052c04b1ce6013c7a68a2b1a260b9405242eb89ca19247ad40a581b200bc01680a5014e4454af0842885cb012c739804f1e9a28ac6898d1105ca0b7417595691eb6184406b94c91efe15b421186770f7e55ea211ca2b07e6116c4c785a50846560486444238096013c028842323b227e450886310b111696a6487bf246915b651586470c9244147bc44e58c8e013c7a6804b1ce60b7413a913c868b00e4025944885bf4f349bd94cc84630ed41d68aa4823751cc65f80e71b1502de00183fb142501a6034800301d2038c1a280b728ca32340898baf195a32643af8ca307d6160c08d8c910ada324c08a81bb04620b7c20f922328790b7e3af8ca309ce13446534231816e03a408d8c9100d251940718c8d068a2ebc64c8113195a1d7c65185830ada324c0dd82df00060fac02980df191e13942738ca708aa08c22b6d56719511396a8e877e823703a405b834528ca044c65680e3191a2ebc64c875f1946160c16f80532946046a16fc0030ac2158c02282df13c9046e05b80e9068a038c6468baf193251940898cad0ebe328c2c1860b0d4e158c649839d10be0e4c08d8c9e85bf15ac64b411b85be55bc65440b781e2))) (q (q (ReplayFast.packedGroup 6 0x20d42ab882109d6070c86887572ba63c7a02dc6c918462f549138839114e4694600400ba45612dc005805b17964b6444790cf27ea2fda02dc4c70d26016c35788a3114220043b492bb24a259245ec8bdb17ba5b9c8d0405b8d5e1b2426084c7099212bc08b805b0e66223c99f4117a48a300a02dc81d0d5e1b2428e84ed09d64a9c27487330e6e155c2aa85e70bda070c0b0843501e21cbc3bc8895022e2004a44814923421bc478987a504e25292005c4af2579002604a818c800f0a0413e82ae800b002c0048007000a016c9c54c77821a5232638c0e128e9318e0269571086e4982292c165086e149262fc0f10de21bb424492c098572fec39b873910724c52284c2712d9d031631194b6801f09849d2878d018a0034007850897f7229c98e8bfb1132211c39b87390cfe179c3978c1a97f7229cae588991856211c39b87390cfe179c3978bfb183130ae4538739114e22642f38c2b26221cda615c8a72cad2fee907965097631ba43ae4b4b82b21b9cb514b4984e6575a53ad4ff01264e8a4c7c2530b92587a3b3c04f0ece263a538d589052e0c6c97c8623047e56c24ffc5cf0ce5278e81590230b06403a4c3c6d50e31259e2e784ca894f113c253491d807200f401f902105523942459c88322ba49122b8c4b71b5511b64ff8967130e22cc01e803f0c3a11b42b8880713c6225c92886b70fb62472236c039007e11b2530c3a707462b7a515c1150392063250fc0eb04c247743e74a17a8fe0cd43e087991339076636984190c621184258916d08e9006e00d81d89427006cb804a1180365ba2507c01b2aed282e00d8b4a9403006c5d847db80361f6a4fcc01b2b2112fe00d84be93ef006cad4431f80360c7a4f6c01b236927a600d948689fb006c27e49e580364ad24eec01b256512f600d84bc93b7006c91d43f780360fda4ebc01b21cd274e00d91ce90c7006c43149d1803645d24e6c01b22ad141e00d8506806f006c01b408f8036023a4e3c01b0c4213f2231c0ab08c52416395962e90df0a7439695a305f20bc405180a70cce21bc3538904878f065c1e3915a937f006c95a86a925660e5c0c483a925c926ee00d96d8936b1914320825a936321c463149ada41607340e28f4091ff058c0a4405b8076016a035c05100d51ece0c088fe876f0edc3d949a7807a519a391c6b50e450afe24382be8a6703dc29947e98c6e1fa24d1c63124f126760af93c4854319141504995821e5232304c4330c11263e12f952e931b038caac498981c25a6a4c1c6c52c0125e636292c292eb1b149f743438d8a0d0a052c04d014925be36292888e471c8c96f468b8e4e1a2a4b5c7232bd50a0e39395e88167015ca4d40418036116414191ce8023119caaf878101660014008804080d703c40354969a012426c0e28ec292cb006cac486c5028a066c87a823522e923ce37081590a5e15148be42a186460f3414d825511e60be20cec01b0d7a06748bc819727f20a848ba495f8c160e7a092c37506da0494aca49558eb240224a6c05900aa1b64297914e928b07140e68f388d1b1a34349851292831b64289448982de05b437840bf88ba122405f847a925f139c856492b9eea11c47bc4927838a070c739492380ea01cc10d490f841e01640298fff1d1211c47fc4909a46e491c2ee490585b2459a1afc35f0d550b7e10f82de868f1b141a348ffa89a086a47bc177297a4e4a479d5b90dc207dc1ba48f1803656448b848ed902221ca469c31911a5239e258961a91c7006ca8248d38dce1a120a5c1bb029504460718110919b393472e86eb1cb1106e3c787ff018e004420d48c387d610cc20248c183c2446245ec0e901e2395a40cc4b70db22062429c72d0636501a286c6e70a1a144c0ac854c8eb710649ae464b810e02142f145858b0a214c23a45df86d64c0c1b745a5841e4394ae544e58df61c1c03644df88aa510a1e2c62b105e203c243964687730f2cb6642bf88ba18ac23a42bd8db21af4b774081892a48dc8bf883f2cb101fe03f8fed07b23f7a03fc3e52d2901f601e932680f705940a54047892a121c5b640458036023c8da82830e2d010e00d80551375010601f846708764a3a00fce83059a3ee200dc4e50036007c4ba40219d8a427416690448037006c4ca801f874e0f1200dc75b0772006c47b84870c5623fc30e845d00f602042538041078a007c022807f057a00849798897101e20bc23a864b0826167415f95ff04b623cc2c1900c80430ee402083c500860114023807f0102407c788833320f2137c010807d235a177c2d285e280fb01f403f93a68043010402383c5008a407c0218f11066641e426f80030e5601f4010807f0102428445e95ff2b7a46b4213834f2962140245ec75b003e0084023807f0102096c21488f32072160c84f44df808e1d0c85142bf8eb60114023859d0ad6578a15ec75b0772006c47b8487078a01ec04084a70086011478d83352049006e1dc82bd003612144eb401b87720af4505861d078a1adc391863900f60204253804100361d6c06c807f09be33249288897111e57acb218313129a3a741e182bf1d59137e15e83b9018623341dc8a0b00820f141d2914512990af603d80810772129c020801b0eb603640228487057a137c6ac8d5d1d1e030c46982cb079a406a165c617058e0b2c8c1963d10d1137e1dc84df0eb6) (ReplayFast.packedGroup 6 0x4144714a698526188e2b086230c2128ee25b852d09c128a6393849508be193c435915f2cd6218250dc6d10e6d209e22793aa82ab110441340d58056055406a441d88e2549c3c8841c93eb00eca3149c781ee0794ad08426937f040422784a48fdf154cafb478788660fac23894d9083a1fbc3c34973a7924ffa4aac4e7021a4e0a3fbc1bd0fed24b60b4816d1d8d23662a98fa68a57110429548c98aa63c7243fc0f9011d21f602a805706d520fe41f855690b318b43158627156120eea5c82e510311ff651490bc8fcb011c9878b9c808f011c5ad848d16a91dee7cb8fa70c923eb23bcc5ff0bee4f2a3b1cf2b038239f2173c2e724621842399c45f2cb91c8e36496ac8d2712c4b1645bd8d8a0e1438b44ef8fca3a4a276c1a71fa90a761fd80028493190c14e83bf04b24c7cad180a305f1005e2c185bd10b21fec3bd841d002e092219bc08b2599045e13f8285068d002e25c84bb09921aa400584ed022e0cdc2778a2317ea319c5e09237107645fc3f6883f07422d4cb479113046a0ddc4e880b90d2629fc10783ad07ce156417d8495138e321a349c00b022e13bc276833717ea2f0451183a116a61aa4264968f046a274405c8c67246e45fc41f8195183a06dc24282090ab117b61bb92f689df0cdc08b84ed0016131c27783a316ce474c5d644efa592316219bc00b18a2045c196c3a3172d045e005811718ce27841d389651671045e005832d022e2fd44bd896518dd0cb60058c51139e0e9c4b28b2e822f13b400584b709921a6c35492371072226408b805500ae01cc51191d506e24b641e08a1b11b2152c87d8385041e3b9c49683372499045e2769237106a200441b882f2636045c005922b098e12dc26486a9095e13bc56e896516a617b40ce8a7f0a96083c1968c79120e1d8c643432d8f9643840d3832d1dcd06761e0819c8bdb2e9464444ef89da48dc41c889900164b6497992510d6a13bc4b28b5089df279400584c7096e13244ee913724ce069c2a58a3b1682083c483895489db002c25b84af17ae309461b84ed16421adcb11922689db12dc0058c37096e26cc1d189651711045e08b84b700162f5c6128949186d045e00586cd022e313c5f989491911045e36981170016130434d86a90d2613b45fa8c5118ce320c91b8837105e13bc38a859d0b8a321c30b9677183913be3ac85c50e364d641d092c5178113b61d381178016130425b84ed022e309459786cd0da6313c2778c4689db30dc5a986cd0da632242778c82822f12dc260800b12922c145eb86cd0da62fcc2778bec801712dc08b84ed0ef2002c3688af712922c52005c779022e1c8c276800b098e12dc25786930bda1ff458a8af910fa2c9435a92bb0fb2223c59490cf23321ccc593863724220964542487d8c3a241c59486291702125445288a7105e1dac327881d87c615623fec693095e12dc263800b022e13b43bc85ed255a1ad440e887d0ffa2c6c4838b18903b242c4df8a608ffb12bc08b92ad0d6a1a4c25b84c7001613b43bc85ed119221f48a5862f0c6e1cdc1d487fd1676561454347fd920e2a2ca9f8b428bdb2c745958b010bda232443e86b50c5e0b5459e805b16891f663ec8b808ef30e9c08b472389da045c00584c1098e12dc34d84af0d262e7c39187fd120e1d6438a85c3103a0e9c5918b330ef22bea40ec3a7162d1c8e3918bcd183e45945fc4723a576223c86786b50da21c8cb138ac9157a2c8c98d831717151ff65988c2718725b7c5f147798c5e2322277c6bf260217143ac44ed822e002c27684c924cd13b626384b7095e4b2427784ed0d6a17b6956940312922f4a276c4c7259213b2277cc2117be30fc368861d0d6a4bc41da83af14d2562c5c944ed987e2f9c8b28c0c87db579c4fe4117896e002c08b8be117aa0fb427688392d162f221f6c4b7022e2f545f08bef0c524a442308bc8822f1a4c257869b096e1304005811707da13bc9138837107245fc41788a717f620fc2f68b81248a30622f6cc310c2e1254314963489df308c6268c4b0da2185c24a918b114a20bcb31859d0eb21c521f6c693095e1aa434d84b7098248ac0058117098e132427688390f6a489c6118c4d0da2241c620855d0c360fb445288a3114213bc2f68c450c5e21849338c4124562cb43e58317172a4c6c5618621258a43841d483c10312069c4498a6b0a96448410781cf05923f0a2f6c55d0b8a4844907871b15860d4cb2d92c5172913be00584af09da20e4913845d180d13b625b88a709da0fb636892a107d913b64539199186630bc5fd85c507665b121f6d1990da21ccc31b83ed189a31149078ac287db1b4439b87332332217441a882107da491460d43ed875218dc31286a907da487493989f487db0ea4368869b0d5212bc49995e7082613bc0a383ed13ca0e5a1f6c3a926320ebc5514117973e30a461e8be508be17b441c88a725224664314863718ba31849078aca80b71704b1c400b801612bc25b805b0d92130426481171146228445388211002457c3b585ed0a3a155c2aa84ed0ef20fb4603922712e625dc3fe86b10d662fa43ed8b028ffb14748d085a718bd1de6b4596ca87db1b2437485ed0a3a155427484eb086a301c42e83ed083a1ff43ab91f50b163c7a2f6cc3d244e2f9208bd2451812491460386c90e6617bc39b851d0dd24a8c29e883f10fe)) (q (ReplayFast.packedGroup 6 0x3aca214ce8b1c66024c214487f80a621fa681c0df199e014c0474d01a4aa36545584001a0e2417c22184670002535a677cefd1dfe382c77b8cef1df533f602b808e99f7419c21f905a99e733447e78fcd22123f2476d911b19e638a267ac4430f75334e669813699e705a40084c4784e2311a669c7930f321e243c18cd326d933be0b68271087e004266fcee322123b747638e071dd23b840b18cde974b2e5c5d281c50386399a675cfd519d30f848284ce599ca42fc21c90aa99cb110c21a90b499c3162c09b816b1eb1337e1388010868309ec140834099b71e4c3cc87890f0653fc669c4872a612f0e24d849709222f0a668ccd101d203c47204cd19c5203b47e74ccf999e334c6684a51892a12345284bc7978e3a1a669c0ed01ce37fa668ce2f01c23a1a667c0e901e2038c7004ccba0960f6c8294cc59f1a3a2c0e38f408b7b1b6c2de4cbf9f9e3f4c7988cbd888621e25e3c9451fc92f1678283db1e152c9e08684431989274e75d81c11ef51b0e395815b19661b8489246a1a6aa4d4474e46538b4e1b0a328cbc70b622f12325c6530bce1942320d0511faa0f6c82c45c39d3e3f547808f5d01c6070464e45739d3e3f5478081111f2d08e66128385047110a67198eeb17023d021ffc45307de0b942e1842884730ffc25d86a50d361aa43508c25197a274c0a286c50c8e002c65f81812d1e21c432085db0c9615cc11c90fb22d60f3457588c106e9190625b869b0c824abc5938548997f0ffc26389d30c8e32fc96485da997f0ffc6128cbd13a6191c00591ad0c821a6c35481452d1e32fc665857326260d4c2cd4ccb8d4a1a8404f963287ff0c646658c25197a274c0a286c50c8e06cc253968f07fe138422c878524aa4e3c2b494071b9232c42038de699970c646678c25197a332c4e94ccf93a6051432392e307fe333618c968e9997061422c853b0c8e4954a0383e31a99332685290b31d8642f472d83eb17b9330e7d3900303763dea660c3e307be3f7a65fcc85046a274265ec64713a63094387875c991f059c6474cbb853e49041794c3998723c1265bc6470eb932b60728e8698df1c343ae49d385f605141959377196e32ac3bd8cad13a6192478e810f026a1e643c18c6e93a70cac72e89d31e4532b60d98cac853b1b14971829d0d5532de0d38cac996b191c64c4cb38e564f4c39f93c88a57154c2954cada6ee32ac1f190fe995730943238ca7870a1d72652c1f12d65324602b8c9099470514b474c9f8d8a37f49c9414d821a053264ec167223e04da64dc43910f1036693680d899331c443ae4c979f0607047624c9381262e02648c31f006e088cb474c8f82d6057c79d4c8d82c205bc7664c8b845202e44e84c8187c6402a031c05100c531be32482fb1cae1f3c3bd4c4f9c2a38b4623c43f10f130fe32389750eb1129e08284a6984f1aa497b44a7895a129c6134c3987b23c2a382c70502b5309e22a84e093a703ac4e94c2586324bda4b9c09517010d9e0ef86c511a60d9c4b949d3a8ea043c3c0879702691d9677488791e7d1afe35d90ee814b02946fc872b0d7e377c2a98da91bd51afe6d283e1014b02946a3468faa1214ea28bc77f265a162a27fc44b09fe111e0bc853a81930c14a2c40a58e561a843478ddf0a2e37e44e980a500f2021c045808d0862291c2239191081e37440288deb1bea069c0d981b11a5632ac679810f01da05ac3bb826b04ca35846bd91210d7e1d5a052cdf90e561d5c3ac86030a2e274c61285fb0cee17642e2870f0dd2377c350868f1bd6363c6d2844101e609b40b880c902ea05ec0528d1319e6138401d912900e237443f884e70a4d03266c78da504da03cc395872d238a023ca6880f71956334401c8093085a012c3b28dd10f1211c4a6e80c903720aec16383d11b69309639586970d1e040c3ab87590cda1c6c0c0850710c6484402a80591ba247c46f58df51a26160c27389a493a737e40c18c2513a646a46134c258e5614dc3ab49d39bf2145c3518697271e1c4461291c713a6309a612cdf90e2236943518697184a077c6da836d04ea0f646c74c259bf21c443518697184e09d41b845178a2e06cc61291a91871145e0ac860d0bf606cc28b82b4987318342fd82b48a2f06cc34b86a10a2e14442258c490c1a17ec9b989d2984f1cac30185fb0eae1d643868676984b1a8434b81750306144260fc72b0a950ae604a83eb057130763a187568f2311c4a9587910c1130367ed83df1fa1300e162856c97ef013c0258e8097e701440278fbe97db2fb45f9826f04c240d25f9cbed205a09948274bed84c609c4136902e97cf09941388fba97bf3f141318fdc97bb10ec04982b897b74e5c4614bd984e257c25e9c4490b252f3619982a91d1d12fe19084be978f0b5424a848d178d2e967948f87038239ea5cbcb97039606fc0e48e68972f1d7c0de81bb1cd9003e162800e86bf13d41af47f797121fdc0dd8e7297133e2c3fb8e8897035aec0584b4182d21dda59ec6d5164e1514320842c9673071ca444b278e8e079c3a44b239d3e11c48314b218a8a4eb258cc4850aaa210c420880122be59a437848318a3a20c4b454b178e520a3431695992bf52c56246862b08c211d48cd9648959321b4b3b4abd896249d4b454a018ea22802558c6c50ac61b949f6447d8832220cb37847c95171adc8b74a878302) (q (ReplayFast.packedGroup 6 0xd0624091090eca337c2038c4f10f21792171c1ad01fe0d0429582e31d8e3b5c7688ed9043e3b740b18115065e0fc41bf809b27721f82171c40705c502ce12e913b011e0a9c32283cb016517960088f368937389c7d980ed0021125e076849b092e38c4716856b17c5170e3e1956a8b7309a41388fb68b574d8c13d95c72a191666026891c8b270e9c53b452b80ae09d404742e385c60cc43dc42e3807604dc8fa82e310f21d943dd8f2e898f131c783826b1dd9131e13482711de50dce1b98a0487e30fc47638edd1dd23b5c5fb8163088601f450243f181ce03c472f43db9eca09ac7a1436784d209c47a383f11d210d0612e8cfd06810b8e00282398936125c57d40058c8e051411c8001000a0b8c1b38cab0946131c00592e307f6000c20b86c5065614ac8368d951e0241a47ea844102d603c42a98b9f07b64e4c828452b86561ba48368f0120d23f540b5852b23ee04da263c36705c6105c000836719564c0439586470d8a0514251800504720cac8368f011b2641a47ea844102d603c42a98c9d173e06e41ed905111ee0d549bf43db86fa0f6c3289059009e0d8c818441781ee05d420b43678472001432381451956128c1b381a703663c047ae90691c8a3e5c076897286cf32ac002800104720514195836719a241b47ea8f011eba41a42208553021a52fc64e84e3037215248374367995600140008239028a0cac0d6906d1faa3c048348f970aa603c4204941685c7191c25184c719560b8c0d381b3000a000411c8145065641b46ca90691e02364c74f8f971c8a05ac09b8cdb03960d9c82c44c78c8e128c65582e3034e001411c84c70ae73a7c7cb81c71eb9131e65582e3036600140008239028a0cac8348f011d3e391466d8ce088a73f5474f81c11eb910267ea81bb1eb90b8e32384a305c50fc60e0948885c71b14000814505c613843528239000a0cac1f88647194e1b1400081450b720b8e11c800500020514362832b07f6000c17183f1a0da3f546ca906907e2154c2e1906f03da0f8447b905087e341b47ea90690aa615ca18fc55320d50b8e1fd8003098e30fa16cc9ad1d623fb40e08f6c853b191c3f285b31f5a0e4c84e4005984a0a0400081450c8e00140d3810303024d7c189829d00a621fc0ee80d305ba08a44e892e3081200dc18f812a853b191c6128281000a040c189935f00020514362829d09c21a6c0058ca72a910a763238c2505020014081831305764d7c0dc81a703660fec2638003194e0b64362831905390b669af86c50d2e25d49c994f311a6151c103429d8d5632c42b68cd6800b30941408001028a191c655829d00a603e418987db05ba08a416c81b70146274497188270c8e0a0407c831305c60b745ef82e52ae60fec001822900a6028c4e886c50656333419d80050d2e0a941f88462800b1c543558d4d196233e46fe8ce5117a00140b385aa85b30b7402981450f0a0ab464582d925c50a7632384a3195630941408001028a191c18c829d08a63f8497c93010bc9114e14e83191a0e32ac6128001028a1b1419586470576164c5f382810d8a131c68484530d561bfc55885e28b2735346588cf902ce335c6698de6853b341c6558c25050200040a286c50c8e309c0db829d09c212e425b800b10e20c4c7f0823500e627440ca84270a92332214ecc25184e0c646838cab028a1b141fd84c7000608fc1729267053a0d749c98359193e379c2cc85b2853b339402e814524ce333c214829d06ae0f5c7588f6d1e1e324c727429d80020514195829d0c0637c467c8dfd0b2633fc2d5c5ab0ca1309e18c8ca297cf1384438800a97bf114c17292ec923b012c734478585525a3a3bac26b04ca403216cc6a70d465a0416c465381da038475d4651807651822dccc2709c116ce32386510ca62e7a203c16902ce057c799434197ce2f7a000d377000102d60a292670eb9024671d8e0b1c8638fc6238e188003130411c8647184a326405a8d01016a191c6128c990122069c0d984cd047205141958f011c8a1dec08781350f321e0c3fa800120d102d63238c25193202440d381b3030613342608145020646a41a08313141606e489792c90f0a339420394891daa384c05a8f1c880f0c64b4786470682040c18983c9080e0d747bd8f2d1eda0e4c3f2440787920c6415d81b91a1e15b42d981dd06b227a420345b386ea0b7473a440799ae0cfa15ccefd20ce416c8258c471ead02d678a82b91e3102460a282390c8e13349648c250f0a32640488f0106563f540b3813723ea00ec26086c5016a36546c98407063254a2203d07120d233d481840b59faa03c483440918c8e13349648c250f0a326426081450d8a0d0468381b70632499cb478407117a02447098cf919ee3c8c78e8f1515624e4c22185ab1d9e058400840918c8e326445e86c50656059c09b87990f0616cc02a812106ba343c05880b501221dd44e693928b67059c3238c99117a1e142d98de7214642fc72b8f7b156210fc2d593b48b670cac09b87990f06191c64c891d0f0a342c2218d1308963f847fe85ab00c621e47bb45ab8b7216cc2d58c6a9a27191c64c818510fe14ec3738d12880f44247198eeb1a9a3fcc6a59003201603b49c984071e8216cc43c4d139a0a343e6588caf067d343672b8c7d1d75342e72e9491214d341e0a282a919993416a4880b10126) (ReplayFast.packedGroup 6 0xfc41b6969d0c0a1aa41fc89f9000a06740ca8593016602441f2c3e507ba41ca048c0911dfa41842cc8f948167101c059910917e63f647c48fcf1f8238bc0b48a1e85830b042b644c7898e0cc41978ef08b870d7c8e483a3216d134e42f8b87175656d45bb42038c8e080c3ae435f976a56b4636426b87f6000c26981790e561cfc1af8cb2840700440bc86bd0a5e1be4266826b2d3a180436184d100aa14dc2978a27085a5a7430086050d7a1cac10184c10d560fe44fc8195036d05767cc8ed31f1e05747d245bb96262d1c59681d9163d080e04d81ad040516e600285938ad6124a135c70d099a14bc35e801102f200143238cb327a6032c09d8121094651a42c98d5b1a86349c6768de11b9609ac034859980a2162a2c9d3d302422f0c24991271a360d8c60991df19e2162e0b38ce6802b51bc24980151a8515ae1d08046898f405c19a8f04895b09f41c74373805a0dca24dc4592319101e01d803f007238321edc34f0d56182c1ed43f1880e0fc224cc1c303823ab224bca5114a9124e3238b09091a2bd2213cfe507a63f62203c0ef19a10fc666880f301d638ba019c02f00650f6e17a916881932e940644373806206821a0cf0b29123da2095c6e10bbd036609589cc813703d404d80d926cd0c06a0c912085c714ac1b542719ce225147b4426d81de1a8211cc0f101c639845e68ea481931d7c5cb8e77039a3c92059c3731dc5019603286a080fb06ec0e18f9e80e3043ca5a406581e632b2008c6470eba001435e870d0e220194266807d0472191c29b807101660044064423984de099c136834080231c443868647002209c421d843f05c64e7c07d83e51c963d9411c8ea885c70f9484242b9aa1a00d4213427184e20f947af42718c8e0ae49cf80fb07ca391c751823983820bfc2b640118c8e08e400884a307ca3d943248f608023191c251887902c209c400883e509a23c12138c3e51c92192472542398c8e09c41718f5f1ee605b43248f6f273e03ec737804b04710b8e323804d02c20ae49cf80fb04720f9475142b987ca41e4324907a84e30f9472340c98c8e133438680c909464422064c70d0e2201c4266807d0c8e14dc0598065223609c415c80c91e663cfc3248f39273e03ec2cc8e690472134449640c9a236191c17181630192128c7ec42e390f20134323801105c64e7c07d823909a2397a171c4d11dc50ae63238e310c92128c71742718c8e3fc432484a31fdd08e6049803923dd02ce06f80ef01e603ac2558e2e80fb134403e4091847233ea03ec4cd00e2019438885370e1a1af4002864704e2024477b90491ea2413c203858b087e01343cc887900fa09a480840918c8e019403884cd000a1af43868711016614dc138809109460ae2138c0df095a3342048c48104723344679809119de05b413840b384d202ca138c87900223d52038c1b500e109a6a0d8bec847310ec221905c816709a4138901280e3019438885370e1a191c26680b300e208e417193a91e090b8e32383e527523bf211cc64707c208e407782e30c8e4ea2171d0791ec2421421f826f10f108e69d4904a80e302cc26680650e2214dc386864700e24ea477140718c8e08e488d864706024ea403842399f9e43e425640b3899a019437c87110e1a1af400280b3019208e4078840705c619247b2907b009a043421d877704ce0d065f6941b20310b8e078872b1ea241241718d83009a043421d84c10eee1aac12e82272a1902ce1f08481000a446c8848373068203cc05943739db619247744367821a4f021a0c4810eca192465f42e39ea24044827804d164d08e677b86491e0d03267e486491fb902ce65f833104710196002864700ca02cc17184d101921af438685370df20ccc388834127563d84782908520f2405c3078e4886831af429b83330a5e4a649d5907d1ec23c1484290171c9210e413593b481931af438685370df214e4199871101fe14ac1a0857d06ce06a426f8f991ec2421483c9017037615ac1b980c92c090dce2c98a3486cf15f407f852b27523d84782908520f2405c19a87750ad610fca41887886831354a118f611e0a40cc50b901686671cac26684c10b550b8e1f080b2846710fc9a0956a82bb09a4199955b0f321f0411993370ad640e2059c0650df21c4438686bd0e56146400284d10982133426f85ab0afa3b8c7ec90011f6a3fbc199856b15fa2cc459f92db164901c688488791e71019629c86f90e2214dc297870d0d7a1ba4395800509a2130426685ab00ca02cc038825d098e21fc1b383db0b160b8c1358e8d02ba38d2171cea91c9605760e08cda80e303c49a6815d068210ec0388ec91c36101c0084071887603c40b0801100e10576078934d0afa00140b6815d087600440388e051c2e3884199856b12361942038c04d10f21dcc0388e111c121f743f5856b0b761014461858107d210ac707415d8afa0b8c249849908862f940ae8be285c705b4078800505c63b2c70e8f45066619449dd8495122d0b8e0b680f110f20b8c77740b3800a1cac26084cd0b56134432381ad01fe02cc07f852b01e24d341f0834108760dcc7648f4b1e4e101c0278ce686e701340b088790ee63c1c77685c31de90d06781907b197a3d7a064c0c910fd0b8e197837280cb15f4240910905c601942dc8fdd04d63eba032c48122120d0403284970935)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x443238333084d0fc6b7283f08137126c2ed84cf258d0196323806500e204049cf40658002004403886d50136164c03284d30e261022032c071035a164c008800100e21b5404d8065255e048c08886472dca297c3a683f924aa0e9c20345ab8d2a0dc22c9c11100e203f4a80433781ce03cc74f426b8e260fe2038c5930022191c19b8070847349dc929916680e3164c32383330222004411c807110e22132038c11104d608e42c9801100024abc32382f7276216ac1f2874d00e116ae438928684730444008800104721b843a3860102b7133c0ad42398022000495785930c8e4ec411c43f194be29749418a5a8473004413580010222134c11c90bc84d7164c08892d281db03ac076906880e30fc4135830500e21dea2d1c16702c23b3a2ccc7f71f55164e00080110b26044492c9271255e048c2668647094633222c9c1b70002004492b81110c0e17dc29c91a90569044600080112759000608881ab000115f6a2e90cc8ad721c412d452b9eba070c82c44d384d6325c22986490559130e07180e91c05129e7ae8497a9123c02000c64709460002204ccc108a50ab64e990028003152408881ad022207c420481970002333c008811129aa164c75d8e5701260ab2204c11103b61522203c77b04d6505c182429d853a41c21ccc6910d4e1a944ed429da062160c831426d8c924272032c26d00c9094e834903f210e3dec1298eba801f0394007425381ca094a088c29d0c8e004419b8111053a0bdca808001016600441fc4111853a191c19984cd00020e641e680110c8e46b49d8811087330a7400080110c8e0ccc2668183271e079ca8992970732125a14ec5490a6e191c268829d036e4ea429c86d5099e00040089549008a00442048493079a004420483990ad50a762a48647099e134426084a7036614dc36a84cd002208640f081e503ce2cf4aa48399053a3dec85190ab1cae3c7420384330ca621e412e8312853b00042c94111816600441cc941902220a7485f4497a8320a742e190be884f08e4204404581fe44ec03b80448813400c1f19068880f42541ea906887f3330467543e584d61dec0dd8cc3054e19247c143d987363e347a081c91fd90e6e1cd8fa103863cb21cdc1bf25290d8603c80750a750cde438811a860b0c14780433388aa0cdc29d43059e46192478e4301837a3ac2171ccc505c639fc0e08f2c85c706f40dd8e74855b3dec78e8b811cad0a9e2048f96850f1ad4921426ba1fe3f52129c163001d04462d9811081b31a9c35280d88473294424b848714b1089e11189b482b705e40ad4203811a4eba059c1850165075e16182c71d010446088842683ab0a9c156861082b71cac0ad86e1279106764ba944c82bb17f496b412b8d6621dc0eb4123889610b208dd3211fc214ea06ec003177e32e46a18d410f0e3252062c6f30cfe1bd2053c0a701b900463238c99002214bc65b40ada9de53b40d040118022060c08d80ad0e56001426784c1099a06cca0c9495196e1be410d91a90d56021411782ae815b00440c180c50a8a046c0569297190a56f41298a0e815b00440c180c50e821d0c0f281db043206e405680050c8e45143ae8537095604ac09181af05c605742c9834118720f64a448f6082bb164c77e8f951d3a2ce47ab412b83ca4bec149852b28e1048e095836b04ea09cc157410b8bfa5792062ccb70022031437c80ad079a1d3c2fb860702160ad2062ccb70df249b400885370a5e1c3410c81830a32191c17d852b062656f413d80c5228a49b4002859310b256dc327886b0ed221b48a08123074e0e8426941238b76298448991c88217069404d8206815b02b400881830e560014323875d0a5e525c38240ad802207840ef8a2703ba075402a872b196e1af429785370df25a7430386050c0210b426084cd03661aac1fc80ad13f102cea25853a802332d4008409182f2512c0ac853a802b00dc4e883f880230014008809109f6005408586bd02f2046ca6a873d099a1d0c18080b3066600141cd817902361af4a86864726de164c1344015802205e404884fb0236005208fd5fd0c9d046e3869512802b134400a411187c20f5c83940158022024439e84fb099a1d0c65b85490a6e1af427d817900aa1cac0ce8015085a1304ade8361098500560fb817900aa1cac32395ff0222005404784a30176042200ac0050c8e0a1c9b7836109820054355411183ee53540bc80550a32044404780ff036d044617d81b90afa0014323827526de56dc08d830510b2164c327815d10e61dac2aa8bc502ce043ca718111023e52d43cd8e8f1d723a547528e010472168a08dc64726de09d49a685b91f6a3a1c7718fe51fde3e247fa8fc1012e043c1f5821f059a1d9a085c1792a2614ec04684510602035401893d301650356a8686c1048102ce11386e106d9024600881790c8e024463780d5027602cc9e940d58c8e02cc00282030c8e0044048826b060256f439f81790e564f4c018810b0976048c1f295b90eba1af429b87052a1a16ac91e8c131ad2021406a84a302350f961e68090823751a408d8cf11682368a059c52f0eb902463238203144e02cc268809084d34fec1f28cca81671c3424d4091944e080c008817900aa1cac0028647099a0c043ae86bd0a5e14dc37c969d06661814300842d04d20db435483f913f202e438286470946) (ReplayFast.packedGroup 6 0x158c42785c2912715f41c2889298d72bcc4fd489398ca317c389871126c617e4353889300060fec2b08cf71aca213c8e48335167d317e6328c5f0e225c0a62fcc5f1a95304e0b3816119b12ebe0b3816d19c5162e6a58cf70b1634ba025c04b175e304a632c0b70a5306d4294457d836a15f262fc3e31b25313e0348d4301e634d21edc35307b5012e028804b198d311e34c869f00ae2ebc1ac839884ff09fc1a14c3fa1964f7c1b586e52c39111e30085f9088d30e603c807718c909e613c83708a071b9c3dc85032195309eaba93972201127e238849e972f42542a990988cc71abc5cb44fb8cae198a223c4fb088d0d961e883652695303632a865f013d244e48981c5037e39fa52cd369055e05748a18240814f029c30844478d42111a1b7ca5906dd2fde082910491b323647d44bf38892049a5e6d28d17992816a6a8a0497db4fa4a0a4be78cf219ec31d85e097c71b9c1b84bdf8d924fc437843ffa9720ffc40c4bcd9fee3bac7458f412526106c7fd406384ca018a5e2c4c313a638ca3c8c79120d12f0e2dd905920620b3474f49ad935a39623c8d0631d3e417c3c88f968bff17fc90049db8b1a27c2371d15f23ad109e2138c8f13b6059476345b38dc616ca587d4b922462062249c493161d2efe2428ade976b089c1ba4ba580ee01d41c7887c90531254414411f823e1562564d1410bd22b22534c6a9095e10643698821228229a241fd2a3107d2e5e2d3964922a6126a2c4d1a10b1222042f4967e97135b4c8d04b818d7a4a7a5a0c59d082657fc42f4b3d90be1efcb644b39890a5982598cb310aad127e21a849e9663200462f49ff8c3e27fa254c4b109512c9e01a842a963b1abc35b8b1c941318c420c880f10aa11fc5048c3a85131c9c3188288964b1af44e893f88c83157c320438b8d8a0e2a584c35f18e5173612885cd2b552bee35786ec87170e2c38c4a258d921b445c242898832157c25891d72dc2296c41b80bd0512215451282f895eb1aec38a412b862e04aa2f2c6430bc90fce1f9846295b71b04b1c4a69abea30ea52ec69d0e31296e23091392d152966ad38374878b185c1e243f188320fc2528c1fb269528d631d86e50b8e5584224953a944b090c61d4a1f85f64bea502c5df04b644c418c837492bf18fc18495968e131c24606439f873e1a9c4af47e18d3a1c5a136c26d20b101f63f0807d1fd12796070914c93b7109c6478ee493a7130c0708e8a802f099400b439f8d7a4fe419089e5073d0fbe1f794e0939b1dec1d183a7146126d600382af067a0e3a4b7c96f123a072473948d991b23e324d6ce330aa6395a3feca6905264e422e9c7fd201117462e985d1011d25ce21189d68f9f025404b8e028cd31f3c7d5465da46219a432e95428f9f1f3c837496f839624723e7ce5b1e4242244ca93230f9d251608290fa925b1af452347e180fa1f8248eceaf1f3e071c7b545ab8db616ac38c491b8632444a384c3e307c241320ddc1bb037e5b720ddcf9f038a39f203ec1bb00fa3caa37fc7090dfe1aaa48bd3692ac104ce0b5813292273e3474581cb1fd922f637d870702ee53ea42cc3e307ae4162426c6710eb120ce1f1906e837706fc0dd8f6a904f3abc7b581c11fd11fde2d8896e8fd70cd4ae947e19f16072479e46a38d2e1a8c1b747dd89621184a0047038e061bdc35547bb84b20daa3dcc6c527d91e6e19183708f0f1abc8d142f38bfe0bca3c2c6c927b21bba3bfc6b10ddd12a631484a90a851dee526838d874228e21c5c38d07151dd650887148ecf0a5401b4765a726252a3b1c76307aa0f4c7e44763a08e0f7c7e5475fa2c2500a3a7c4611066594a3a3d23710722fea39fcb77090a2d92302ce89039a3cf22fec5fd0c0a19e2116c6010bf208b43394705830a464a37acf771f06160c7a746f3a16643142c190428d870b94b0791228217042c159829900291a8622c84550ced19fe22c84550cf50c36001843f0866374a185c30b061a023a187c30f0622023a324c3af07662892320c7250d9e4a2c8cc460f8c7e179606892fa87170e2c04745db8aae1dac5fd45c395e6279a170c18323510b5e16b82e10c2116ee90a82c3058e3a6220ec435083916e62dc85bb0392072c73a45bb9cfe073479645b99d623db40e38fa08b6727dca6944d389a61d8c5c445a5acea29f220dc77f08361e920a5c11502961e848f094768b3304540a54593ad5e40222c2c3b50b49049635481248037078c00d44d383121fda0a5c1610295126e30a967683d307a4b5a414d82be0532232c7132a29109e0b38c8c8813097c9c3440782ea438a113c273044d093e31f824e87e318c42c241c3ac4a119473581c31d0509b6136909484630ec411843e5857615b2199c1eb00ff01fc320415ba17a4e04837411ba1060f847ff411181e2038c75b409ba2a2193a032d0091f5606ec7c0400189a20002022c105273d000600888710c8e019408d864700220004957804500ca026c2518adb0222056a11ccb7700e30e845894065808a05e400880010e561b54977925727a61804a9a404580e201940d685930222004400082390b32011408880650c8e128c008800104724abc091851907e10116008800100e21b5492c80650c8e4c847f086bd008901962c980710c8e01942038333002200049578647035a0f9404dc4cd0135101e03285930222)) (q (ReplayFast.packedGroup 6 0x3b0c85e90a517ba27ae0d68e5a93d30a5caa8819b0c42196c3ab85610e2e00d423149d394aa299c536958d14e524ae4958e72934706ac86a48c991923c7a194c6531b010666194819921c12686322874892f30e4c51549758726045404a80e181c2002458887b08b5b48643504415882a16b499e496f80aa48a24aac47b101e5ae2278c4f10001241648296189227185cae0490b82b2242c34849058dd2151427181b902b21a443ab8d1706562412485cd17120b2ff40a28cf88edf07b49ed445b88b6242c4828bd517962f5c52983b5074630ac3b795dd16ad241622d8bd71216294c4828aa7260a22848af891316ae2f54ac48bcb03124562485c9052b16255222dc955120a242c5ea863d14e256243108bcb179e06242b092bb08b64b42485cbd5074e242c57b495597aa0e8c5ab491387462f52485c00517a1241657b83a717a9029e95c80a691ef1b6435e88d3896e111a33ac63b1bae44fc33a48c18b4e268a45ec6150cf91d9e2dd905883af0a643b3401f83ae007a1b3c165021a4e121a4c367069116beae98f2080cb16bc03248939f622d2497f488d88322af216bc2d70cf12216310856090df0e8c1d38aec8c67157c31985f490cb3064427c2ff15691f1e25b95f88b5f4a1c2c943f18da60fc2176c2970b5d0b9e92482ed05cd140e07d925a8007000c28144fb800613ea3dcc00318191d960018bec814f000c053471780062c9237fc0030dfd1976001865c8e07000c45e46ab80061c0a0eac00303a91a9e00187b88d4b000ca0842d780060b5a350c00329f50676001819c8d3f000c65d42e780060b9a34cc00311ed1a4600188d289cb000c27242a580060a92342c0032725184600189048c1f000c46040a9800602a2305c00323011806001888c8bf3000cac145e5800655a2201c003080517360018978813f000c04f406d800601b219fc003067d170e00194f28b5f000ca074505800614122c7c0030d09162e00193088afb000c4ba456780064fe2123c003048d15960019216823b000c08e456380064492280c0030a0113e600184f88ac3000c88345298006443223ec0030c21111e00186aa883f000c5db440187d6107a1f2c63f2ce10f6ea18968a86d316dc1b4437d8d960df42d786ee86cf1cdc982931d06cd0d261a487368287050c0c34399817a4bea114cc9104510dfe001876486cf1b4455c43498d921b4453141bb869206ec7c581cb1d110d260dd8fe8868f000ca7c43438d2a2972186c3a912250c1e0c4896e85bf0c1c2f24281815e274a13bc0e114e908b6184860e80d3058c03441258d360492050c0a12b5d055e32185cc825318c423e411384ee0f6a06ec6171451036631f886e8197059463140b78da65672034c26306fd012e21b8954802f10e400b401babe61002001c0030036012c34c86a700d21d0c8ea40698226000c3ab804b80e601e425281131872016402b85610096001478b85c2809701e4089822d1872016402b856318d5006e0898c3900b2015434c86a50ac2158c624836113d626ac4d089a50b4237ca001c52900d2000c02581a7068e4d7c623801b290a27a2034c60b0bf20ad4025c1b30007012c1a1834702ae0d0c0258567036e37dc2b281130d32158c140812906921d5cb1480b710ca0d540f781850622282c06e8c13000633c46e78d1106ce000c6ee84671951012e35381ad0686159c15485652d1e044c30585632e1a036405b80cb00960c341cc8309110a1c1450c80691a3233746988d3905be34ca034d46f00d22ebc328946c8733055c1a4c1130eba37da1a1c60b0bf20ad4b818343022618042fc81ad246609f405c80bb01b202dc02186a10eb90d0e6fb8157888e055c0d881a703660d0a0abc349088e055c5dd811302510d262be844702ae041c05b415782ae06cc0d88447034e0d0e1cc935f068d055e0ab8a130226111c1a183e5183a1c5a1a1c1130d4e15842b1834928fa0d0c97b9362868737bc35383432c41055e2238a130afa044c0ab83e5183a1d7414086990ac6159c2c582a9036e55e450280b68b17044c353968f0e0a02da1f2c1130c0215842fc85630ace19cc6a58dfb16121f1c6f783e5074650bc4328af310bd055e089834902ae044c00183fb0d4a4b8ca25456582260d2405b4107820e11544f64447888e182c2fc81b50569111e34880b702261594223858f017231b22b2c56502261d722b2d7030aca17e43008675016e50bc1868b0b2466163c05d80b9035a4e7ca3c8c4f1ad2162a2b2c0b7022615842b1845929ca5c0a1f2c3d71b71044e2b2884f02261c44a4e411387ca044ca75856487cb1a9c089869f036606c44498565109e01cc0298077022618042fc871326be19cc0dc8313195e0f9466a484f8226159435381b103661a7c4278893a2265252427c1130a6e218a34fc1130d2306cc2c745658d22044c00183fb0d4a291a1ccc6990d3e07940f083988227224ca4e8113028a525408985670aca04ec05c8036868f50d4866411398ca044c00183fb1126317ca5c85370a7250d4a3786a7068e1584187875900022ca45a68b3b1636474c57f47179b2e34ec1e98d388227224c35392f718ca134462f93631126213ca37890d1232242c62f86990d22224c38b8113090a3792636c1ad01b1213e632853918be1a6434888930e2e319422c830f2689170e00183fb0ac2) (ReplayFast.packedGroup 6 0x1fc78080a300ce061c28b8f5c80cf0064033407f80fe06ac7cb407f828a06d47228859003205b4051820907f20d547ae811500fe0e44004934f0f5d01fe00c89cc80f741bc00c854880cf138c2a4401980323a7c83781fb00f5006600c8fd500ce3e5c03d81eb1eba038c0d581ad1e02324c722407b803221647ea406780f60514033407b803201ec03f8189017a07fc04483cd0a8d022600c807b00ce02246ca83f902fa0e3c1a688f680ff01ec0338d9509ba13241a3407b80f6062405e801920b201fc0fe406780f6025c0dc8f01021e019c7ae80c70f261eac837818d03f2566a033cf0100323f5403385a90f41019e00c8fd50372019a063c01904ba3f5203dc0191faa01ec1d4885880f706e400c8fd5131a1e343d180671eba41641aa8ce880cf05849ab401982d23d7483781db03ca079c7cb8e9f20b2025c00c878b0f5a25e200cc1b902d23d7483781e503b63e5c0f39059003201ec818806720da060c74f82cd05de138c04b8089295a262406680df066e3914505906920c6115425588490832546c90888f480cf3a7c16684e302ca139c9ab90630f4e1e943e6878f295a019c19b824b20d21604a8c407ba0de01ec438801909c6151a03dc05720de079c82c81e51d3e076c7cb808900f641b4078825b0b02087c22a84510896031a078c07b20da015c00c84e302d23d7483781db1f2e04540f28e9f009a02240dc8035043a088c80a803d04ae2e6c8318a0f012e1154228906920be54ac1f58760818f418c834905f07d6107203dd06f03b63e5c0b48f5d022a06e40b2807b0f4a052203dc01909c605a47ae84e720c601ec838906f03ce079404480c7089241a419b94c1202a088c07840c783ce031c078c9b10a8d031e01a8257085501ee22689db0b1a2c9a00cd06f03b63e5c0dc81691eba0454078906d00f61e8400c906902aa079474f87a50f1e025c19b80c7090a078a10fc089141d00660dc81691eba41bc0ed8f97022a03c4836807b0f4a1ffc3c787a123ea079474f8097009a0224a74843108ae113c224905f20c600fc1f584010032160414e821d04b60aec4c483e91c8903c683781db1f2e079c82c81e51d3e02240dc8183043e03c4082808f19fa40c417782cd11d20a8c1c9893081e306e483781db03ca087c04480f100b2283a078d06f03ca41a419b81691eba076c74f81b920c61e4407884350836118a10fc45508a2112c3c8408981120ccc7ae40898112087c7cb433381123e5c0dc83330346125a0f1d1e123ea1eb41f48e452a623a7c0f1834487d306bc9c68f0084bb538c7804089866602240dc816907d23d7412e8e9f03c623fc3d091f50f5a0d1472281af132a3c021a2d05902d23d7404a897884bb02240b48f5d02c60fa412e8085011a06e421c8e4511fe27943d087a523c20d142529531090641a221cc1691eba06e40d78f010662574a119c20904650cce044823386ee0fe210fc08906ee05a419940f1964607948374089a0a210ec7ea821f087241a4142823304fa4054042808d0112141c818825d01e2059c0da8f0081e303c401e804f0ee21ef40da947f1e0110e610f808d024d08ce8388443087e41a44df905e843f414421d8fd5050a41c4722821f20de07e40f98f5d1f2e08cc222843f087213da119c25d010a0234a2284a520d1087e21d8fd51c8a09f480a8085011a02242839031043e09740dc905908a63a7c1198f5d03ee41ba119c1b904ba021404680890a0e0a1413e90152062087c21d8fd51c8a41642298e9f01d241c40b0823320da53043d293571f2e07c4837423382c2051c72280e9050a41c4042808d0112141c818827d04ba129c80a803d009e1354119905e88c71354780445381d240c404994df0f1a1f249e7443b82d23d7413e9015037210ec3f58f00887706bc00343e982d23d7408a810d07d23e5a1e9d3830b4210020b4c169034e3e5a0b4c41707a619bc74f80fd1c8a05a43c08c7082d306c478083d306aa41440b4955487a7105c74f83d303c241ba1e9d05903623c040ba821b01be03f47228093034e3e5c08781cb07260f4c0c690510f620d643c794df20610fbe157936902ba1ff203fc2cd20620d6403f42a79f2e39141f787972ba22654195833520a2273480a827d27860a9a1f7c78128e903b6076947487d3068c78042a786562962051c20907d20a9c0d581b904120fa415384531eba41bcab390690876028c231804d1e020434b4283e91eba3c04086820f09f6391426b820908a641bc153956720d206e405184630a56194c838957d0f321e749ca87f108ce417c29483ef099a418c292906c8a53405412f85288ca70994294c353206113ee1f48209277a114a21dc441086a10ec27bd06d20c6417c27b94b287d308241f444d784120fe2231c0df01ad05b66ca816f02da05840b3906d20a23d74780959306ba0d4426b84f5088d0fa61fc818786aa21620a9c6531a1a194c6824065852e43540cb95510a9a43540cb831113d2019404591a902a61af436d85370ee9054ea25917a80cb435414b9551032e268c4f490df061255740cd81890622188432381990e5a0c3c25283e909f614a431d81ad034e002c0a9842d00ca13348528ec3217a5b948f18e5a80cb174c03281770e3a44d45cf4065830e170c360806513a5054e0a986e70a6214421f4c1972aba066c23195af07d2))) (q (q (ReplayFast.packedGroup 6 0x1fe1808011136e012c3a88aea8097231403a80730436243a008c30100b2014c19b804b215a0044b3c805900aa0ccc4d4404b86020cdc197805300b201544958461190a015c28c81650a1e26bc45789a50abe012c4d4875113561abc29086cb0d16116c8e584851082220481e90a90ab20a9c088807f0ddd012e02c805300aa146428789af060232144d2892b091a198c85489ab054e012c14e8e630e1e06c408d4337865e014c02c80551256138c19b848d000224bc8544337865e321419b89fb121225b219bcc8500b2014c3a89679215a14744fe890912e10cbe642805913be2754a96899f083242a44b1924f090e0cbc5cf43338dbe534a197c75113b10c06180832f066e0ccc3af805300b2015449584b113c2475c41b8839100e226495d897b0c3a493c242967b2c7e20b48544333865e0cdc180833313c226cc4b785192c7e25ea199c32f066e0c04199916508b50cde1808337066626ba19bcc7514450cbe1978333929a1d5a197c9b70602014c02c8055139e266c4b0892b248a121445390a90ed6139c86d4301930201644568997133201240128023004e0154180864712fe0cbc4be894d0b6625bca6989931316146436386af23324a9c451914b16621552197d4032dd61ad435b8993130a259c4864301932e26644c88753000a2534486897d0d6e1f62153c05700a6160c74b847120790a7602c805321623b0423890ba8503016402b863b268d031e323807300ee0aec17f80c684e318548e5882910d60f8c12ec62b2ccd096e27a8764843b030c10e424b874e0e8c0a48b63170a25445c9924d0d6a1f6c5d44223952a2a5c9278a90843f253c926886f0d6a1f6c5d3421d96be23b40de41e3a4962e3a0dec62b08ba121c23d41878c6a030c4aa416d98b2222a0b4cc5916a505565308b02829b170c38c412382464e6438a4149829a2bbc8a38b0102aa05245a7415596a20534b018aee829305345778b2b229605220a9c837114a23ec29e414d87462d3a0a4ca37260a46645468249168904f65e3849904e104365cb8fec81df12542c240ed9fda0c047d040cd81fa086a051cfcb1d3606f47c9406f86a21442034c52f00010196539806507462912032c06500d229ba032c06f21aa231c14b8065035a5722044c45f095101be46389ba80d329cc00283a7146500fe2828514807b00f474581b3007a3a2c0d880591d6a015c74c80551cea009c7328a171d2601a401f813d1d8a160cae2891f074e280a01fc02900f2104473280551cea015c74c8a171d2600fc755833b25f101a602a8e7500ae3a6450b803d1d1601a4195806e80d3015473a80571d32285c74980691e2d01be02c8eb51d6610cc02a8e7502be380c01f899d0f261e643ce87fb0f061fd43f8815329d63afc2738c270a4e10042b788c280d33acc02a8e7502be043402c8eb50ad201865ed8130807b016475a80571d3201a401e8e931e2e15a40768e030986018473280891d660fac051826504c201bc762801908ce142c75d40a380b23ad4759843300aa4ed473a408980ae3a642bb8ec504ca0222030cf170ad2015473a816100c2136c759406180b23ad4066803900ba230c3e287f30ee21e0403080a281db00f474982a901970f8c00c408980b23ad402a8e750aee326c762403d807a3acc02b8e9900aa39d450b84db1cc900f602b8e9904be00f402a8e7502c2016475a805d0866022470184c30ee2285c8f08e6528ee028e0d58e7e811302240da8e648113015c74c8055142e39d2034c0571d32015473a81451cca01a426180ef00320aa450b8e9280d30cac02a8e75028a39944ce87990f0647d401d8161007e3aac02c8eb500ae3a64014805d00c63b140348e930676028c3b894e100ae3a6413080190552380c04481528147016475a807500ee335c21984371d663afc2bb84f3048d01a619580551cea0514732899d0f321f0402b93371d3100fe02a8e75007e01a406580a31cc9033621984371d66135475f40cb828a01a401f805500b2244437384b709a2144a034c32f1d2601a4154806b87be0062034c06906623992034ce030072015c02a8e9904c6016475a8e7509a206c40d58ebf0502032c73f403f819a01a419580551cea016475a84e71d7e138c1bb802706c21ba436d9209007e3acc26a813d09dd01a606680551cea016475a84e71d7e138c03a80791d7614ec02c8eb500aa015c1bb836b1cea3b0c74c826302c61ba436d806906e21f8c18c88ab00d500fe75d805500ae0ddc1b58e7500b23ad47618e9904c6058c01f80ed00d21f8c035c06b1d1603c60f3892281db016475a80551cea139c75f837700ae0dc419083a11261033602a8e7500b23ad42738ebf00e6212a063c3130031028e997814c81130984285801880ff098c42d407b89ba06da00cc07f0032019c7ea808902d201ec2b980f702f6086a044cf0100ce3f540b4807b00fe15cc7ae8f9703924164299905118ee1e4c3cf814d09c6019c7ea81691eba01ec03f8f9720de15cc07b80192a06086c836808b2ae2271c831407f80ce13b203dc07f09c601ea03fc0891e02019c7ea807f20da05a41b38f5c8113019c0d88fd480ff019c7ea818300324f8c0338fd5036639140d38f9703623c0403f9051132a1e643c180ec80ff019c7ea81b3034e05a47ae801903623c040af90fb01be0a9a033c4d720de) (ReplayFast.packedGroup 6 0x12403b80790076057c4ce87991036018c8c7849d213a098412f8b710c3a006425087870cae01fc4ff89b88037012c008909500b2423c21a8053007a039c02b903700aa3db40b880c10c8e012400d93f303523c3c01d815f0382127424f881704c2097c8f08019203a54c41548e4e83832dc44de8a8b122906a60258011212a0164847843500a600f402a8f6d0182191c0d4825309b6422a0d4c0e7093a205440b878923c24d4ca988fa10352393a00dc02900f23c5c80e801b0822422a00dc057206e097c02c908f086a014c01e80e700aa3db41f581c11e1e094c00d849c84a7119c0da8e4e838310d4073887882e3265c060c04b02e21de4175860b0022014c01e8059018a058c0e680c111aa2564b0883af144505c602c80110096014c01e80c501b20b34060890082c7014c01e805900aa058a060c04b002201640298055007a031406081cd02c75ac47bb40c182c60364029803d00b2031416680c1116e21c40b840c1ac22014c060416381b2014c01e8059018a0b34aa6816302e301d4039807700f2235c45b82eb0ef2182c1d788ba82c70364029803d00b20314166895f07460a8c47040c5a12a11c4847404b818a265c02580c514460044b08825311a90316025801100a600f403a807300ee01e40b18171018a26620b8c163002205c41d181c084a701d403981d9843602b20e0c95f00a600f443a96a882e300441d188751269058e008961100960f041d1895a81b3014c01e805900ae40ec238903e818b235c061895f1205030602c85472dc902b60298059252600f402a82ad038211c47bb407f938625c48a591990e6e1b1c1f6404b815a0044029803d075201dc03c80d9108e22944508855009601fc06080c513de0a042f08171140503163ca8011075201dc03c80c502c60a042f041638c6a1c94029803d00b2015c672859708da279c2ae86190a12058c855903f08e621841648b3511e9058e029803d00b2015c024805501ce11c42378f77207621840b182c925d5031642a801100a600f402c80570092015403b80790b02105493485e10dea058c0b888b1018a076485580e717b21dcc3c087c30022014c01e80592156039c02b903b0cf610244f182a918fa394a0ecc4710b0640fa062c0c5267905c62d096d1018b11c485f40c1802202b402580c100ff0ea442388a90fda22843b488a3100218d40628a1500fe014c01e83a900b2015c02a807700f216042f0867b0dea0bec1d183e712a207041e088d0818b014c01e83a900b2015c02a86c9018a1abc3c2859d0cf6165c17d83e7074605c493f86f5128e07041e088ca82e34aec4f340c580b2015c4f7877f24fe16742cb8a0280970ea442388a3100202b4008804b142a094c0ec86b312520164029803d02e228549f98a0307520d5c18e8055018a22cc28c8571135d094e1bb837922ee24a2025c01127e602b402589fd0d5e07641bb837922ee247a0ecc63500a600f403a80590f0a05c42ce867b0996464a025c0ad0022014c01e804b12be23f406188d107820e8c4a840c1815a0044060895f11f90306008805300b25b9401e80c311a2079c1f0929280970ea442388a310022294056801100a600f403a805900ee257c025859d09960e3c0b880c106f2236a0b8d08708e24202060c053007a030c02c80570b3a1bac861837911720f041d18930809700444af84150d5e1b3c2af88550c6a014c01e86ef11664cf457d96db06ee49a40b884710a32012cb5680c08097015c02a804b11d103060088053007a015c0248055018603041648253134e25ac81383290552395a06cc3a913264c744508769132e264c357925112b902b61d4801100b2015c029893301b25b94056898b11421bcc3b485cf130a4aec4cb40d98e620362056d199108e262a008c011015a03643ab413d8642475206cc94d0a8d02b600880d9015a25342a440ad81b20044056874310fa1c1c39e807300aa01e409e93db12e6162c48683a5126904f606c8011015a1d0c3a8854510fa1c1c39e807300aa01e409e93db12e6162c48a83a5127d04f66428055027a27ec4d288bd27b61adc48f413d80aa04f49ed83a7122104f6374807300aa01e408893db12e6162c48c83a51285044620c86d30c6211840248a072d162af441b88390a3e146c4078855113211d444192bb091a123c13288b50b7d0366008873d0e861cac43e807500ee0e3c21186a68193009401181a0815b004408886e90eae2ec405689df00ea01cc3a180c90436235410788d500b2015c029899701b2484c1d889008193321450189df0dd201d402c807700f21514973853b135e265c494838f0a3a10641bc907e815b277c09e8c850e86280c4e580ad0a8a26bc4cb851d03b212144bb40ad80ea01cc029805500ee01e410d88d5015a032209ec6e90ead046e4349664822304440088a0d13be1d6464287431406272c08d813d11aa15144cb89af121225da09ec07500e6014c02a81b9043604f208dc48d132d044602c8a1513be1d444998a2314064664452880f129a26bc4bb85dd132d01fe14089fc80972f8c37386a918a9004618080110096248c03f959f126901fe02a8053117e134c012802307220682025c011132e0c04a0583a3126900461808011136e012c03f89c1091a044400083c713960e8c49f411180b242a402980551256143c85684e71335)) (q (ReplayFast.packedGroup 6 0x2dcc1d3800515c1087e1d3821f17220014572421f84e2087a125c31f065e138c125432fa5b20c4c447917f246e2daa18fc31f173e0ca69278b8a863f21c43a88b9d04230014b1041638422022c0b1431d841e2e3cb5e8841074e472c572807917190c4e357851d24850a3e257965e817f2e545de8ba106262e1c8ec8a4d16ee1cfc22f89570e562e3c42288431082203c3ef880122be14f434086830d1212d443886910eba2bc414783792d5a148c290859d0f7e217c318837d24fe02fc5d587770d82187c19c857a86271cfc4188b76851f083c86892cf0ab5088e2ce85c52dda217a071c0e3051e088c55140e395462a640718a9f0c2a0a3c3578a970e5e225c447882f219e45545528a930d5e2c543318b410935038e54c84b7152e0c7495d88990ed6223c8bf88951002225c4078313154a0a3c35780e3152615642428a9081c70c7c14788df11ba49fc42f8a9308c2475c34185410de21bbc24485210aa616742db95ff082611dc4c680e325b90c7e14783790afa2a0218ec28f15360c7444a880111321dac548831f0a42148c28c861d111e45fc44b88070d5e237c46e84b7152659ec24291d718860fec2ac8683096603a456d92e3080a167454087c506f61bba18fd63f15250c7614792d915210c4e54b831322962a42189c28f27ea2a4a147ca9715422a8c189888f219e45fc1478aa521d22a4a189c31d153e2a84548831324a10c7654b8aa315420a3c552861522c62a4a189c6b70d6a2a044b38a9a851f0a3c549430f89824c02147ca970e560a3c903954b0ea2026c54d8aa30c321ad418785450cfa2a52187c6bd0a9212dc2e1921e851f2a7c0028a81074e2a8a03bc4b10c8100be42f86b32b9d00ae017802b017201da145c17b2351047624a889d18d2467a036c11d00da06da06ec617092a57ec439876b10d6457c17f862d08be03749138541113a0a2c14784b3096a5a42185c7bf0e1e1eea180c17523510bbea6593e284e7001c157827306d50ade8888b49056d0bae18c86c52b26542c35042e387a230fa167c6e70d4d0b266348b8e855b05d49f142a785a64bd4061849105165314167429d841646c41f34291872a1a241dd85f285030564ae64265a3424ce48cc42518c76172412892e884bf18dcb5f4253881a00da126c6af0b11088617f801883af48dc93e90d2802300440eb41078022041a108c011071507660088a868383004438b41a980220e7a0b8c0110ba1058e0088774827b0044185410b8022042a088c011061d0056008801481e3004447840e78022259206cc0111375010600880408193004447140c78022302a060c011142102b60088a0e813700445004099802227e2047c011097d01e600887da80ef004427e407580222772039c0110979019e00883f680c700444eb40598022218a02bc01113a100de008803680ab00440474053863e4192025d0970aa6424a024cf7d007b3d042a98f7a805350dc2a0845f08b5009e28f82110aad00960e68f2a804718a404d401b90664022008c01100e601e425240118022006c024805900a600944cc96e513c2008c2468163018e00f42a685470372138c2b68e57036a145c78e40258022006c01180c70052009c01289768053004400d8023018e00a4013c02712b900a6008801b004648b40128960804f185c314805900ae26044728495207e42ac01382fb0c9e21a48678ffd2332262a013c62900ae014c88182ef13160ea439a858327a90096008801b0046185c0638053007a016402b80d908ba121c6f190ab004e460cae080250b3a160cae288f4804f18a4392886b10d2218486780990442572c8cc824d075e1f2414840258022016402996e500ae0bec17780f107c64a4a011ca0d004a008c0138029182e012c1d1894f074e065cac48920809701d403981d9119d012600d801100c6012c0248067132226043a680ad00aa01da056c545117d015603a807304361514000805900aa03c47b6908f0e76426203bc001130201dc45f805300aa07f41e780c080ef174c03a805900a6015403b8079019206b40d581f31a062e5c5e64067809601d4039805300aa06e410d80c905c5018e008801b0092018c02c8053007a02b4b7280f10189018e008801b00920164029803d018a018c02980592dca03c4949816301b2039c2468067018e21c445b406780b242ac029803d00e601dc2a283cf00020c4c03391f92171039e03280c7079e23ba060c0c711c9018e1e688ce80971b841e1813c80930ea4024804b084615f45d2404b87521b5409e4049990a0164029807700f2012402586e90bc6018c47c88f50b4e00f485a90bf08e22392031c077190a01e402586e90bc6014c0608063007a0b3406c40c18756253a025c04b00920ea406080e702220eb445b411191ca321447a961511d223bc08888ea81cf012402583ab01830ea464288e110be24d41d888bb2c2a250c49f81111279018e64280630b4e262a031c3a900ae014c010404b8092012c47080c7129d012e02483ab120101261d4872b05d61de4322829308f9006e008804b0182006c024806280ff069c2dc406393320ecc47282eb0ef2182c1d7893480370044025801b00931b848de401b818226640258011003601240a28f0e8093006c195804b0022425402c908f086a014c01e80e700ae40dc02a8f6d02e20304323807500e6) (q (ReplayFast.packedGroup 6 0x21c48d83c50bc10fe611a86e10afa5754395863d046e18843628145053302a40db42378c7a1cac310809f00ad04ee09d86e1079a564c0d782af06660a640ae872b046e0ff458642998646576211bc2370c460a6400886c100ae10349698a4687ef4cc475043f5ac9a453a141d649112e20bc4078615091a44b444f86870505095612a879a87df066c870430f8db60c3c35343ed8a3a1b344118887171213a21f5c54b201107be7f0887e837f07bc0df43e9a412467403143d982ce05ac7f34345977e2b8212cc6db0b5905e60bc825884630d1411843cf85b249c41ec411b8c4e550408d43c78dce234a13cd4e504f217821e2c35306d60fd42cd43c3875e0ecc07142d78c7e0b5a12cc6db0d4102ae32e92490156548201fc31904262ac47fe8259007e04921e0c6d31119053636d814c8777168449c439f83fe43c4201431b80164b8a183c0bf01c50bb6395869084ff2cb41d08b9484d7181c11394af056507be1bb83e10ec507161bc8b2c804b0c1c48e80251cf906fe3b183d7208d05ce0e281bf1cf1050e220956c827f06143899512818f2bac3ab405380a63f42055c63f07150276301964a81071d748d6401d8d7a1a9436d86ab0e35005600d81ef002a020c04580ab0bfe05cc14d8142802b0c6c00d80ab0cf6031c0f7813f0636006c2ff839d0cf617f453886212b2e5a949b492b10c764e2404e85e1003a113400a40c7811a0214063811683df05140f740c780aa031c13f41ef815619fc09f831b003617fc88e867b0d8a1cb48898117030a01549f385c28077057c01d413f803602ac33d826b260102ae0a2887506365a3c05582a9036d02ae95b9409003604fc18d80ab222504fe39684c106cd02ae0cb85d306aa07bc2c9806480370c6c396801b2baa04fc14b82ed073a02ac00595af25c504fe09f838100360c6c1fc839f225644741ce83bb067a561a1ddc3f906aa0cac2138019035a0f8c64090071dd63d04719826f088a013407589f4873f0e0409f83f92b16115c330839f2b0e0cf41fc832b00320f8c1ea8eeb1d163fb41aa8f41133a1e643c180e51c66040414d40e581ca31f209fd58b020a4f8c87d813e873f48c407d860b01b508163428204870357541c0875687331d5c16c4173a23a0d540b992ca827f04fc9654381870a5a3200dc14524ce115418d814522260614b47827d00aa040408386c50e5a14ec27c801a85370e041c18054825f0e3c8c995be8077013401d812e85033c3c19a901c81db0c34076409981320a047fe829b053e0c944fb4397896e18421cac89511464a921c5c29f0d3e179417a4231846228bc527406f8d5201ba179c5f705e50df6a098a5886870a4c15a85fb07dd039e0d2801b852e0abc9fb95c92c06006c1a1872d01ce539c380870b0016111a073c75901ce00621a1c29727ee0abc1a194e7073a0e5c1be801b2c0657249b4875929ce0d4c39686bd0356002c27086ff05ca56ac0ad86f316850d0e14b95c90686580c3ac83f88687006cb0182972b921d641a1859086fb0a5cae484a2867f002c37f401bac060a5cae487550032006c073c3df2111006e14b93f7055e539c1cb80070e5a0d5c00d818101ce0e3a00dc2972b92580c3aa801a81cf039c19f404b80963fa2062c0c51d610a4661588a10fce2fec41c829086f7026c0a443718daa2bd2193c811064d0cde31c833686d7166cabf8594856f021c042810502062f9a158cb49056e03fc15843678d8a170c48d40c9820203221b0c6950fc1058e3628162863b1b0418e409987920262109c31904250d4635890f2868b0ed4324412b8e5204aa089c35b02250cee3178b3c86731a6c53443378e4e296a199c17d13690cbe0ba860e863f312c5dc83b718310c7620781712c710be6297872b11ee1d44903834d068509160b5803b08820912160c10100a90a2635e8699243d000e1c2800284e32d941d3800515bd097e12f87e90a7d092e22e862b0c2e201c407882f107a11ac91282c104b9026632182591ffa0a0417c842501a6026210fc6cf0045084e55887bf1ffa0a041fa957e82db030c17f862b091a097443487d1101244ccaed41698c261fda09ac309052658da08fc16d02d102feadc8871026a047c05f87511771047e10984950c2e21c43a181350c8a2e5410f8b8723b229345bb820f113a18ac422811f101e0bec1cc9224843f04d430b88710e861cf43229237106e2ddc1e2828910bd084e5d08135826a087c3958b7d03231a44b104135832204d4395831d074e1a4457041358322476443881350ea2187452592d9112e201c51f8a43096e1214b1f84690a320fec97189cc832356e410f8b7b08be21c409a8751170a4b6444c876b111e45fc44a8801112e201c49d89370c3a25249138541095e12cc25a854916d206e4242963f188611a42ac85190a42148c04a83fb0426063497187af15c61fcc29a96ad0b6e101209ac8710eba1b5410f87e50946092c9368135041e09c452041358ab23ffc1d38841034e06c40d991cb1f463c6c72a8095021e0644a9c813484e3292451f8a431032472c209880b057d092e3f2821f04962e0c5b991d9063a2922125c8710e860c7c8ec8271063a22741258b6a84e3191451f8a430c5609c218fc21f0c8a2da43158b7b04e3472c405886b244a599405e8a1e8497472c420421f863e21c41258751043e) (ReplayFast.packedGroup 6 0xc448e64163ac06026a079c5d508161afa065c0d90137058c1d180f300f22e3495d83a301e601e40b18b8d000a2e4406581450136225c4478795219e5b0407192670eae2cd20b1c0cb01e600141d1802722ca2dcc0b1862101960e8c01380f300f2026c8a591992d82217c071964f2af20c24128920f01761d5c2528be682c718841d18027019603cc04d914b23325b0442f80e3061209e49068019144a0f5439b40cb81360e8c5d183a3004e0e8c04d80f300f22eb495d8897100e2de435a86192cf60fec18d85192485026e06580f30746009c9eb809b173e0ca45be409b81e6026c1d1802727ae0c1c0b18a4b03c62dd20b1c0f301360e8c01393d70d5e4b6444a8801028a058c52086cd0a3a1bc41bb891a82c74b6444c876b111e45fc1d1820f049a12bc913827081970bb4079409b84ba03cc1d1809b004e032c0b18545028a01e441d416382f601e45d340cb96e62e743ae82d506262c845c1409b8746009c07983a30136032c0b18b6b17164b6444b88070c3a1b14189967b16f60fec0a2871e82c7032c1d18b8b01960e8c5b5809b01e61b145c986d50ea21c54433822316f5032e04d83a30c7a03cc143828f01961514aa58b7508be0c1c30e8283090a18e4405847508261f1a065c3a301e6026c31e8287051e0d140e586d50ea248bc0b18b7f16d20c4406596bc868b0c1c30e86c52396493440586b5068a2dd45b786d50ea248ba1a2d237106e201c22f84850c722424b3d847510be0fec209805b12662ea2147cb9f0ea24c02143c0f30d8a0e8c147814500f2493c5be8545050d0a3e3579251111e45fc44b880708be0e8c30e80f310ba58245b4967b051e475a143c7c705ca1c7a04dc63d07461464143845f01361abc928888f22fe0d14b1f885d2c122da21a2cb6d2c125a2c5be409b87460a1c1a28b9f0ea2026c4338b9923a62df21a2c5192c7e0d143a8809b10ce2dbc8e98b68868b1464b1f8b74850f146431e834517162e4c04d8b6b050e2e321a2d60917162dac1898b7a84bb0014079c3a3074e2b9c1d183a715c20e9c1d180f30c3a2b7a079c3a3074e2b948b18c5904ba2bb4079867d15c65aac1a240f381e61abc1bd425d84ba0e52141d15f0ed25a848eb425d87460e9c572922d0c2a3164141825d10d6457c3b491d70d025922141c2ff060e0a0a1a2c3a3074e2b94a4c83450ab221048e58ade872b0e8c1d38a310c2a05b41b7c307004d0d9e75f85531d75067638893e7033a1d5a1b2c34f0d49035eb5b80d684cb1ac42d08264865b06c476742e7800a052432383a7247d072e0e58b85074630ca0e5d603173e072c531820f0eae43540d383ea839730846198197228a562458e81cb111e494422d41cb986a45fc86790e917fd05ce95b800706f9028e05181731f0a028c0b981cb1d050b8e0028b12849b15f41264271a5522dea126c3a702924b6444c876b171e05248fe851d160d03ce35b86b515d1009e5b2802716ce03cc5b186c90d5e0e543fc827116c2298403c875716ba2cd430c83c325e103ce5b293d714c1009e5aa802716c60b8c22d8b5b16ca09345ac402796b62d641418a3d041e0b8c22d86d516ca09c45b08751240e026c35e83a916ba4aec4488897111e226444d879510aa45fc3b587ed10ba009c8fe85ef0a32146c4c386d70e2a0ddc42f859d07ce1b4c2c3958f074e03cc4d342e3896e15f4171428396b22d94141845b09622d545ad91d7107222641268b6304e22d8404d92bb16b9093625891d7106a2084126935d0eb62d02141c54505ce0a0c31e960c85072d945b186af16c218545aa82830cfa116a141cb650d5e4764071828316b50b9e138954b16c10b8e5b283a715bd0b06081939c83a7074c23f42b798a20cb4145c28b01b22cba14cc6bd0016159a145c3a718a107060cd81c084f34f5c3ab424f87521a8a11fcc1f1bf1071e7d58f81038e3b0a11dd05707be41d211bc6db07d10856aab82af2d4a50948b98457058100360dc94b5042a0034a27418588b2061402a41d98e32076438a417b97722dcc5c1817b172108a656b8abf02f71ad430c867c827731846258bef186230644848c7a806300b40188228824b03ac8f7406783ce43ea00dc5af1f01005611f93d70c4204ec00d854f00ce246c3ab8015056e43ea00ac7570c7e00541e882312135019e11a801b0c7e04ec30393d7067a564c61f806707a200563ab801480cf05ec0d791a92b91006e09d823527ae188418c81250e5a0a5c962801b073a15843ab80670bfa00541458366824b04ec11a823f27ae188418c8757046e049448d959305c6093c184892512be08ec22b827884771a5c1738364824b08dc09d93d70eae08d4310832b07060cf406483d1046204947878dbb06ba3db411d959726be18041cc95d284773db478789451fda574c16c839b2ace426a064d579124a03244af412586321b141e882312b4e0dbc6dd81250d0908de09d93d70eae1884372823707060cf411d81110b8e2f4c339423b846e0e0c37293d70eae1884362832b0cf228d44a2829b020203ec2a795791bf20f4411886a11eda0b64ae98f0e846f1b9418c891b2b26570c865413b8afa04ec37095d50c7a1cac11a86c513061a84865833d046e18843628299046a18848d4802b00ad04ee31e857d0dc208d411f823b27ae260c11b83f927c646a410d89170276))))) (q (q (q (ReplayFast.packedGroup 6 0x5a00dd54d0089005e020801b25a61c2c0159503047e060c10d808707fa033402f804d002e46a41c2806700da4da4ad586fd022501b61c287010e165714af7834f04ae17dc30382472a1a0aca033d5030306086c04383fd019a46a433d806d00cd01ce2a7815a80db44a415c82ae80cf00642a796e50136219202fc0410056006c00792d30e021d2a026c01b00824b4c1c28183003646a400780cd068501060c1801b2352003ca818041009a0274348404d8306006c8d4802b00821b1419580170cf6003c026818323520064a8183fd019a0f5400c81831b7642747278eb101260394181809b0f021d9c53d879704b616e47b681a3133a3c3a026c01907aa09b2020c01b0a5e1eca00dc02b0036010400b82bc8083003c0c180410e0a0e3c04881b304e5010600d82190a5a0a6a00dc04d0166003c973938f08a2060c10182f7141601040d881b90056005c28c8209199a006c02f831d0cf60aa4033809b00da2e7c5f28c5707763172036c09b04560ddc0368c4d03963224368883e80db01b45fa8c830ade31e2036c6c9107e31040368c2280cf026c0338c4d056e31046118c3d00db09946224067896230dc6148b87075e176a02fc017005606e40d88041009a060c10182f71416006c05980050a32082404d805f186212c4625401b816657141ac85470035017e04d8c61190e312c910883e809b1c040158017233a08640314043990e0ecc56b40418056003c8d680010082481c04d813a808300ac00796130dc24eb40f080b300820c645da404183623334059402b801e060c3888c990eae067431e821b2c0e06c4059938f252e0c64370960d03c207941ba91b31692333200bc04f002e003c92a91ad050a061407b813f0082119434888531b76027410c8230802f04fc02084650d2217ec3018678801f010c0078183002e019c337821b037206c400dc32b0035005e10c800f02061b142998385069a0d5c1a992d327ce17342c783970c0618340bf400f8086003c00b81030031005e0c1821b00ce010c00784650a660d4c1e4802b0dd2018c22a844b00324e6c32396e52086431400b90b28057060c10d866f00ce010c382802a80871c440ce9501079a1d5a007c2fb0a66003c07e944d0e161c041a683530432010c2c5852f261a01d42a580e680874da49a583d10e56495c27c8548801f14cc0c180670cde086c0dc81b106a63c847618f812086057c007402b8372060c059838f09c609f415781af1e423e04814833517f9007e0aa83a1004d001e00381bf001a00ac1c2809b07aa007c1a183c3023e481c02184a304722ce47e7401fa82607040d44007a1be06fc003817d001a007c01583d500323cc476d875d009a5222003c1bf21be001c006802b07aa00643ae804d003e3cc419595d3028a3b6a026c3b1075a55e4071403b844629fa00fc02b001a06fc0bb809b07aa006469b803b003e001c0df81770d8a013488e808f228e0baa026c1bf06b21d74090804d2b66068414f9186809b07b4063401f837e00341ea8019007600ac69b8359003e504c383819703361c0c0398566803f0f54714809b03d24da49a58e83003e56cc0dc856c807700341ea802b1a6e06fc03d81b709921a12003c007071d00ae1eb800d80760f8c01d800d037e00ac82984a3007600340df8043041e00646c38007055e57241129285009a0e3c19981771df252247a9404d8df61c1c483806d081a0042015c043003212040158553122e326482a404382e65882015c0190e1e11943ae90550cbe19542a9962102ba1582006c03b037e010c71e80e900320134387875d0cd6197c829804f20aa05bc2a981451df206dc1578235256e00ac006805700665384971404f850a06740c2404d80860064026804f122e1d72026c04d009f0e140df404d808600643ae83810cb2026c6c386c5065601343ab90c70e7a01b40a28ef9036e3294a6594cf0386574c7a9404d9b0e1b143ae86590cca1d5cb0386df0156093405480a280870f8c01dcfcb1fda06fc021870f1fd609bc3888fe71c5603ac01c805f1a7a001c157804f1e6a01340b28125012a024c7c38e8509ca00ec1be8ca51fd100ee02f832b067a00ec76f404f837e1c1c388870f070a06fc0038fcb1fd609bc715803900be34f41be83591f7a0dfc02784c91dbe06dc1ec81e9024a024c7424043837e09c4a26944b04ba3b7c7e58fed0eba38ac075805f0136001cabc837d00863cd413c83a1151e0bf401d427981c60bf443c42718d8a0cac12e8edf1f963fb43ae8e2b01d6017c69e81bf036e18849b492b704e200ec79a835d06b23ef405481e90372300c74242718d8a0cac69e82611f7a0d6c1ac8f352ba606e4054425d866606fa111c22314f6580c52680050719088e1268549044509463488a38849b580c39586910ef5088eb018a4d00ca1cacaa58a7d0446147453286910719088e111954b14fa0934358807914ed0936aa58a7d04461cac3488a6514d60934440915f246e295a126c69114ca1b3418c85ed0de1088e51c9603074229320f1c6470eb242f20b1c09b14bd032e31a937081370e9c04d81e302c6088c065814915f22c1435786c921ae4362111c09b01b2058c0f183a702921abc928888f219e026c111828b0d92589c98d8a848447078c1d381490d5e4944447917f013643540c491c283c7026c0b1829882f7) (ReplayFast.packedGroup 6 0x1d740218c87079a04ec3df830b0b96055c0a882df00a900b6031806717721d740328043190e306456b863900ce2ee414683ab079a30c425886e10e561b1418c838527b63ec42b18147048600b463d8a27065e01a416886e30fa501a617d81be80cf010cb018c8680c7010c643960300c62ee4032c3a11699018e05a8a7b041e010c643887126160c7c56b40438086018c60c40438e620ebc021406398621b444738c4a80c31acc25887270d9a21dc095881f0b3a4a6c9ae405989621b341ba836d028e0ddc2758825100500f641a853c805b106431880b6804306ac587401b82d604c43c987fb00c210f41e940018042006c36a89a1240e46b401680191fc24c847f1842d00024e74160806501fe01640dc8067021a26b401e806304ed019e5fc8ab7228a03141d58b7c80c70f5c949405980b20f3c98b80ec80b3026c5324001a40e008400d800100b100b60109207003600b402cc09b186100b6010801b0daa268417f809b15750086016805900c61b544d0920700420bfc00c806581f24e72010d2070daa26843a4806300b200b48d680210442181c2fb939d04ea0ac2010c0590042018c36a89a1240e2f0c7f182c1007a04341668064805b481c36a89a10e92006c031806b005a1894034806700ea423c0368a07059a5b8203ac41900db026c60c4067805a481c03384191809019e90386d51342006c031806b211e008402c806300361b543a489a1240e46b4035806700320b047f18ffb0aa642aa035d1ad297610bc2168035011a3f842b58bc280d30164016806300361b544d09207235a42640348c05083242bca5d842d1d7e021c163939d003101a602c9099005a018c90383c12c060eac5b940598daa1d243038059226e1b5400d8001005a008403189a1240e46b439580690d4e0c642de83851f62131408b823d2de501a628c84a3027601a41d59095074a124a034cb9107822dca02cc01b0daa1d2a016d1ad240e006c0168001013631ea016c02100c6006c36a874913424bbc90391ad00b21af45d98715050a0e2401680190a163f8489d82c103de04348f489ad007a01ac166903b00d24102035c6bd0bee1b543958227069e15942bf406989ce01242f883591f220c3481f87ef1f8d00f61b38e8a805b016436a86bd0e2a2ecc010806313424bbc8d6872b007a01a416182c7005a01b201ec69906b207dc2dd402d80ea139c73a8f4f00d627c401e802d2aa501d675f806b07ba4a32036c6d513421d248d6806680d707949984065a08240fc2a98fc680b3018c00d86d51342481c8d694bb085e10b49cc80350e3a569c7f08bc28043008400d91ad240e316c0008c5d26020e9c599402180c6006c36a87490c4a17dc4d09207235a026c6308c0900021064010908f00ca1674441885110ae45048af881110da019c00c864d0c9617a4309849108fe315c16686bb0af240ec38c805906b23fec61e8f7723ce5032033c5f705860b1c81d8eb528b209aa032d0b506e2167c62b40218036481c63080010daa1d242fb89a1235a52ec217842d273200d4079871d2b4e315c2cf802080c7006c36a89a1235a018c0008065158e2abc20c80671106215c40882bf1551019e2ce859f06e22b12032c01b00c6000436a89a1235a0194071806700da01d45c0806a80eb2b541d28a8880db019c36a89a10036018c00091ad0d8a1c542ce806b01362b52035c48d07e22b2444140678daa268403280e30036018c000806726022a0a034d26b211d019e1d28ab480cb006c36a91450e95018e36a89a1240e46b45698ab3157e08a456783c107b61aec983401b8daa2684b01806b01c6018c9778545240e1cc4036806500762e845bb83cf091a030c9988ebb0036019a032d2070daa26843a492ef0a8a580c031806b00da189430a807500ca058c5218461091a0a0c405806907e901b60368a4880d701ac03ac06325de151436a89a100db0f3c998807e80d74bbc2a28731074600ea033c1d917ee1a32031d2ef0a8a1cac144404380864c7c5dc404597420ebc6334039835a00e4031804524b9018e0d390df1c9e01147f683e120ee018c36281891b763ac403382d90d3225a2033c09b14d6293401d825f0ad9018e03381ab00c5019ea098373008b06e484d81ed03560112031cf0f0072018c140833104f60aac120907700ce0164a2586db0af1019e01c90df00c60a047f68f0f066241dc13d82410742026c5d0820f0d8227340ca819300ae00dc20684e101aa1c4c8984063835a026c7878e4f034e3fb40b380e9166e083c51c81370f321e0c05880931d6207c484d403980d600640338e4f01d600e403188591fda003c84c818121f6251407b909500ba3ac407287810efa47843c4909b00da031403a824502863c3c7b681192a6d01d66dd826704de098480e909d206e15d42c69399069e1402036c05d003203ac01c936d05fa2f0c122814306b20cb2035c06700c621647f68219213606e47278039001e42640c0801903b607940f08fa100ba3ac43e78f6d0ada059417e8bc3024a10c4283406790b206cc7f6406380d641da02fc3a101c5013624a848d179101167b694891e1d01067d581c91f0100ae1278db4802f426c76181cd1f01003e00b810508aa018c015801708aa003c9c7804119321d5c32c96068083005c022801708aa04140c1810700aa09f410a402ba7ca)) (q (ReplayFast.packedGroup 6 0x1411c409d891a18ac407882f08ea4a74b3b407f80ae15f203ec0f301da0152036c07f2695009601d802b004901063ab909a805701f4020875701ee010487d80f900da039405580b701ee00ac06d838b2a2101b607b90fb2a0257b4a0240418076010484d406ba46205aa019c16702be3cd2014c171104d008e06c82972aa2026c010c02100661b2414b913700764aac19090e103124c6c450915f00d6008c0108033052e44dc19090e10c6e1b240c4829721ba0ea401d806d013a22848af8028813b229c3da88a3100222944078be1165a301c611845d21a2030c0e9406d8c6e22848af88a31002062414b90dd07520c84364872d09c643ac37383c70d5a01b404e83bd038a27144e48c41041e0834105878517be16d41b4409d831204e2036cb13181e0de4391933b0b3a305404e817d07e6068a019c09b004201b4450915f21aa062462691c317e1008601081a721a9008604d8c8918ce2fd45a98c5103ae30dc3ab837900460a5c010872d064244dc98d90dd078e438401d80db09ba06b4107803306aa3f7a011c1a9074e580c0118bf52c06319c5108c51143a0e4498d80dd15b9008e0a9817b0352054c36486290c2e05a486f83a92292228c40096ad0d9206642ce85b118ae1b04a0c93bf081a00dc0ae80b900460bec9fb4169a1be18a40a986c907524524452882f2cca229c3b584951039054eb018c89189a2fc45cf862908be185c24a929102a6072c403882f2bbe4facb3280af0b3a0bec17393f726d205a41a1835f05d24ba20d4c09b16060a5c89b931b00762a3c10e8b1282f705ec35786b3160505ee0bd81a9037e0de44448b02835305ec0d481bf8b6216740df967d074e2bf20dfc1990d820c84a0c93bf07de094a0d4c6290f0905eeb018b05074e2fd2036c321258a0ea498d8297226e0d2419092c507524c74870818926360a5c89b803b21d64c140364171924e1812023c85f008e087a03ec07d040200ea0b4d2fd055e58ec1794155860a01ba01dc09b007502fe05f8026824304840d4854880eb15b4aef403b807606fc53e86c900ea05540e0914882ab05ec0b48a4d0e5a09440df8a7d1146200401d83790e4616740b48a4d02aa0c84451880102f61b9c0df8a7d07de43ac53b927f14f202740be960b034505560b48a4d02e209240aa4171945a05a4526817b007606fc53e93dd21d629da0b4c17102f612dc0df822302d105c61c8832b139905a651c82cf0eae058e2a68df880eb00ec31a8162807300e4047817100aa5a9c13d807482ab0c844518801007606fc53e86c902aa5ab451c8a7102d106fe0bd81bf27ae0e444e641c180760ea41d790df149906fe20f8a4c82f729ac01d8a6518ea058a0b4c16914ed00860bd8020802b005401041af87ca0082064c0c9004106a617c8020807300e40104135826a00820d1c8850041068633a8020833b0b5c010419b95b600820cbc95f004106163dc8020830717fc010417fab9200820bed53b004105de51a802082e305c401041738c8e46ba0b7c917004105ae2fe802082bb191cb18415b8d86008209ec13d0041055e11680208223044401041558c8e1692094c129004105464c7802080b7016c010414387720082060c0c1004104fe4998020827724940104137aaf20082098d655004104aeb088020824b17e40104121aa96008208cc6471fc5045e90780208227241c0104107a41a0082082c34b0041040e8c4802081ff170401040fd8b9e008207cc6470eb103ce2e4802081db171c01040eb8b8a0082073c75100410396336802081ab19ac01040c78cce0082062c665004102de32f8020816b196c01040ab8caa0082054c63f0041028e31e8020813b18ec01040918c420082047c61f004102362ec80208107175c01040818622008203fc309004101ee338802080eb19dc010406f8cf60082036cad915822b44ac68aaa80d72b0c8e18aac80d32b645618abb01022ab2033c48d08f500fe362803e80cb1a740374063813608e2021c1b90a2d00e6045831c80672f14214402d8a8a23cc5754021813600841d4803314f6312c0218bb917de467c1d08b4d005a20e45fd82ed190d00ce019875900862ee41d08b4d037200b4271890a8067010c5dc83a1169a31840168545183201e40a284a3167220ec3ae90bc804300cc0108043177200b43ae83a100ca2d346dd86908067010c5dc8a7b075a00843ae8c4b00862ee453d818b00723e82010c043177200b41d08b4d0042321c3ac83af213636ec001402180862ee40108c61189630640198a7b075a062c1078f87235e2ce47ce403380862ee41d08b4d005a4764ab18892804300b40318a7b00ca00cc2a29563004101960218bb9005a0ebc1d58c8723b22b5a031c02d096e010c5dc83ad1896018c1488c8680c7010c5dc857d00c9010eb0190d50312010c53d8c4b190e0ed45fd883923862fba021c2a3005900ce3ac8038805b00b40c48c31183200cc64387dd189500ceb018c19005a06246188bb90066312c230940d106a20e44538043190e01941e6802d186215f419c8c7b144e1dbc04140438da218d41d7914880672ee453d83ad183230c4016818900862b5c625803309621184ac090f718f620dc369874f190e19141e582931411010e5dc8a7b183230c43498c4a805b31846258043190e018c1e6802d235a04ea016c063005a) (ReplayFast.packedGroup 6 0x52cc0be40478a3a1b3440f888126ba1bb4209859d02f900d60008138805b0f3400140218432003c06083608003026c0004005963e0e845c34001801a00b4000803b000a03bc10840058206000401d802d076a00840028321263643840068189006a087460386290e7222848af86db08be150c25786bd0b1500d655d8089158500160168001007600142ce800d0c520ed439c88a5105e244c9f58c08805f2cdc1d08ba0800b0084002802d0e62000401d8035008e03e4b10802f041e0fac026817300e5013616d935f05c20c042d5404780be2a3a01ac005005a000401d803515e22c7c596869300c500d617f862900760ed439c88a90fda228c41088a5105e203c3ea83a112a62e1c5ca86d109620a7401a8062805f000401d802d076a1cc407c80668043001401687310042000401d83b50c521ce44518801008e00bc2ce872315e22c7c596818b01122c0a017c02d000a1cc40108cb7000200ec1da802f0f7e0f44033402f805a000401d83b5000a1cc401080470c521ce44518801005e2c7c5968b471182018a017c3a106f200ba023c14907422ef201ac46105a6061c2f582a70f6d00b600280010006047c00fd6030532008a000c09b0002013404d81530003001404d8001166e0e8404d80b7000301d404d801f00c200d403a801f00c200040068617005a44bc1ea8046800301d400f8061000203e404d83c9019101d62468001005a001404d81b90e520e845a98b47001a157c8cc824b114901368a38b76806b44bc01a402d805a00049bb809b009a01d2016c0990136007c0028a8f0742018200fc08f005a023c002809b0546027406d801f0019027615d91e50c5a00d439c83a101ba2c4a047c001013a0e44002806300020bfc15d808f000202741d5809b18ce211c06ec8a5105e2d7c006409d8136451c5bb809d01b7026c05bd1471741027617f82bb011f123407c8019023201d62a381e28003026cb01800080d3451c1e14061a28e038a02cc485001900d60008005023d0006001800d00b2000400296168003003402a804d26ee02dc04780270dc2185c030800100d22b0c06d803500ea027441b4061801a01349bb8059004e185c03040db957648dc56140759576242456a406187560182000c00d00aa01349bb80b7011e06e403a8871196e00348c182fb000101d615d861710d621a48af880510120afc0de84131ffa02e403a8c22817348dc2ee8c44811f0f3486395b9144e18940478c09182a2ddc55a828d0e52185c013884f0235023e513808f01722e1c42f8909172902e622e8a270c2e02e455d8c2f0abe2c5a05cca271bb6424c05c8ad512122b0a05cc72908ba185c14682cb0bea20440de408f88ba185c5d08c2915963174394828d0abe1064319932b10c22044434885108f2460c1628c3a80c32c5c6f18daf0e86376a02ccba1003e0c1a02ac02d0005009e22e845f180d007e4ab895301ba2e52006c0b901362fd400180b901362fd4006845b0a8a007c051960c803f02e404d8bf5001a116c2a2940b003d00069bb804d054200d41e680010e560a4c97d82f101b6034c134805706c9003604d80b917ea0034b01801f800a007a006c09b01722fd4001809b01722fd40069145004d003604d80b917ea2f845f28bc90256039c5f8851d001a0f045f5400d813602e45fa84e3001a2fa404780ff2bfe52cc92f400d8172026c5fa86dd17ca04ac0738bf10a3a2f845e484b101461cac2ae86b100c20fb458187d50632084c1e6815100b22ab412183ab051a18e416882fb02ee260c056805501760032095c09b017204ac5fa4061862e018209cc0e70256000a090c3b5007503660cb81572c8a04ea05cc09b017103269bb804d212902e605c801f02420c84064803b076a2f941079305114e1ed48708189039e030c5e440c98192451c01340c981720e8458140b986320cac39893d70eae036401383af0272138c4c180b9000a051497b8dbb19f20d540648d1700860f4209cd3d701b2009c18c845b17ca2fc41d7931d1146200403c92f717d20ddc358880282434c6c5564103883e008a07bc11102dd036e0f281e705e902fe5288130814f113c270403982b60b9405a8038806b1d043a28000806300d4018404d809a0572033c5512135005658f8419168d000e001872b0d220c640028145002a5a3a001c0030722588401d8003013604740c583a11626029c58140038136000c03380231741019e001802300cd02e63488b02814f0b248e140678076083c00180670e56029c1b7803b041e2ef45bb82bb018602e457886910a922e1c28e8ebd25a60bdc80240b98076030c1d882bb06560de405c80bf0f66513406d8e84817f0fdc7eb40b98076030c15d8ca101723a9c9988fda81731ecca269004814f1b845bb8bbd01461cac01d810310e2152407180c30d222bc40488379014e3aac3d98e8a80cf580c65b809b17422ddc438806701c5000e04d800280cf05b42f485e70bd60bfc06195db0fae019a001c1212c0602e405f803b017256e400180f68173580c01d95b3027202e40a9c3a105c502e6b0181390172001408e40b9ac0604e405c9603076e083c108413997422e545bb80e3091a0bfc0b692d50bd6204c3b682d280071524395857d000613c4650930081ef04741d080f6823b0e8459640f79606047459b40b99596047455640b7ac06))) (q (q (ReplayFast.packedGroup 6 0x6600187570012426c00180190136479200cc003002e1d5c00083c901b1004e00180090eae396c0d9800300121d5c01680191cb6006c00985d3024e0f84a2590888027000c00984e30eae002400d80190166443a00dc01900061d5c00486c51bf2002c1f0908907ae170c0204019800600243ab90088027000c0098009002e1d5c00c81b32011006600181b90eae38cc10b81a70362389470980191c462ff41958331066a00da00cc10f042e06e40ef81dd1c9e380c3e78393031a1ebc3cb948d1c9a003c1ac8e591c7204cc166832b025e0182009c00300121d5c01580191cb6000c0d680090eae3e047908fab021e004c0938bf3137e0404b22845521664294862801b2181004e001800d0eae06b47d58209005a174c85e84ff090a133485990a50c12004ca71402b80061d5c00489eb028e0824004801703fe000c10480090eae000400c81b701ea516401a813a803306d472d4009800600fc3ab8017036a13440d58019007a06e4016814509b600342a384e30086401c7c68e331fe6059408a809513e6119c015818f0f4215643d68a9d00120e4408f40438006151c271803f028a1d5c26881ab003200f4016804302960f847cd944d2896129446c4043800600640b0854709c600fc26d8141028a1d5c0da84d1035600f40168e591ca226b4712843d0b321ea43f8852700861294022944d1c99010e22b944b119900fe0018019028e00f400b8757005a01242a384e300863bac464803f1c26049c5f989bf0d1a28ea01fc0030eae00f400c80170a8e138c0218eeb037203a40268ed503e200fc732404d89c6052a024c003003200f400b81b90eae151c27180490a2e3baa024c003002e151c27180190eae14b4298804319f2013478486910092464ca788154809b14c429680448093000c00b81b90d1e1d5c0228f09289a1292022c001022208ca01fc09302c202c43c087a3029d006600180450eae00fc767803d1e8200b42688049299605141f183e10032464c7b34045807e000c3ab8017008a39d40fd8f6d007a0f5c7a04045800600f400b8757008a07cc0f68f4107ae3db2023c0030a8d0116001812d007a005c3ab81b7008a07e47a08f2d0b460f847b383e30032011cae887990f820aa47a4835328fe3d3a023c33505523d22022c03d017a005c0fe803f8006005c0ac8546807b000c00b81b90eae079c0f281db03c206c40d9803d1eda39d47678f2d1c46025c1c9810f01c100f600181b30362005c0ed81e503ce06e43ab803d1cca3c3c76a89751c2500f600180170a8e138c02140379c6e12b4726402b92f205943d787a313e5005e01b80030a9a00ec3ab8001005600fc01e8017055a0c040c1817e8057000c2a684172a7a00ac01ec0030eae15346fc800105de00f4022933124ee01ac0ce4045800600ec3ab803f034e06c40e38355080e19a201fc00300761d5c06681a502ea071a01ec001012100de00187570a9a00be01d882b005b00b40174031815201b2003c003022e0f2429784b702b2143489194b9125a05040d581b503fa001c069813d05ba1084078402f800600c40118003006e026c017875702c60642017c003173e00bc8978ba1008a24141e48040806f2e7c04d803700760ed4b6188a122be000c6148c3d0a96010401e8461181100f601d802f21ee0efc5d040378006026c017912f008a0f242a38040806b59140cb402f800600040168757173e007c566809b18ce2e8456586c90c6e314c45288a30faa2004048802f00f2051448d8c5706ee4cec3bf8c5d0b3a1b940d0403380d20482016c02d003e026c5d0402d872200b2018c09b18cd00b69eb962080070004001802d02722e7a016c09b000600b4374802317423024019814500f2003462b80310aba186c03f80010122000c61e80a30e56027c09b8acb051a0cda019c0030dd2008cb10402d80aa000c04d8c288007007c00180010146582401a802d001a026c5de8b95170e016c5bb402d8136000402a81390066072c6268c1b005a31fc484800c805b00040518055027200cc016961300061b8460d81b90e5605440268ad9075600f40a2857d097612e4612836b07060d6412b805900ce00da01ec001027200cc1d08148806700f401f8033008e013c02f8ac2809f00f4026c0010285011e0008143156900ce01f803d0dba01540008033180e01cc362804d181e1ac403a804680670a3401f8001007a1b7402a87290c7200cc0be84132966066c006805b26e20c9c6204033807a0004079800301da02b401f83a10756147402a803300be2cb2019c001014600b4b0980d501ca03b436e81450afa309425c804f05360dacabf9091211a3c3482a80df06b2122c028803305fa194201fc03d0dba000c0dc800100aa028c3958c01005a584c0a883a1163e051401f857d157612e461283ab06d60e0c12b835900ae0164033d5ff01da039406a807d030a02b4067810880b3545c02c8340807b0154033851d007a0e8458f403d80aa019c28e8c01185e15f4257851d1846118403c8c2d184a0ddc93f88010079019e02a806718023054039808906a201e46074089980e220403ad15f246e0032039c39100c5019e02a806718463114016811d0afa0ce4006880d0bb9019e02f8055185e1b2c0068485163215541bc8841163e457c2be84af244d017e006805b890a20c2026c0ff00b6) (ReplayFast.packedGroup 5 0x1ae48cc88a30d9e00dc3e58077095e00f45c340158002466445280fd002a0e845478b3f0e66003200ac001075e16740169199114a215443d82430e42229c3da80eb01061c3407280ab006202f41d080150076083cb634015800204c401880bf03ea2c4c90d80148043007c04d827e8027011c009401d8012007c01483a127ae009200cc14524ce002200bc027180e121431a80b908ea104c09f400f8012003c0f381b10432085c0058017003253ac00d40198d7a002c00080c1036600640b780411295006600080c1036614dc07b401783ce004a007c0090016007449685370002085c10c80c1036603dc00082170016007449680170042003c8a380390366137c09b80230475005e005801d125a000435e80390366010c00b86f909be0062021c02d014a1b6c223401d8002085c10c80c10072002c0d9802d099a010c056844f014a004c00e80012bda01040b74043870e133410b821900021af4060894a807307840d880010432085c00580470012030415e852f2972250400d8038808306043838001005a01ec05281a72352031c05a870f0d0a170c10381af080500ae38780410056004a020c70f00260e1c0008083015a1c3c08286bd00161a142b38713029a0e24060804109c206ac0fe954f01a2008c086404180021c3c082800b0d7a1a1438980fd0db60b948a780468047026c0014019888e18340bf401380120004009802d0046174c36d8019020a49ecb2280fb0db61af40058bb3029a0812001c00323c900fe001884c8017000c005403d8006143201bc003245500d60018756805f000c1e8402b80061532014c003178100960018b528027000c00486db003200040828013010a2d2c35e800b061e1334223811306460c9411780bb0d7a0244040810b020e048a009c009000214e400940238032002400bc001002d006e25286bd014d006601781a7007600640e38003005e06c40d381b30032009493b85330cd1006600c80090002041400d81b1060201bc35e83ff04b1006e00c80090002041401685d30d7a14bc0bc401980120064297800900320004082801b00061b6438c871500ca0cfa00dc6bd00110066001801b003200ec0048001020a1af400582ef029a00a42818024803700640048001055a006c01d80870116020c06b93170e3a0d540dd401ba9960ab4004954f003200ec98b81bb06aa1c74285926e80334f940174017842e0864009c0c1046d00260118003001600243ab8df9002602bc00b801900363c840d884dd0b8645ea00dc003001637e40dc94891f020d1c0fa81eb03be0d541b184cf09b201745e28fab2012422482190c1214a043c131843d2d09)) (q (ReplayFast.packedGroup 4 0x6401680350d7a1c24388800b036a00844df80a1014a014c09283e30045002e000800f0016006400480350d7a009401081b70326009c062807b0036021415a82af00220a542068240804f000400e809b001200d435e8025004252cc09f9221001e06dc0ca95af0312003401380470016006400f802d002a0294092816f0006004c01180b5054a012c8ca85530b86131c59640258002011c007800b001200d435e8015005a06ac01280a5012205bc05a837f073d00960008009006a136c08980190d7a0054062807b056a0abc14a92851295008e00e802d0136007c00196510e72229c3b5800d1822018a009c01d005a026c00f80032ca21ce4453876b001a004c86d807080272e543a38b86801300b40098009057a00ac90f4015802a007604d801c8043002c2704015a7ae0004075801f013600545a383a110bd0056000802d01d6167405580e50e1a03f437b80830042007c04d870f011a03548cc88a5114e21543da887b048600545788bab004604c401283c9007500960008131075200c405e81b9041e07440a3825504824d9c09a4023805a4664452885510f61c8420988a70f6a007c04d803301c6008c01d802f041e177c0a381d101862dda011c001048600b48cc88a510aa203c0568023062a476c0cf8053170e0b140948b768047) (q (ReplayFast.packedGroup 3 0xec0028159001200d436c852f229e104c00680cb00c50006016809b003a003c000809b001600ec0028009006a001c001400f801200d400a800b007600140ac8b9517f6204436c8b77067614bc8a7846108261cfc23a400b8136002c08e8b950017026c016801d076a2fec3b58839001a467c5c78b76800b007404d801f001600ec1da800f003200143a3800c801f0004016809b003a002c01d83b51846286c452880f001200d4450915f002e0032005c0010032002401a800f0016146429c8537027a004a005c001008e00b4004800f007e029405a80c7006a1af400581b503aa027cad78020801f00040048047001e) (ReplayFast.packedGroup 0 0x281030032007400083af005a00745fd88110016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31387 : (runProg 6 (evenMask 217) (s31387,get4 s31387 0) p31387).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h47 h64 h78 h86 h91 h96 h103 h106 h110
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u112 := (R u110 (R u106 (R u78 Z2387 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31387 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,Z7477,(R u1 Z4 1)⟩,⟨Z754,(R Z4702 u126 126),Z754,Z754⟩,⟨(R Z1734 u42 42),(R (R Z5723 u103 103) u126 126),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2742 117),Z6725,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z167 68),Z3859,(R Z7717 u64 64),(R u68 Z167 68)⟩,⟨(R u68 Z1013 68),Z5194,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,Z5867,Z2030,Z2030⟩,⟨(R u57 Z2917 57),Z6933,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4248 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1202 32),(R Z5360 u102 102),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2226,Z6178,Z2226,Z2226⟩,⟨Z3088,(R Z7117 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4528 u103 103) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1422 91),Z5554,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2613,(R Z6448 u64 64),Z2613,Z2613⟩,⟨Z3375,(R (R Z7291 u47 47) u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3719,(R Z7545 u64 64),(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R Z4731 u126 126),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1793,(R Z5793 u109 109),Z1793,Z1793⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6762,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3882,Z7806,(R u65 Z208 65)⟩,⟨(R u117 Z1067 117),Z5232,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2056,Z5998,Z2056,Z2056⟩,⟨(R u121 Z2940 121),Z6983,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4300,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5389,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2259,Z6258,Z2259,Z2259⟩,⟨Z3105,(R (R Z7171 u47 47) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R Z651 u109 109),Z4600,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R Z5570 u112 112) u126 126),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2668,Z6514,Z2668,Z2668⟩,⟨Z3424,(R Z7369 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3759,(R Z7626 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z914,Z4970,Z914,Z914⟩,⟨(R u4 Z1836 4),(R (R Z5826 u109 109) u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2843 117),Z6823,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z291,Z4086,(R (R Z7847 u47 47) u64 64),Z291⟩,⟨Z1132,(R Z5289 u109 109),Z1132,Z1132⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6058,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7034 u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4393 u112 112),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1335 u94 94),Z5407,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6322,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3245,(R Z7201 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z710,(R Z4636 u109 109),Z710,Z710⟩,⟨(R u91 Z1591 91),(R Z5586 u126 126),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2693,Z6610,Z2693,Z2693⟩,⟨Z3493,Z7417,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3803,Z7667,(R u4 Z150 4)⟩,⟨(R u4 Z976 4),Z5023,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),(R (R Z5848 u112 112) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2897,Z6895,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z335 4),Z4200,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1164,(R Z5329 u103 103),Z1164,Z1164⟩,⟨(R u106 Z2186 106),Z6118,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7074,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4484 u102 102) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1381 91),(R Z5528 u102 102),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6392 u47 47),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3319,Z7242,Z3319,Z3319⟩⟩,⟨⟨Z738,(R Z4672 u112 112),Z738,Z738⟩,⟨(R u32 (R u30 Z1618 30) 32),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2716,Z6666,Z2716,Z2716⟩,⟨Z3581,Z7453,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3680,(R (R Z7487 u47 47) u64 64),(R u1 Z10 1)⟩,⟨Z758,Z4712,Z758,Z758⟩,⟨(R u106 Z1740 106),(R (R (R Z5736 u103 103) u112 112) u126 126),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2747 117),Z6734,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3863,(R (R Z7731 u47 47) u64 64),(R u68 Z171 68)⟩,⟨Z1023,Z5203,Z1023,Z1023⟩,⟨Z2034,(R Z5872 u126 126),Z2034,Z2034⟩,⟨(R u57 Z2928 57),(R Z6943 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z384,(R Z4266 u102 102),Z384,Z384⟩,⟨(R u86 Z1212 86),(R (R Z5366 u103 103) u112 112),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2233,Z6202,Z2233,Z2233⟩,⟨Z3093,(R Z7127 u64 64),Z3093,Z3093⟩⟩,⟨⟨Z599,(R Z4534 u103 103),Z599,Z599⟩,⟨(R u91 Z1430 91),Z5558,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2639,Z6462,Z2639,Z2639⟩,⟨Z3382,Z7301,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3726,(R (R Z7565 u47 47) u64 64),(R u65 Z27 65)⟩,⟨Z859,Z4928,Z859,Z859⟩,⟨(R Z1814 u103 103),(R (R Z5800 u112 112) u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2808 53),Z6781,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3886,(R Z7820 u47 47),(R u65 Z218 65)⟩,⟨(R u86 Z1114 86),(R (R Z5251 u102 102) u112 112),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R Z6018 u47 47),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u121 Z2944 121),Z6990,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4308 u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R Z5393 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2267,Z6274,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7179,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4608,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1553,Z5574,Z1553,Z1553⟩,⟨Z2672,(R Z6530 u64 64),Z2672,Z2672⟩,⟨Z3430,(R Z7391 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z7635,Z88⟩,⟨(R Z941 u27 27),Z4975,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1851 68),(R Z5832 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2878,Z6833,Z2878,Z2878⟩⟩,⟨⟨Z304,Z4098,Z304,Z304⟩,⟨Z1141,(R Z5295 u112 112),Z1141,Z1141⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6077,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u57 Z3000 57),Z7042,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z514 u27 27),Z4402,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1339 u94 94),Z5411,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2449 u103 103) u109 109) u112 112),Z6342,(R (R (R Z2449 u103 103) u109 109) u112 112),(R (R (R Z2449 u103 103) u109 109) u112 112)⟩,⟨Z3259,(R Z7214 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z717,(R (R Z4643 u109 109) u126 126),Z717,Z717⟩,⟨(R u91 Z1596 91),(R (R (R Z5661 u102 102) u103 103) u126 126),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2699,(R Z6628 u64 64),Z2699,Z2699⟩,⟨Z3501,Z7423,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3826,(R Z7677 u64 64),(R u4 Z154 4)⟩,⟨(R u4 Z984 4),(R Z5033 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1945 u46 46),Z5853,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2901,Z6902,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z345 4),Z4220,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1172,Z5334,Z1172,Z1172⟩,⟨(R Z2210 u47 47),Z6142,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3052,Z7080,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z560 4),(R Z4494 u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1387 91),(R Z5533 u103 103),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2560,Z6402,Z2560,Z2560⟩,⟨Z3331,Z7259,Z3331,Z3331⟩⟩,⟨⟨Z742,Z4682,Z742,Z742⟩,⟨Z1659,(R (R Z5696 u102 102) u126 126),Z1659,Z1659⟩,⟨(R u53 Z2724 53),(R Z6678 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3596,(R Z7458 u47 47),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3686,Z7501,(R u1 Z14 1)⟩,⟨(R u32 Z777 32),Z4719,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1761 u102 102),(R Z5743 u103 103),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u117 Z2752 117),Z6746,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z175,Z3874,Z7782,Z175⟩,⟨(R Z1044 u22 22),(R Z5223 u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2040,Z5962,Z2040,Z2040⟩,⟨(R u121 Z2932 121),Z6957,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4280,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u86 Z1224 86),(R Z5370 u103 103),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2238,(R Z6222 u47 47),Z2238,Z2238⟩,⟨Z3097,Z7146,Z3097,Z3097⟩⟩,⟨⟨(R Z624 u14 14),(R Z4540 u103 103),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1447,(R Z5562 u109 109),Z1447,Z1447⟩,⟨Z2659,Z6486,Z2659,Z2659⟩,⟨Z3390,(R Z7331 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R Z7577 u64 64),(R u65 Z31 65)⟩,⟨Z888,Z4938,Z888,Z888⟩,⟨Z1818,(R Z5812 u126 126),Z1818,Z1818⟩,⟨(R u53 Z2818 53),Z6791,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3950,(R Z7830 u47 47),(R (R Z249 u14 14) u22 22)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5263 u103 103),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u57 Z2095 57),(R Z6028 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),(R Z7008 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4376 u102 102),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u30 Z1300 30),(R Z5397 u112 112),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u106 Z2272 106),Z6294,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3211,Z7190,Z3211,Z3211⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4618,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u32 Z1561 32),Z5578,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2677,Z6578,Z2677,Z2677⟩,⟨Z3446,Z7402,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3786,(R Z7642 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z950,(R (R Z4991 u102 102) u103 103),Z950,Z950⟩,⟨(R u68 Z1859 68),(R (R Z5837 u109 109) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2884 u64 64),(R Z6862 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z315,Z4112,Z315,Z315⟩,⟨Z1151,Z5300,Z1151,Z1151⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z6092 u47 47),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u57 Z3011 57),Z7053,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u91 Z525 91),Z4412,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u91 Z1370 91),Z5416,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2453 u103 103) u109 109),Z6358,(R (R Z2453 u103 103) u109 109),(R (R Z2453 u103 103) u109 109)⟩,⟨Z3295,Z7227,Z3295,Z3295⟩⟩,⟨⟨(R Z730 u47 47),(R Z4649 u112 112),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R Z1603 u96 96),(R Z5676 u102 102),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2704,(R Z6644 u47 47),Z2704,Z2704⟩,⟨Z3536,(R Z7431 u47 47),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3830,(R Z7687 u64 64),(R u4 Z158 4)⟩,⟨(R u4 Z990 4),(R Z5039 u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,Z5857,Z1984,Z1984⟩,⟨Z2905,Z6911,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z352 4),Z4230,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1177,(R Z5338 u126 126),Z1177,Z1177⟩,⟨Z2216,(R Z6158 u47 47),Z2216,Z2216⟩,⟨(R Z3075 u64 64),Z7089,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4504 u102 102),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1391 91),(R Z5537 u103 103),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2585,Z6422,Z2585,Z2585⟩,⟨Z3351,(R Z7269 u47 47),Z3351,Z3351⟩⟩,⟨⟨Z746,Z4690,Z746,Z746⟩,⟨(R u65 Z1692 65),(R (R Z5705 u102 102) u126 126),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2729 53),(R Z6688 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3633,Z7466,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,Z7520,(R u1 Z18 1)⟩,⟨(R u78 Z786 78),Z4727,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1782,(R (R Z5748 u103 103) u126 126),Z1782,Z1782⟩,⟨(R u53 Z2758 53),Z6752,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3878,(R Z7790 u64 64),(R u1 Z187 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5228 u112 112),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2047,Z5978,Z2047,Z2047⟩,⟨(R u121 Z2936 121),(R Z6970 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4288 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5384,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2242,Z6234,Z2242,Z2242⟩,⟨Z3101,(R Z7157 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u78 Z631 78),(R Z4552 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1496 u94 94),(R Z5566 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2663,Z6502,Z2663,Z2663⟩,⟨Z3417,Z7347,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3739,Z7606,(R u4 (R u1 Z36 1) 4)⟩,⟨Z899,(R Z4950 u126 126),Z899,Z899⟩,⟨(R u4 Z1828 4),(R (R Z5817 u109 109) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2822 53),(R Z6817 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4060,(R Z7836 u64 64),(R u86 (R u78 Z262 78) 86)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5282,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6042,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2955 57),Z7025,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4386,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1312,(R Z5402 u112 112),Z1312,Z1312⟩,⟨(R u106 Z2284 106),Z6306,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7196,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z705,(R Z4626 u109 109),Z705,Z705⟩,⟨Z1568,(R Z5582 u126 126),Z1568,Z1568⟩,⟨Z2684,(R Z6598 u64 64),Z2684,Z2684⟩,⟨Z3471,Z7411,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3793,(R Z7659 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z961 91),(R (R Z5005 u103 103) u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u68 Z1864 68),(R Z5842 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2893,(R Z6877 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z330 u103 103),Z4120,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1158,(R Z5310 u126 126),Z1158,Z1158⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6102,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u121 Z3028 121),Z7069,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4416 u126 126),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1375 91),(R (R Z5524 u102 102) u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6377,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),Z7233,(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z734,(R Z4660 u112 112),Z734,Z734⟩,⟨(R u32 Z1611 32),(R (R (R Z5680 u102 102) u109 109) u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2710,Z6654,Z2710,Z2710⟩,⟨Z3543,Z7438,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,Z7706,(R u68 Z163 68)⟩,⟨(R u68 Z1006 68),(R Z5049 u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2000,(R Z5862 u126 126),Z2000,Z2000⟩,⟨Z2909,Z6920,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z366 68),Z4240,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1181,(R (R Z5355 u102 102) u109 109),Z1181,Z1181⟩,⟨Z2221,(R Z6168 u64 64),Z2221,Z2221⟩,⟨Z3084,Z7109,Z3084,Z3084⟩⟩,⟨⟨(R u68 Z581 68),(R Z4510 u102 102),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1407 32),(R Z5541 u103 103),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2607,(R Z6438 u47 47),Z2607,Z2607⟩,⟨Z3357,(R Z7280 u47 47),Z3357,Z3357⟩⟩,⟨⟨Z750,Z4695,Z750,Z750⟩,⟨Z1706,(R (R Z5718 u103 103) u112 112),Z1706,Z1706⟩,⟨(R u117 Z2738 117),(R (R Z6708 u47 47) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3641,(R Z7471 u47 47),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3671,(R Z7478 u64 64),(R u1 Z5 1)⟩,⟨Z755,(R Z4704 u126 126),Z755,Z755⟩,⟨Z1735,(R (R (R Z5725 u103 103) u109 109) u112 112),Z1735,Z1735⟩,⟨(R u117 Z2743 117),(R Z6730 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z168 68),Z3860,(R Z7720 u47 47),(R u68 Z168 68)⟩,⟨(R u68 Z1015 68),(R Z5197 u103 103),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2031,(R Z5868 u126 126),Z2031,Z2031⟩,⟨(R u57 Z2921 57),Z6934,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4252,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1205 u22 22),(R (R Z5361 u102 102) u126 126),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2228,Z6182,Z2228,Z2228⟩,⟨Z3089,Z7120,Z3089,Z3089⟩⟩,⟨⟨(R u68 Z590 68),(R Z4530 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1423 91),Z5555,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2623,Z6450,Z2623,Z2623⟩,⟨Z3376,(R Z7292 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3721,(R Z7551 u64 64),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),(R Z4732 u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,(R (R Z5794 u109 109) u126 126),Z1799,Z1799⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6763 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3883,(R Z7807 u64 64),(R u65 Z212 65)⟩,⟨(R u117 Z1069 117),(R Z5233 u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),Z6002,(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u121 Z2941 121),Z6984,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4302,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5390 u109 109) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2261,Z6262,Z2261,Z2261⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7172 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4602,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5571 u112 112),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2669,(R Z6522 u47 47),Z2669,Z2669⟩,⟨Z3425,(R Z7385 u47 47),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3760,(R (R Z7631 u47 47) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z917,(R Z4971 u109 109),Z917,Z917⟩,⟨(R u4 Z1837 4),(R Z5828 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2845 117),Z6827,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z301,(R Z4090 u109 109),(R Z7848 u64 64),Z301⟩,⟨Z1134,(R (R Z5290 u109 109) u126 126),Z1134,Z1134⟩,⟨(R u106 Z2164 106),Z6066,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2981 121),(R (R Z7035 u47 47) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4396 u112 112),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1336 u94 94),Z5408,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2320 u46 46),Z6326,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3247,Z7204,Z3247,Z3247⟩⟩,⟨⟨Z711,(R Z4640 u109 109),Z711,Z711⟩,⟨(R u91 Z1592 91),(R (R (R Z5656 u102 102) u103 103) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2694,(R Z6618 u47 47),Z2694,Z2694⟩,⟨Z3495,(R Z7420 u47 47),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3806,(R Z7672 u64 64),(R u4 Z151 4)⟩,⟨(R u4 Z978 4),Z5026,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R Z5850 u112 112) u126 126),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,⟨Z2898,(R Z6898 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z339 4),(R Z4206 u102 102),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1165,Z5331,Z1165,Z1165⟩,⟨Z2189,Z6126,Z2189,Z2189⟩,⟨(R u121 Z3039 121),Z7076,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4488 u102 102) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1384 91),(R Z5529 u102 102),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6394,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3321,(R Z7245 u47 47),Z3321,Z3321⟩⟩,⟨⟨Z739,Z4673,Z739,Z739⟩,⟨(R u32 (R u30 Z1620 30) 32),(R (R Z5687 u102 102) u112 112),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2717,(R Z6669 u64 64),Z2717,Z2717⟩,⟨Z3585,Z7454,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3682,(R Z7488 u64 64),(R u1 Z11 1)⟩,⟨(R u32 Z764 32),(R Z4714 u126 126),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1741,(R Z5738 u103 103),Z1741,Z1741⟩,⟨(R u117 Z2748 117),Z6736,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3866,(R Z7775 u64 64),(R u68 Z172 68)⟩,⟨(R u53 Z1036 53),Z5204,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2035,Z5895,Z2035,Z2035⟩,⟨(R u57 Z2929 57),(R Z6945 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z387,(R Z4268 u102 102),Z387,Z387⟩,⟨Z1215,(R Z5367 u103 103),Z1215,Z1215⟩,⟨Z2235,Z6206,Z2235,Z2235⟩,⟨Z3094,Z7139,Z3094,Z3094⟩⟩,⟨⟨Z615,(R Z4536 u103 103),Z615,Z615⟩,⟨Z1435,(R (R Z5559 u109 109) u112 112),Z1435,Z1435⟩,⟨Z2647,Z6470,Z2647,Z2647⟩,⟨Z3384,(R Z7304 u47 47),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R Z7566 u64 64),(R u65 Z28 65)⟩,⟨Z864,Z4932,Z864,Z864⟩,⟨Z1815,Z5804,Z1815,Z1815⟩,⟨(R u53 Z2809 53),Z6784,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3910,(R Z7822 u64 64),(R u65 Z219 65)⟩,⟨(R u86 Z1115 86),(R Z5255 u102 102),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6020 u47 47),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2945 121),(R Z6991 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z436,Z4310,Z436,Z436⟩,⟨Z1288,(R Z5394 u109 109),Z1288,Z1288⟩,⟨(R Z2268 u42 42),(R Z6284 u47 47),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7185 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4612,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u32 Z1555 32),(R Z5575 u126 126),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2673,(R Z6532 u64 64),Z2673,Z2673⟩,⟨Z3441,(R (R Z7396 u47 47) u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3776,Z7637,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z942 u27 27),Z4976,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1853 68),(R (R Z5833 u109 109) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2880 u64 64),Z6837,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z306,Z4100,Z306,Z306⟩,⟨Z1143,(R (R Z5296 u112 112) u126 126),Z1143,Z1143⟩,⟨(R u106 Z2171 106),Z6078,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3001 57),Z7045,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z515,Z4404,Z515,Z515⟩,⟨(R Z1340 u94 94),Z5412,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z6346 u64 64),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3260,Z7216,Z3260,Z3260⟩⟩,⟨⟨Z719,(R (R Z4644 u109 109) u126 126),Z719,Z719⟩,⟨(R u91 Z1597 91),(R (R Z5672 u102 102) u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2700,Z6630,Z2700,Z2700⟩,⟨Z3503,Z7425,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3827,(R Z7679 u47 47),(R u4 Z155 4)⟩,⟨(R u4 Z986 4),(R (R Z5034 u109 109) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1948 u46 46),Z5854,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2902,Z6905,Z2902,Z2902⟩⟩,⟨⟨(R u4 Z346 4),(R Z4224 u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1174,Z5335,Z1174,Z1174⟩,⟨(R Z2212 u47 47),Z6145,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3072,(R Z7081 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z561 4),(R Z4499 u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1388 91),(R (R Z5534 u103 103) u109 109),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2576,Z6406,Z2576,Z2576⟩,⟨Z3337,(R Z7262 u47 47),Z3337,Z3337⟩⟩,⟨⟨Z743,Z4683,Z743,Z743⟩,⟨(R u1 Z1663 1),(R (R Z5700 u102 102) u126 126),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2725 53),(R Z6680 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3613,Z7459,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3688,Z7510,(R u1 Z15 1)⟩,⟨(R u32 Z778 32),Z4720,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1765,(R Z5744 u103 103),Z1765,Z1765⟩,⟨(R u53 Z2754 53),(R Z6747 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3875,(R Z7784 u47 47),(R u1 Z176 1)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5224 u103 103),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2042,Z5966,Z2042,Z2042⟩,⟨(R u121 Z2933 121),(R Z6958 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4282 u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1233 u96 96),(R (R Z5371 u103 103) u126 126),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2239,(R Z6224 u47 47),Z2239,Z2239⟩,⟨Z3098,Z7147,Z3098,Z3098⟩⟩,⟨⟨(R u78 Z626 78),(R Z4544 u103 103),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u30 Z1450 30),(R Z5563 u109 109),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2660,(R Z6490 u64 64),Z2660,Z2660⟩,⟨Z3412,Z7334,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,Z7582,(R u65 Z32 65)⟩,⟨(R Z890 u22 22),(R Z4945 u112 112),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1822 4),(R Z5814 u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2819 53),(R Z6792 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3954,(R (R Z7831 u47 47) u64 64),(R Z250 u14 14)⟩,⟨(R u86 Z1125 86),(R Z5264 u103 103),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u57 Z2100 57),Z6030,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2950 57),(R Z7015 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4378 u103 103),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1302,(R Z5398 u112 112),Z1302,Z1302⟩,⟨Z2276,Z6298,Z2276,Z2276⟩,⟨(R (R Z3232 u47 47) u64 64),Z7191,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4620,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u32 Z1562 32),(R Z5579 u126 126),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2679,Z6582,Z2679,Z2679⟩,⟨Z3462,Z7403,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3787,Z7654,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u91 Z952 91),(R Z4993 u102 102),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1860 68),(R Z5838 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2885 u64 64),(R Z6868 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z321,(R Z4114 u126 126),Z321,Z321⟩,⟨Z1153,Z5303,Z1153,Z1153⟩,⟨(R u106 Z2176 106),Z6094,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3013 57),Z7062,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4413 u126 126),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1372 91),(R Z5417 u126 126),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2472,Z6366,Z2472,Z2472⟩,⟨(R (R Z3311 u112 112) u126 126),Z7229,(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨(R Z731 u47 47),(R Z4653 u112 112),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5677 u102 102),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2705,Z6646,Z2705,Z2705⟩,⟨Z3538,Z7432,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3831,Z7699,(R u68 Z160 68)⟩,⟨(R u68 Z999 68),(R (R Z5040 u112 112) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1990,(R Z5858 u126 126),Z1990,Z1990⟩,⟨Z2906,(R Z6914 u47 47),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z353 4),Z4234,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1178,Z5339,Z1178,Z1178⟩,⟨Z2217,(R Z6160 u47 47),Z2217,Z2217⟩,⟨(R Z3077 u64 64),Z7093,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4505 u102 102) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1392 91),(R Z5538 u103 103),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2599,Z6425,Z2599,Z2599⟩,⟨Z3352,Z7270,Z3352,Z3352⟩⟩,⟨⟨Z747,Z4691,Z747,Z747⟩,⟨(R u65 Z1698 65),(R Z5706 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2735 53),(R Z6702 u47 47),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3635,(R Z7467 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,Z7533,(R u65 Z20 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z4728,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1787,(R (R Z5750 u103 103) u126 126),Z1787,Z1787⟩,⟨(R u53 Z2759 53),Z6753,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3879,(R (R Z7795 u47 47) u64 64),(R u65 Z202 65)⟩,⟨(R u117 Z1062 117),Z5229,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2050,Z5982,Z2050,Z2050⟩,⟨(R u121 Z2937 121),Z6973,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4291,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),Z5386,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2247,Z6238,Z2247,Z2247⟩,⟨Z3102,(R Z7160 u47 47),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z633 78),(R Z4592 u109 109),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1497 u94 94),(R Z5567 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2665,Z6506,Z2665,Z2665⟩,⟨Z3418,(R Z7352 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3741,(R Z7617 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z901 86),Z4951,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1831 4),(R (R Z5820 u109 109) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2833 117),Z6818,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z4068,(R Z7840 u47 47),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1129,(R Z5283 u126 126),Z1129,Z1129⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6046,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2974 121),(R Z7026 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4387,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1316,Z5404,Z1316,Z1316⟩,⟨(R Z2293 u112 112),Z6314,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3237 u47 47),Z7197,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z706,(R Z4628 u109 109),Z706,Z706⟩,⟨Z1569,Z5583,Z1569,Z1569⟩,⟨Z2690,(R Z6600 u64 64),Z2690,Z2690⟩,⟨Z3488,Z7412,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3794,Z7661,(R u4 Z145 4)⟩,⟨Z966,(R Z5007 u103 103),Z966,Z966⟩,⟨Z1871,(R Z5843 u112 112),Z1871,Z1871⟩,⟨Z2894,(R (R Z6882 u47 47) u64 64),Z2894,Z2894⟩⟩,⟨⟨(R Z332 u103 103),Z4192,(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1160,Z5311,Z1160,Z1160⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6106,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7070,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z541,Z4420,Z541,Z541⟩,⟨(R u91 Z1376 91),(R (R Z5525 u102 102) u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6378,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R Z3315 u96 96) u112 112),(R Z7235 u47 47),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z735,(R (R Z4665 u112 112) u126 126),Z735,Z735⟩,⟨(R u32 Z1612 32),(R (R Z5681 u102 102) u109 109),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2713,(R Z6661 u47 47),Z2713,Z2713⟩,⟨Z3546,(R Z7441 u47 47),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3840,Z7710,(R u68 Z164 68)⟩,⟨(R u68 Z1008 68),(R Z5052 u126 126),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2001 u47 47),(R Z5864 u126 126),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2910,Z6923,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z367 68),Z4243,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1182,(R (R Z5356 u102 102) u112 112),Z1182,Z1182⟩,⟨Z2222,Z6170,Z2222,Z2222⟩,⟨Z3085,Z7110,Z3085,Z3085⟩⟩,⟨⟨(R u68 Z583 68),(R Z4512 u102 102),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1409,(R Z5551 u109 109),Z1409,Z1409⟩,⟨Z2608,(R Z6440 u47 47),Z2608,Z2608⟩,⟨Z3359,(R Z7282 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z751,Z4696,Z751,Z751⟩,⟨Z1712,(R Z5719 u103 103),Z1712,Z1712⟩,⟨(R u117 Z2739 117),(R Z6710 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3642,(R Z7473 u64 64),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,(R Z7480 u47 47),(R u1 Z8 1)⟩,⟨Z756,Z4708,Z756,Z756⟩,⟨(R Z1736 u42 42),(R (R Z5728 u103 103) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2744 117),Z6731,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z169 68),Z3861,Z7721,(R u68 Z169 68)⟩,⟨(R u68 Z1016 68),(R Z5200 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2032,(R Z5869 u126 126),Z2032,Z2032⟩,⟨(R u57 Z2922 57),Z6937,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4258,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u86 Z1209 86),(R Z5362 u102 102),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2230,Z6186,Z2230,Z2230⟩,⟨Z3090,Z7122,Z3090,Z3090⟩⟩,⟨⟨(R u68 Z592 68),(R Z4532 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1424 91),Z5556,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2634,Z6458,Z2634,Z2634⟩,⟨Z3378,Z7295,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,(R Z7554 u47 47),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4923,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1805,(R Z5795 u109 109),Z1805,Z1805⟩,⟨Z2806,(R Z6778 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z213 65),Z3884,(R (R Z7816 u47 47) u64 64),(R u65 Z213 65)⟩,⟨(R u86 Z1103 86),Z5234,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),Z6006,(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u121 Z2942 121),Z6986,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4303,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5391 u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2264 u42 42),Z6266,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7173,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4604,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u30 Z1507 30),Z5572,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2670,(R Z6524 u47 47),Z2670,Z2670⟩,⟨Z3427,Z7386,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3761,(R Z7632 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z938 u27 27),(R Z4972 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1838 4),(R (R Z5830 u109 109) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2847 117),(R Z6828 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z302,(R Z4092 u109 109),(R (R Z7852 u47 47) u64 64),Z302⟩,⟨Z1135,(R Z5292 u112 112),Z1135,Z1135⟩,⟨(R u106 Z2166 106),Z6070,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7036 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4398,(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R Z1337 u94 94),Z5409,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2446,Z6330,Z2446,Z2446⟩,⟨Z3257,Z7207,Z3257,Z3257⟩⟩,⟨⟨Z713,(R (R Z4641 u109 109) u126 126),Z713,Z713⟩,⟨Z1593,(R (R Z5657 u102 102) u103 103),Z1593,Z1593⟩,⟨Z2697,Z6622,Z2697,Z2697⟩,⟨Z3498,Z7421,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3808,(R Z7675 u47 47),(R u4 Z152 4)⟩,⟨(R u4 Z980 4),(R Z5027 u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1931,(R Z5851 u112 112),Z1931,Z1931⟩,⟨Z2899,(R Z6900 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z340 4),(R Z4212 u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1167,(R Z5332 u109 109),Z1167,Z1167⟩,⟨Z2191,Z6134,Z2191,Z2191⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7077,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4490 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1385 91),(R (R Z5530 u102 102) u126 126),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6398 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3323,Z7246,Z3323,Z3323⟩⟩,⟨⟨Z740,Z4674,Z740,Z740⟩,⟨(R u32 Z1623 32),(R (R (R Z5691 u102 102) u112 112) u126 126),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2718,(R Z6670 u64 64),Z2718,Z2718⟩,⟨Z3586,Z7455,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,Z7495,(R u1 Z12 1)⟩,⟨(R u32 Z766 32),(R Z4716 u126 126),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u106 Z1746 106),(R Z5740 u103 103),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u117 Z2750 117),Z6740,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3868,Z7777,(R u68 Z173 68)⟩,⟨(R u53 Z1038 53),Z5205,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2038,Z5954,Z2038,Z2038⟩,⟨(R u121 Z2930 121),Z6948,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4272 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1218,(R Z5368 u103 103),Z1218,Z1218⟩,⟨Z2236,Z6210,Z2236,Z2236⟩,⟨Z3095,Z7140,Z3095,Z3095⟩⟩,⟨⟨(R Z620 u14 14),(R Z4538 u103 103),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1436,(R Z5560 u109 109),Z1436,Z1436⟩,⟨Z2649,Z6474,Z2649,Z2649⟩,⟨Z3385,(R Z7306 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,Z7567,(R u65 Z29 65)⟩,⟨(R Z885 u22 22),(R Z4935 u126 126),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1816 u103 103),(R Z5805 u126 126),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2810 53),Z6785,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z225,(R Z3930 u103 103),(R Z7824 u47 47),Z225⟩,⟨(R u86 Z1118 86),(R (R Z5256 u102 102) u126 126),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R (R Z2082 u102 102) u112 112),Z6022,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z2946,Z7003,Z2946,Z2946⟩⟩,⟨⟨Z440,Z4312,Z440,Z440⟩,⟨(R u30 Z1294 30),(R (R Z5395 u109 109) u126 126),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u106 Z2270 106),Z6286,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7187 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4614 u126 126),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u32 Z1556 32),Z5576,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2674,Z6570,Z2674,Z2674⟩,⟨Z3443,(R Z7397 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3778,(R Z7640 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z943 u27 27),(R Z4977 u126 126),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1854 68),(R (R Z5835 u109 109) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2881 u64 64),(R Z6838 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z307,Z4106,Z307,Z307⟩,⟨Z1146,(R Z5297 u112 112),Z1146,Z1146⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6082,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u57 Z3002 57),Z7048,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4406,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1368 91),(R Z5413 u126 126),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u112 112),(R Z6348 u64 64),(R (R (R Z2451 u103 103) u109 109) u112 112),(R (R (R Z2451 u103 103) u109 109) u112 112)⟩,⟨Z3261,(R Z7224 u47 47),Z3261,Z3261⟩⟩,⟨⟨Z722,(R Z4646 u109 109),Z722,Z722⟩,⟨(R u91 Z1598 91),(R (R Z5673 u102 102) u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2701,Z6634,Z2701,Z2701⟩,⟨Z3505,Z7426,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3828,(R Z7681 u64 64),(R u4 Z156 4)⟩,⟨(R u4 Z987 4),(R Z5036 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1949 u46 46),(R Z5855 u126 126),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2903,Z6908,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z347 4),(R Z4226 u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1175,Z5336,Z1175,Z1175⟩,⟨Z2213,Z6146,Z2213,Z2213⟩,⟨(R Z3073 u64 64),Z7084,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4500 u102 102),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1389 91),(R (R Z5535 u103 103) u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2581,Z6414,Z2581,Z2581⟩,⟨Z3339,(R Z7264 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z744,(R Z4686 u126 126),Z744,Z744⟩,⟨(R u1 Z1672 1),(R Z5701 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u53 Z2726 53),Z6682,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3619,(R Z7460 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R Z7511 u64 64),(R u1 Z16 1)⟩,⟨(R Z780 u14 14),(R Z4724 u126 126),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1771,(R (R Z5745 u103 103) u126 126),Z1771,Z1771⟩,⟨(R u53 Z2755 53),Z6749,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3876,(R Z7786 u64 64),(R u1 Z180 1)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5226,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2044,Z5970,Z2044,Z2044⟩,⟨(R u121 Z2934 121),Z6965,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4284 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5382 u109 109),Z1235,Z1235⟩,⟨Z2240,Z6226,Z2240,Z2240⟩,⟨Z3099,(R Z7151 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4546 u103 103) u126 126),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1473,(R (R Z5564 u109 109) u126 126),Z1473,Z1473⟩,⟨Z2661,(R Z6492 u64 64),Z2661,Z2661⟩,⟨Z3413,Z7337,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,Z7586,(R u65 Z33 65)⟩,⟨(R u86 Z895 86),Z4946,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1825 4),Z5815,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2820 53),Z6795,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3958,(R Z7832 u64 64),(R (R Z254 u14 14) u22 22)⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R Z5266 u103 103) u126 126),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u57 Z2102 57),Z6034,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2951 57),(R Z7021 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4380 u103 103),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u30 Z1305 30),(R Z5399 u112 112),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2278,Z6302,Z2278,Z2278⟩,⟨(R Z3233 u64 64),Z7193,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4622 u109 109) u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u32 Z1563 32),Z5580,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2680,(R Z6592 u47 47),Z2680,Z2680⟩,⟨Z3465,Z7405,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3789,Z7655,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z954 91),(R (R Z4995 u102 102) u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1862 68),(R Z5839 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2890,(R Z6871 u47 47),Z2890,Z2890⟩⟩,⟨⟨Z328,(R Z4116 u126 126),Z328,Z328⟩,⟨Z1154,(R Z5305 u126 126),Z1154,Z1154⟩,⟨(R u106 Z2177 106),(R Z6098 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3026 121),(R Z7067 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4414 u126 126),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1373 91),(R (R Z5521 u102 102) u103 103),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6370,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3312 u96 96) u126 126),Z7230,(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨Z732,(R Z4656 u112 112),Z732,Z732⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R Z5678 u102 102) u126 126),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2706,(R Z6650 u64 64),Z2706,Z2706⟩,⟨Z3540,(R Z7433 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3833,(R Z7702 u47 47),(R u68 Z161 68)⟩,⟨(R u68 Z1002 68),Z5044,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1998 u47 47),(R Z5860 u126 126),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2907,(R Z6916 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z361 68),Z4236,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1179,(R (R Z5352 u102 102) u103 103),Z1179,Z1179⟩,⟨Z2219,Z6162,Z2219,Z2219⟩,⟨(R Z3078 u64 64),Z7096,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4506 u102 102) u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1393 91),(R Z5539 u103 103),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2601,Z6426,Z2601,Z2601⟩,⟨Z3353,(R Z7275 u47 47),Z3353,Z3353⟩⟩,⟨⟨Z748,Z4692,Z748,Z748⟩,⟨(R u65 Z1700 65),(R (R Z5707 u102 102) u126 126),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2736 53),(R Z6704 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3637,Z7468,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R Z7538 u64 64),(R u65 Z21 65)⟩,⟨Z811,(R Z4729 u126 126),Z811,Z811⟩,⟨Z1788,(R (R Z5752 u103 103) u126 126),Z1788,Z1788⟩,⟨(R u53 Z2761 53),Z6756,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3880,(R Z7796 u64 64),(R u65 Z206 65)⟩,⟨(R u117 Z1064 117),Z5230,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2053,Z5986,Z2053,Z2053⟩,⟨(R u121 Z2938 121),Z6976,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4293,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z5387,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,Z6242,Z2248,Z2248⟩,⟨Z3103,(R Z7162 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z637,(R Z4594 u112 112),Z637,Z637⟩,⟨(R Z1498 u94 94),(R Z5568 u112 112),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2666,Z6509,Z2666,Z2666⟩,⟨Z3420,Z7364,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3756,(R Z7620 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z905,(R Z4967 u102 102),Z905,Z905⟩,⟨(R u4 Z1833 4),(R (R (R Z5821 u109 109) u112 112) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2834 117),Z6820,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z281,(R Z4074 u102 102),(R (R Z7841 u47 47) u64 64),Z281⟩,⟨Z1130,(R (R Z5285 u109 109) u112 112),Z1130,Z1130⟩,⟨(R u121 Z2123 121),Z6050,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7028 u47 47),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4388,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1328,Z5405,Z1328,Z1328⟩,⟨(R (R Z2316 u46 46) u47 47),Z6316,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3243,(R Z7199 u47 47),Z3243,Z3243⟩⟩,⟨⟨Z707,(R Z4632 u109 109),Z707,Z707⟩,⟨Z1573,(R Z5584 u126 126),Z1573,Z1573⟩,⟨Z2691,Z6602,Z2691,Z2691⟩,⟨Z3489,Z7414,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3799,Z7665,(R u4 Z146 4)⟩,⟨Z970,(R Z5009 u103 103),Z970,Z970⟩,⟨(R u53 Z1874 53),(R (R Z5845 u112 112) u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2895,(R Z6883 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R Z333 u103 103),Z4197,(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1161,(R Z5312 u126 126),Z1161,Z1161⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6110,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R u121 Z3036 121),Z7071,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z546,(R (R Z4472 u102 102) u103 103),Z546,Z546⟩,⟨(R u91 Z1377 91),(R Z5526 u102 102),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6379,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),(R Z7237 u64 64),(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z736,(R (R Z4666 u112 112) u126 126),Z736,Z736⟩,⟨(R u32 Z1614 32),(R (R Z5683 u102 102) u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2714,(R Z6662 u47 47),Z2714,Z2714⟩,⟨Z3550,Z7442,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3854,Z7712,(R u68 Z165 68)⟩,⟨(R u68 Z1010 68),(R Z5054 u126 126),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2002 u47 47),Z5865,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2911,(R Z6929 u47 47),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z371 68),Z4244,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1187 32),(R Z5357 u102 102),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2223,Z6174,Z2223,Z2223⟩,⟨Z3086,Z7112,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z586 68),(R Z4520 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1412 32),(R Z5552 u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2610,Z6442,Z2610,Z2610⟩,⟨Z3372,(R Z7286 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z752,Z4700,Z752,Z752⟩,⟨Z1715,(R Z5720 u103 103),Z1715,Z1715⟩,⟨(R u117 Z2740 117),(R Z6712 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3644,Z7474,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R Z7482 u64 64),(R u1 Z9 1)⟩,⟨Z757,Z4710,Z757,Z757⟩,⟨(R Z1738 u42 42),(R (R (R Z5730 u103 103) u109 109) u126 126),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2745 117),Z6733,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3862,(R Z7722 u64 64),(R u68 Z170 68)⟩,⟨Z1018,Z5202,Z1018,Z1018⟩,⟨Z2033,(R Z5871 u126 126),Z2033,Z2033⟩,⟨(R u57 Z2926 57),Z6940,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4260,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u86 Z1211 86),(R Z5364 u103 103),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2232,Z6190,Z2232,Z2232⟩,⟨Z3091,Z7126,Z3091,Z3091⟩⟩,⟨⟨Z595,(R Z4533 u103 103),Z595,Z595⟩,⟨(R u91 Z1429 91),(R Z5557 u126 126),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2635,Z6460,Z2635,Z2635⟩,⟨Z3380,Z7298,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,(R Z7556 u64 64),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),(R Z4926 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u103 103),(R Z5796 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2807 53),Z6779,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3885,(R Z7817 u64 64),(R u65 Z214 65)⟩,⟨(R u86 Z1105 86),(R Z5249 u102 102),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6010,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u121 Z2943 121),(R Z6989 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4306 u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5392 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2266 u42 42),Z6270,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7177,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4606,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5573,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2671,Z6526,Z2671,Z2671⟩,⟨Z3428,(R Z7387 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3762,Z7634,(R u68 (R u65 Z65 65) 68)⟩,⟨Z940,Z4974,Z940,Z940⟩,⟨(R u68 Z1848 68),(R Z5831 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2859,Z6831,Z2859,Z2859⟩⟩,⟨⟨Z303,(R Z4096 u112 112),Z303,Z303⟩,⟨Z1137,(R Z5293 u112 112),Z1137,Z1137⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6074,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z2999,Z7038,Z2999,Z2999⟩⟩,⟨⟨Z493,Z4400,Z493,Z493⟩,⟨Z1338,(R Z5410 u126 126),Z1338,Z1338⟩,⟨(R (R (R Z2448 u103 103) u109 109) u112 112),(R Z6340 u47 47),(R (R (R Z2448 u103 103) u109 109) u112 112),(R (R (R Z2448 u103 103) u109 109) u112 112)⟩,⟨Z3258,Z7213,Z3258,Z3258⟩⟩,⟨⟨Z716,(R (R Z4642 u109 109) u126 126),Z716,Z716⟩,⟨Z1595,(R (R Z5660 u102 102) u103 103),Z1595,Z1595⟩,⟨Z2698,(R Z6626 u64 64),Z2698,Z2698⟩,⟨Z3500,(R Z7422 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3823,Z7676,(R u4 Z153 4)⟩,⟨(R u4 Z982 4),(R (R Z5029 u109 109) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1937,(R (R Z5852 u112 112) u126 126),Z1937,Z1937⟩,⟨Z2900,Z6901,Z2900,Z2900⟩⟩,⟨⟨(R u4 Z341 4),Z4218,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1169,(R Z5333 u112 112),Z1169,Z1169⟩,⟨Z2198,Z6138,Z2198,Z2198⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7079 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4493 u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1386 91),(R Z5531 u102 102),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6400 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3325,(R Z7247 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z741,Z4676,Z741,Z741⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5695 u102 102),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z6672 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3591,Z7456,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3684,(R Z7500 u64 64),(R u1 Z13 1)⟩,⟨(R u32 Z768 32),Z4718,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u106 Z1752 106),(R (R Z5741 u103 103) u126 126),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u117 Z2751 117),Z6741,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3873,(R Z7781 u64 64),(R u68 Z174 68)⟩,⟨(R u53 Z1039 53),(R Z5206 u126 126),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2039,Z5958,Z2039,Z2039⟩,⟨(R u121 Z2931 121),Z6953,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4278,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u86 Z1221 86),(R Z5369 u103 103),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2237,Z6214,Z2237,Z2237⟩,⟨Z3096,(R Z7144 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R Z621 u14 14),(R Z4539 u103 103),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1446 u96 96),(R Z5561 u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2658,(R Z6484 u47 47),Z2658,Z2658⟩,⟨Z3386,Z7314,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,Z7576,(R u65 Z30 65)⟩,⟨(R Z887 u22 22),Z4936,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1817 u103 103),(R Z5809 u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2817 53),Z6787,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z228,Z3938,(R Z7826 u64 64),Z228⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z5261 u103 103) u112 112),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨Z2083,(R Z6026 u64 64),Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z7006 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4374 u102 102),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u30 Z1299 30),(R Z5396 u109 109),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u106 Z2271 106),(R Z6290 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7189,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4616 u126 126),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1557 32),Z5577,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2675,Z6577,Z2675,Z2675⟩,⟨Z3445,Z7400,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3780,Z7641,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z948 91),Z4978,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1857 68),(R Z5836 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2883 u64 64),(R Z6855 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z309,Z4108,Z309,Z309⟩,⟨Z1150,Z5299,Z1150,Z1150⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z6090 u47 47),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u57 Z3010 57),(R Z7052 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z518 u27 27),Z4408,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u91 Z1369 91),(R Z5415 u126 126),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2452 u103 103) u112 112),Z6350,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3263,(R Z7226 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z729 u47 47),(R Z4648 u109 109),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1599,(R Z5674 u102 102),Z1599,Z1599⟩,⟨Z2703,(R Z6642 u47 47),Z2703,Z2703⟩,⟨Z3521,Z7428,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3829,(R (R Z7686 u47 47) u64 64),(R u4 Z157 4)⟩,⟨(R u4 Z989 4),(R Z5038 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1981,Z5856,Z1981,Z1981⟩,⟨Z2904,Z6909,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z351 4),(R Z4228 u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1176,Z5337,Z1176,Z1176⟩,⟨(R Z2215 u47 47),Z6150,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3074 u64 64),Z7087,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4502 u102 102),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1390 91),(R Z5536 u103 103),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2582,Z6418,Z2582,Z2582⟩,⟨Z3341,Z7266,Z3341,Z3341⟩⟩,⟨⟨Z745,(R Z4688 u126 126),Z745,Z745⟩,⟨(R u65 Z1689 65),(R (R Z5703 u102 102) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2728 53),(R Z6686 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3620,Z7462,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,Z7516,(R u1 Z17 1)⟩,⟨(R u78 Z785 78),Z4726,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1773,(R Z5747 u103 103),Z1773,Z1773⟩,⟨(R u53 Z2756 53),Z6750,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3877,(R Z7788 u47 47),(R u1 Z186 1)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5227 u109 109),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2046,Z5974,Z2046,Z2046⟩,⟨(R u121 Z2935 121),(R Z6968 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4287 u112 112),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1242 57),(R Z5383 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,(R Z6232 u64 64),Z2241,Z2241⟩,⟨Z3100,(R Z7155 u47 47),Z3100,Z3100⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4548 u103 103) u126 126),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1495 u94 94),(R Z5565 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2662,Z6498,Z2662,Z2662⟩,⟨Z3415,(R Z7342 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R Z7604 u64 64),(R u65 Z34 65)⟩,⟨(R u86 Z897 86),Z4949,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1827 4),(R Z5816 u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2821 53),(R Z6805 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u86 Z257 86),Z4056,(R Z7834 u47 47),(R u86 Z257 86)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5278 u112 112),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6038,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2953 57),(R Z7024 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4385,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u30 Z1307 30),(R (R Z5401 u112 112) u126 126),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u106 Z2282 106),Z6304,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7194,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4624 u109 109) u112 112),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1567,Z5581,Z1567,Z1567⟩,⟨Z2681,Z6594,Z2681,Z2681⟩,⟨Z3470,Z7409,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3791,(R Z7657 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z958 91),(R (R Z5000 u102 102) u126 126),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1863 68),(R (R Z5841 u112 112) u126 126),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2892,(R Z6873 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R Z329 u103 103),Z4118,(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1157,(R Z5308 u126 126),Z1157,Z1157⟩,⟨(R u106 Z2178 106),(R Z6100 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z3027 121),Z7068,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4415 u126 126),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1374 91),(R Z5523 u102 102),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6374,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),Z7232,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z733,(R Z4658 u112 112),Z733,Z733⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5679 u102 102),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2709,(R Z6652 u64 64),Z2709,Z2709⟩,⟨Z3542,Z7435,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3835,(R Z7704 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1004 68),(R Z5045 u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1999 u47 47),Z5861,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2908,Z6917,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z365 68),Z4238,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1180,(R Z5354 u102 102),Z1180,Z1180⟩,⟨Z2220,(R Z6166 u64 64),Z2220,Z2220⟩,⟨Z3083,Z7107,Z3083,Z3083⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4508 u102 102) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1394,(R (R Z5540 u103 103) u126 126),Z1394,Z1394⟩,⟨Z2602,Z6430,Z2602,Z2602⟩,⟨Z3355,(R Z7277 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z749,Z4694,Z749,Z749⟩,⟨(R u65 Z1703 65),(R (R Z5717 u103 103) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2737 117),(R (R Z6706 u47 47) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3639,Z7469,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,Z7540,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R Z4730 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1789,(R (R Z5789 u109 109) u112 112),Z1789,Z1789⟩,⟨(R u117 Z2780 117),(R Z6761 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3881,Z7797,(R u65 Z207 65)⟩,⟨(R u117 Z1065 117),Z5231,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2055,Z5994,Z2055,Z2055⟩,⟨(R u121 Z2939 121),(R Z6981 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4296,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z5388 u126 126),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2249,Z6250,Z2249,Z2249⟩,⟨Z3104,(R Z7166 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z639,(R Z4596 u112 112),Z639,Z639⟩,⟨Z1499,(R Z5569 u112 112),Z1499,Z1499⟩,⟨Z2667,Z6510,Z2667,Z2667⟩,⟨Z3422,(R Z7367 u47 47),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3758,(R Z7622 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z908 86),(R Z4968 u103 103),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1834 4),(R Z5825 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2836 117),Z6821,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z290,(R Z4080 u103 103),(R Z7842 u64 64),Z290⟩,⟨Z1131,(R Z5288 u109 109),Z1131,Z1131⟩,⟨(R u121 Z2125 121),Z6054,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2976 121),(R Z7030 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4392 u109 109),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1329,(R Z5406 u126 126),Z1329,Z1329⟩,⟨(R (R Z2318 u46 46) u47 47),Z6318,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3244,Z7200,Z3244,Z3244⟩⟩,⟨⟨Z708,(R Z4634 u109 109),Z708,Z708⟩,⟨(R u91 Z1590 91),Z5585,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2692,Z6606,Z2692,Z2692⟩,⟨Z3491,Z7416,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3801,(R Z7666 u64 64),(R u4 Z147 4)⟩,⟨(R u4 Z973 4),(R (R Z5010 u103 103) u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),(R Z5846 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2896,Z6886,Z2896,Z2896⟩⟩,⟨⟨Z334,Z4199,Z334,Z334⟩,⟨Z1163,(R Z5328 u102 102),Z1163,Z1163⟩,⟨(R u106 Z2182 106),Z6114,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z3037 121),Z7073,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4478 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1379 91),(R Z5527 u102 102),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6382,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3317,Z7240,Z3317,Z3317⟩⟩,⟨⟨Z737,(R (R Z4668 u112 112) u126 126),Z737,Z737⟩,⟨(R u32 (R u30 Z1617 30) 32),(R (R Z5684 u102 102) u109 109),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2715,(R Z6664 u47 47),Z2715,Z2715⟩,⟨Z3566,(R Z7443 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3858,Z7713,(R u68 Z166 68)⟩,⟨(R u68 Z1012 68),(R Z5056 u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2003 u47 47),(R Z5866 u126 126),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2914 57),(R Z6931 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4246 u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1191 32),(R Z5359 u102 102),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2224,Z6176,Z2224,Z2224⟩,⟨Z3087,Z7116,Z3087,Z3087⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4524 u103 103) u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1418 u27 27),Z5553,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2611,(R Z6446 u64 64),Z2611,Z2611⟩,⟨Z3373,(R Z7290 u47 47),Z3373,Z3373⟩⟩,⟨⟨Z753,(R Z4701 u126 126),Z753,Z753⟩,⟨Z1724,(R Z5722 u103 103),Z1724,Z1724⟩,⟨(R u117 Z2741 117),Z6716,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3647,(R Z7476 u47 47),Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31387 ok31387)
