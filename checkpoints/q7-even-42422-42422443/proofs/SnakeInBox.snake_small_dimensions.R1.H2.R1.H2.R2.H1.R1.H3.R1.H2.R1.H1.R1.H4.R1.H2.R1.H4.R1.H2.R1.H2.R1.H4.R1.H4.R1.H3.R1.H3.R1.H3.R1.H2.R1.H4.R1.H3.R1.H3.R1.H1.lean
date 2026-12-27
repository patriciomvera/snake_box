import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s22609 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 8486322024707362447494) (lf 8265105217603160948794) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047028805) (lf 1022424880169648188) (lf 7047028805) (lf 7047028805)) (lf 2056363)) (node (node (lf 13624254603) (lf 1144037459110920199) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 1026933972792016974) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523155985) (lf 6789149493632830849036) (lf 44535523155985) (lf 44535523155985)) (lf 2023543)) (node (node (lf 10182981044251920580612) (lf 981902372551442460) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091735) (lf 1144039658134372452) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696388745191374874) (lf 7969849205141493235732) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3227913)) (node (node (lf 51131384569877) (lf 9371783754641110941742) (lf 51131384569877) (lf 51131384569877)) (node (lf 12819292335) (lf 1022438071759241238) (lf 12819292335) (lf 12819292335)) (node (lf 6510288977) (lf 7305766425083811184672) (lf 6510288977) (lf 6510288977)) (lf 3162439))) (node (node (node (lf 1597579) (lf 139646432673799) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 1135009369001230394) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 1044959921273897028) (lf 6107537483) (lf 6107537483)) (lf 2089199)) (node (node (lf 918813498284261508) (lf 1144052852273938437) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715618958) (lf 1135030259721961556) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107603027) (lf 7969930265536739541004) (lf 6107603027) (lf 6107603027)) (lf 16577650871)) (node (node (lf 5972893719) (lf 1144037459110920220) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 1022421578413490188) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 6936804516513626652694) (lf 51133398294557) (lf 51133398294557)) (lf 3162391)) (node (node (lf 12819062935) (lf 963865985822670894) (lf 12819062935) (lf 12819062935)) (node (lf 4094107681) (lf 1022421579755667488) (lf 4094107681) (lf 4094107681)) (node (lf 843875) (lf 8560280132286187012132) (lf 843875) (lf 843875)) (lf 3473749))) (node (node (node (lf 581639) (lf 1144014369970962486) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 8486466156383682871372) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947140) (lf 5903624713299868942348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 958563)) (node (node (lf 2214731789) (lf 1144014369366392860) (lf 2214731789) (lf 2214731789)) (node (lf 1499315) (lf 9371954913417183887446) (lf 1499315) (lf 1499315)) (node (lf 12618104419557713788950) (lf 7969786151448175050766) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8389369917)) (node (node (lf 14564139161) (lf 837764096744439852) (lf 14564139161) (lf 14564139161)) (node (lf 1548349) (lf 1130507969604599822) (lf 1548349) (lf 1548349)) (node (lf 139103322218701) (lf 7969786158045244817434) (lf 139103322218701) (lf 139103322218701)) (lf 3260709)) (node (node (lf 10625756950164750401552) (lf 927841586850152502) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8338874188302428700867) (lf 1044959919126413348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 8117423179721670639676) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375461))) (node (node (node (lf 1384581) (lf 139646903238740) (lf 1384581) (lf 1384581)) (node (lf 103915460059277) (lf 963883575726997582) (lf 103915460059277) (lf 103915460059277)) (node (lf 990906280989720716) (lf 6789095450437302304780) (lf 990906280989720716) (lf 990906280989720716)) (lf 2023603)) (node (node (lf 1204243) (lf 1035940071326973980) (lf 1204243) (lf 1204243)) (node (lf 16443220133) (lf 1135026961187274842) (lf 16443220133) (lf 16443220133)) (node (lf 53332287332425) (lf 6493974571253223391252) (lf 53332287332425) (lf 53332287332425)) (lf 1040505)) (node (node (lf 33537319477275) (lf 9371927868729675431980) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228341815) (lf 1022435872601735188) (lf 4228341815) (lf 4228341815)) (node (lf 17114554583) (lf 6789149504627947126816) (lf 17114554583) (lf 17114554583)) (lf 3178809)) (node (node (lf 15369347237) (lf 9371972910223507357750) (lf 15369347237) (lf 15369347237)) (node (lf 98530627489893313900199942) (lf 1022424879364341808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15638241481) (lf 3391859)))) (node (node (node (node (lf 286731) (lf 3539327) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 8265123232001670463546) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 1022438074309378108) (lf 13490512069) (lf 13490512069)) (lf 7315693645)) (node (node (lf 11476885643) (lf 125353252028516) (lf 11476885643) (lf 11476885643)) (node (lf 105015240155303) (lf 981902372551442516) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027448525) (lf 7231916387398939181068) (lf 14027448525) (lf 14027448525)) (lf 8121147447)) (node (node (lf 10256777027746147745798) (lf 117655797940252) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 7010591510958326464662) (lf 9372081023002843512934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853203) (lf 8117540251321749930004) (lf 14832853203) (lf 14832853203)) (lf 3195149)) (node (node (lf 85837127663780156267462668) (lf 7896134300734210031662) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1144019321196298414) (lf 1022418280818081818) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15101305049) (lf 8560145022098342395936) (lf 15101305049) (lf 15101305049)) (lf 3375437))) (node (node (node (lf 7158066364012550996100) (lf 1135001673023848492) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 927853681478058060) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 1044959921408114758) (lf 14698520779) (lf 14698520779)) (lf 16040911023)) (node (node (lf 43433863553039) (lf 837764092583575580) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288702993) (lf 1144039658134208596) (lf 3288702993) (lf 3288702993)) (node (lf 14430134419) (lf 7969660050658608447502) (lf 14430134419) (lf 14430134419)) (lf 8120901689)) (node (node (lf 3825475609) (lf 126451891093532) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665754) (lf 972854491970469900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767885) (lf 6493974574551758274586) (lf 53332555767885) (lf 53332555767885)) (lf 3293463)) (node (node (lf 1564827) (lf 1008901982096457774) (lf 1564827) (lf 1564827)) (node (lf 3825606689) (lf 1022435873407041568) (lf 3825606689) (lf 3825606689)) (node (lf 1859747) (lf 7969849215037097885734) (lf 1859747) (lf 1859747)) (lf 3178841))) (node (node (node (lf 1630343) (lf 1026932874152804428) (lf 1630343) (lf 1630343)) (node (lf 6862972516324592599178) (lf 981896877006602316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114897932) (lf 6936642381429482881036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 974931)) (node (node (lf 5436088337) (lf 963872580610506780) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 1135024762164019286) (lf 12550856883) (lf 12550856883)) (node (lf 16577667287) (lf 5903633724897170210836) (lf 16577667287) (lf 16577667287)) (lf 139104999932092)) (node (node (lf 50031738724379) (lf 9298086849239174463532) (lf 50031738724379) (lf 50031738724379)) (node (lf 33539064438813) (lf 1022435872199081998) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135030266232520908) (lf 8117396139432208695322) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3227943)) (node (node (lf 11208532131) (lf 8265105215404137693238) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1022421580158320678) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608413863) (lf 8117540277710028996676) (lf 128108608413863) (lf 128108608413863)) (lf 3408231))) (node (node (node (lf 1646737) (lf 117656670634070) (lf 1646737) (lf 1646737)) (node (lf 103915460010125) (lf 1144027563506171982) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920481182758551622) (lf 7674539165976971395084) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1859763)) (node (node (lf 10134659219) (lf 113255335444508) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476094877844) (lf 9298185957018279116896) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 103971162662587912732344344) (lf 7674566191972782178324) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1024097)) (node (node (lf 51129237069845) (lf 9371972904725949218860) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341879) (lf 1022405086409916438) (lf 8523341879) (lf 8523341879)) (node (lf 17114521807) (lf 6789194540624220913696) (lf 17114521807) (lf 17114521807)) (lf 3391803)) (node (node (lf 56628540203047) (lf 1144014369366933558) (lf 56628540203047) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 1022438073504071728) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 892971) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 125353251864604) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 8486511182484352008250) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 1022431477373730878) (lf 14027399365) (lf 14027399365)) (lf 7315497005)) (node (node (lf 42334217707533) (lf 1144040758115811430) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403519221903) (lf 1144031961552699476) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432137) (lf 7969822179145682452492) (lf 14027432137) (lf 14027432137)) (lf 7986798679)) (node (node (lf 12282159251) (lf 1026940568519524380) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 1022399588180606988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224362949183415074970) (lf 7969687076654419230742) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244303)) (node (node (lf 1319067) (lf 9371873826633658515502) (lf 1319067) (lf 1319067)) (node (lf 516157) (lf 1022435873004388378) (lf 516157) (lf 516157)) (node (lf 15101272225) (lf 7969885240535582031904) (lf 15101272225) (lf 15101272225)) (lf 3440975))) (node (node (node (lf 565253) (lf 95666437783598) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 981896874993287244) (lf 3959791659) (lf 3959791659)) (node (lf 14698504387) (lf 1022438076188426328) (lf 14698504387) (lf 14698504387)) (lf 16040927409)) (node (node (lf 96216999387275) (lf 1135001672419213340) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879686313) (lf 1144052852273938516) (lf 11879686313) (lf 11879686313)) (node (lf 48933972254741) (lf 7010456380421731205134) (lf 48933972254741) (lf 48933972254741)) (lf 1040507)) (node (node (lf 10805780631) (lf 1144052852273938460) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559963) (lf 1022398488803180558) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555702301) (lf 7674566195271317061658) (lf 53332555702301) (lf 53332555702301)) (lf 3490077)) (node (node (lf 1564815) (lf 1144009971320422446) (lf 1564815) (lf 1564815)) (node (lf 11806195463340117327904) (lf 1022418281489170468) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 107598678076773038304280644) (lf 7969849220534656024624) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359067))) (node (node (node (lf 598033) (lf 113258624122958) (lf 598033) (lf 598033)) (node (lf 33538124849165) (lf 9298167931624653324364) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793849541) (lf 8117234002149041668108) (lf 121509793849541) (lf 121509793849541)) (lf 111830139851395718072385586)) (node (node (lf 11879456911) (lf 102262634922012) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 8486511200076538052698) (lf 12550824083) (lf 12550824083)) (node (lf 14430134423) (lf 6493947549655459119124) (lf 14430134423) (lf 14430134423)) (lf 17114783983)) (node (node (lf 12550627467) (lf 1008900880974118956) (lf 12550627467) (lf 12550627467)) (node (lf 8389107757) (lf 1022405086275698708) (lf 8389107757) (lf 8389107757)) (node (lf 17114603739) (lf 7969849208440028119066) (lf 17114603739) (lf 17114603739)) (lf 3440941)) (node (node (lf 8338730055520019054755) (lf 981884782378696758) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 1022431475763118118) (lf 125907840311491) (lf 125907840311491)) (lf 9076870067985174806694) (lf 3391851))) (node (node (node (lf 7379454317793767374980) (lf 1144034161046044762) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 846771849111306380) (lf 8265123242996786741326) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448519) (lf 6493974566855176880140) (lf 14027448519) (lf 14027448519)) (lf 8121131109)) (node (node (lf 10403111059) (lf 117653516222492) (lf 10403111059) (lf 10403111059)) (node (lf 31339772796967) (lf 9371981940512506298464) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159866687688) (lf 7010555462912068419604) (lf 123159866687688) (lf 123159866687688)) (lf 3260675)) (node (node (lf 18143888187405) (lf 9372080991117006307372) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705583) (lf 1022418280549646358) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144037465285902542) (lf 8117360113933724549152) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3522875)) (node (node (lf 88859811120685952419553286) (lf 8265069188806141919290) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466157489704943750) (lf 1022424879901212728) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 811051) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 9060679708) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 1026922977675739194) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 1022425980218163268) (lf 15638143177) (lf 15638143177)) (lf 8523735119)) (node (node (lf 81000834017446539126980612) (lf 138546787581959) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010555477762724118670) (lf 1144034160575987796) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206673) (lf 7674701295563557027852) (lf 15101206673) (lf 15101206673)) (lf 17114783959)) (node (node (lf 1253401) (lf 1026943867054456860) (lf 1253401) (lf 1253401)) (node (lf 11511308765289750265880) (lf 1022408384273760268) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725987057755) (lf 7010483406417541988374) (lf 68725987057755) (lf 68725987057755)) (lf 3195157)) (node (node (lf 12819112079) (lf 95665565368366) (lf 12819112079) (lf 12819112079)) (node (lf 4228259873) (lf 1022408385615937568) (lf 4228259873) (lf 4228259873)) (node (lf 123709890896033) (lf 8560262115688654241824) (lf 123709890896033) (lf 123709890896033)) (lf 3244369))) (node (node (node (lf 1613957) (lf 1144009971924451374) (lf 1613957) (lf 1613957)) (node (lf 11611234467) (lf 112158239785036) (lf 11611234467) (lf 11611234467)) (node (lf 51132727140421) (lf 6493893502061884063756) (lf 51132727140421) (lf 51132727140421)) (lf 15973810352)) (node (node (lf 1140973581) (lf 1144009971319816220) (lf 1140973581) (lf 1140973581)) (node (lf 3691405347) (lf 9371927891819419615318) (lf 3691405347) (lf 3691405347)) (node (lf 102762974726246480931749908) (lf 7674566188674247294990) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2089211)) (node (node (lf 12416393365) (lf 9371729710346070769708) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 1022408384407977998) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718556701) (lf 7010510430214329516058) (lf 68725718556701) (lf 68725718556701)) (lf 3277089)) (node (node (lf 53328528777241) (lf 9297996782744185028662) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 1022425978070679588) (lf 13624713411) (lf 13624713411)) (node (lf 1099005867797004484) (lf 7969849224932702535736) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3490139))) (node (node (node (lf 1384583) (lf 123151745449991) (lf 1384583) (lf 1384583)) (node (lf 97318390292645) (lf 9371981929517390020684) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 7969669056758351577100) (lf 121509793800333) (lf 121509793800333)) (lf 2007251)) (node (node (lf 14026940557) (lf 963882476215304220) (lf 14026940557) (lf 14026940557)) (node (lf 12685090965) (lf 8486529214475047567450) (lf 12685090965) (lf 12685090965)) (node (lf 9076770979996205891734) (lf 7674539170375017906196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523849849)) (node (node (lf 120409073868939) (lf 963864886311043116) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091067) (lf 1022421578950361108) (lf 16980091067) (lf 16980091067)) (node (lf 1843415) (lf 6493992592248802672672) (lf 1843415) (lf 1843415)) (lf 3408175)) (node (node (lf 10773348921001831055364) (lf 9298167919530025418806) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1026930679425286276) (lf 1022418282294476848) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 66527500738633) (lf 3539307))) (node (node (node (lf 1812062219) (lf 123154362990688) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 8486511193479468286030) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893165199) (lf 7674566187574735667212) (lf 13893165199) (lf 13893165199)) (lf 7852564565)) (node (node (lf 1220629) (lf 126450682986524) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 1035953266674679908) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 7010591491709087449108) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3514795)) (node (node (lf 51129505521677) (lf 9371765740242601426990) (lf 51129505521677) (lf 51129505521677)) (node (lf 140200551866551) (lf 1022424877619511318) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332555800609) (lf 7969822190140798730272) (lf 53332555800609) (lf 53332555800609)) (lf 3195205)) (node (node (lf 127005875364007) (lf 1008908577555513402) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973286983) (lf 1022435875017654328) (lf 5973286983) (lf 5973286983)) (lf 1958091) (lf 3473789))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 963872582892437562) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973352521) (lf 1022425979681292348) (lf 5973352521) (lf 5973352521)) (lf 1663147)) (node (node (lf 10403045515) (lf 1144037459715145824) (lf 10403045515) (lf 10403045515)) (node (lf 97318524510375) (lf 1135020364117508174) (lf 97318524510375) (lf 97318524510375)) (node (lf 101553310987325458780586000) (lf 7010510422517748121612) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8523817079)) (node (node (lf 83572884127876) (lf 1008923970718318620) (lf 83572884127876) (lf 83572884127876)) (node (lf 135802505339063) (lf 9372081021903331885156) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765696388745191309338) (lf 8117423157731438084116) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3260681)) (node (node (lf 51131384569869) (lf 8043699246124900122670) (lf 51131384569869) (lf 51131384569869)) (node (lf 140200551833775) (lf 1044959918186889238) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332287299617) (lf 7674701306558673305632) (lf 53332287299617) (lf 53332287299617)) (lf 3211591))) (node (node (node (lf 1335443) (lf 139647037456412) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 1144016568390189114) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 1022431477910601798) (lf 6107553867) (lf 6107553867)) (lf 1958095)) (node (node (lf 918828891447050372) (lf 1144052852743716988) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 1144037459110920276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107619411) (lf 8117540246923703418892) (lf 6107619411) (lf 6107619411)) (lf 1144050110474928310)) (node (node (lf 2214797333) (lf 125352379449372) (lf 2214797333) (lf 2214797333)) (node (lf 34638710399003) (lf 1022424876948422668) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725718605901) (lf 7010609507207108591638) (lf 68725718605901) (lf 68725718605901)) (lf 3211543)) (node (node (lf 1269911) (lf 9298122879135705120814) (lf 1269911) (lf 1269911)) (node (lf 499769) (lf 1022424878290599968) (lf 499769) (lf 499769)) (node (lf 1876195) (lf 6936768496512700645414) (lf 1876195) (lf 1876195)) (lf 3490133))) (node (node (node (lf 1171591) (lf 1026922978548154426) (lf 1171591) (lf 1171591)) (node (lf 11745452171) (lf 963882478497087564) (lf 11745452171) (lf 11745452171)) (node (lf 100344827885064449117683724) (lf 6124985642184786214924) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 958547)) (node (node (lf 3288473613) (lf 918836583665713180) (lf 3288473613) (lf 3288473613)) (node (lf 1532083) (lf 8486529212276024311894) (lf 1532083) (lf 1532083)) (node (lf 12618104419007622332438) (lf 7010609502809062080526) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 114852565098911132447113276)) (node (node (lf 1269787) (lf 9297996777246626889772) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 1022424877082640398) (lf 4094124077) (lf 4094124077)) (node (lf 1135030266232520908) (lf 8117360110635189665818) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3309861)) (node (node (lf 123156108083344) (lf 1008906378532257846) (lf 123156108083344) (lf 123156108083344)) (node (lf 1613893) (lf 1022413883576811558) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 8117450201319434911804) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424613))) (node (node (node (lf 1646725) (lf 139647037456468) (lf 1646725) (lf 1646725)) (node (lf 103915728511141) (lf 981897974504915022) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 6936669403027247153164) (lf 1695823) (lf 1695823)) (lf 2056419)) (node (node (lf 1543675923) (lf 112158239719452) (lf 1543675923) (lf 1543675923)) (node (lf 846777896962130068) (lf 1144034160576233562) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 66526963769429) (lf 6789122476433113088020) (lf 66526963769429) (lf 66526963769429)) (lf 1040481)) (node (node (lf 51129505521691) (lf 1008900882584829996) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228341807) (lf 1022438071625023508) (lf 4228341807) (lf 4228341807)) (node (lf 1794263) (lf 7010510433512864399392) (lf 1794263) (lf 1794263)) (lf 3277113)) (node (node (lf 8412490009117514285188) (lf 1035927977907241014) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 1022431476434206768) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1049465172316979368) (lf 3424627)))) (node (node (node (node (lf 548875) (lf 117653515763717) (lf 548875) (lf 548875)) (node (lf 3825541159) (lf 981886981401952314) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 1044959920737026108) (lf 14027399367) (lf 14027399367)) (lf 7315693613)) (node (node (lf 13624369291) (lf 1144039658604183652) (lf 13624369291) (lf 13624369291)) (node (lf 97318524477583) (lf 1008923970718318676) (lf 97318524477583) (lf 97318524477583)) (node (lf 123709085573321) (lf 7969786150348663422988) (lf 123709085573321) (lf 123709085573321)) (lf 8523800679)) (node (node (lf 84023517546404981246148614) (lf 1135024762163740700) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 1144052852273938552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853195) (lf 5903651740395191353366) (lf 14832853195) (lf 14832853195)) (lf 3260685)) (node (node (lf 10805797015) (lf 8043708253324154880046) (lf 10805797015) (lf 10805797015)) (node (lf 4228358201) (lf 1022420479841370138) (lf 4228358201) (lf 4228358201)) (node (lf 15101305041) (lf 7305793446681575456800) (lf 15101305041) (lf 15101305041)) (lf 3440973))) (node (node (node (lf 106501) (lf 1144008872278605868) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 9298086866831360507980) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 1022435876628267088) (lf 13758980235) (lf 13758980235)) (lf 17114718383)) (node (node (lf 9961448974183116652550) (lf 981879282806915100) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11879702701) (lf 1144040757645852756) (lf 11879702701) (lf 11879702701)) (node (lf 981902380672499858) (lf 6124994650483552600078) (lf 981902380672499858) (lf 981902380672499858)) (lf 66527500640313)) (node (node (lf 5972959257) (lf 1144040757645852700) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550600218) (lf 1022435872064864268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057749) (lf 6789122479731647971354) (lf 68725987057749) (lf 68725987057749)) (lf 3326231)) (node (node (lf 12819030159) (lf 9298167915131978907694) (lf 12819030159) (lf 12819030159)) (node (lf 466993) (lf 1022438072430329888) (lf 466993) (lf 466993)) (node (lf 57731139018789) (lf 8117540261217354580006) (lf 57731139018789) (lf 57731139018789)) (lf 3227993))) (node (node (node (lf 139271) (lf 112159112495180) (lf 139271) (lf 139271)) (node (lf 1417261) (lf 9298140910026889052236) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 7010429357724455305228) (lf 114912724082885) (lf 114912724082885)) (lf 974899)) (node (node (lf 5436219409) (lf 981886979388424220) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 1144031961552978006) (lf 12282388643) (lf 12282388643)) (node (lf 14564384919) (lf 7969669061156398088212) (lf 14564384919) (lf 14564384919)) (lf 1139548161054572732)) (node (node (lf 50031738707979) (lf 9371873825534146887724) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723570860077) (lf 1022438071222370318) (lf 68723570860077) (lf 68723570860077)) (node (lf 138553297944780) (lf 7010609509406131847194) (lf 138553297944780) (lf 138553297944780)) (lf 3260711)) (node (node (lf 11476967587) (lf 8486466144289054965814) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 1130507971215212582) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394310) (lf 8117540278809540624454) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457383))) (node (node (node (lf 1384601) (lf 1008926172358901850) (lf 1384601) (lf 1384601)) (node (lf 846773498580123812) (lf 963883578008715342) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12322920481182758551566) (lf 7969687071156861091852) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 9224480056518695862450)) (node (node (lf 10403094675) (lf 1026933971449659420) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675118133396) (lf 9371972933313251541088) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 103972048106303450790821912) (lf 7969714097152671875092) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 991329)) (node (node (lf 33537051025421) (lf 9371981911925203976236) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341871) (lf 1022407285433204758) (lf 8523341871) (lf 8523341871)) (node (lf 1761487) (lf 7010555469509138186272) (lf 1761487) (lf 1761487)) (lf 3440955)) (node (node (lf 88858040197222780681601030) (lf 9372080996614564446262) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 1022420481854636088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 909387) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 125353386082332) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 1008908579166224442) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 972881979761164350) (lf 15638012101) (lf 15638012101)) (lf 8523735143)) (node (node (lf 42334217805837) (lf 1144040758250029158) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105904807) (lf 1008926169741606996) (lf 105015105904807) (lf 105015105904807)) (node (lf 15101206733) (lf 8117396131735627300876) (lf 15101206733) (lf 15101206733)) (lf 7986798647)) (node (node (lf 14429642899) (lf 119854821228572) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 1022401787203895308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 6125039690877872898070) (lf 1810525) (lf 1810525)) (lf 3260687)) (node (node (lf 10805764239) (lf 963865983540953134) (lf 10805764239) (lf 10805764239)) (node (lf 4228325425) (lf 1022438072027676698) (lf 4228325425) (lf 4228325425)) (node (lf 15101206689) (lf 7969930276531855818784) (lf 15101206689) (lf 15101206689)) (lf 3457359))) (node (node (node (lf 1155205) (lf 981880385204600878) (lf 1155205) (lf 1155205)) (node (lf 3020251147) (lf 1008918473160163404) (lf 3020251147) (lf 3020251147)) (node (lf 14698504331) (lf 1044959922616074328) (lf 14698504331) (lf 14698504331)) (lf 16040730801)) (node (node (lf 13892968591) (lf 1144008871808172060) (lf 13892968591) (lf 13892968591)) (node (lf 11879686289) (lf 8265123247394833252438) (lf 11879686289) (lf 11879686289)) (node (lf 51132995510293) (lf 7969687072256372719630) (lf 51132995510293) (lf 51132995510293)) (lf 1007707)) (node (node (lf 12416393367) (lf 7895990184446622285868) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648923) (lf 1022399588314824718) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057693) (lf 7969714100451206758426) (lf 68725987057693) (lf 68725987057693)) (lf 3522845)) (node (node (lf 855771900466610318) (lf 9372080992216517935150) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1597507) (lf 1022420480512458788) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280612) (lf 8117540266714912718896) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3391835))) (node (node (node (lf 79791760605869320014184452) (lf 1144027563976278094) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 9371954907919625748556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849485) (lf 5903633720499123699724) (lf 121509793849485) (lf 121509793849485)) (lf 2023669)) (node (node (lf 14026940559) (lf 1135009369000722460) (lf 14026940559) (lf 14026940559)) (node (lf 12685090995) (lf 1008926171352268890) (lf 12685090995) (lf 12685090995)) (node (lf 16577650887) (lf 6789095454835348815892) (lf 16577650887) (lf 16577650887)) (lf 17114783935)) (node (node (lf 14698111115) (lf 94566053740588) (lf 14698111115) (lf 14698111115)) (node (lf 8389107741) (lf 1022407285298987028) (lf 8389107741) (lf 8389107741)) (node (lf 1843419) (lf 7969930273233320935450) (lf 1843419) (lf 1843419)) (lf 3457325)) (node (node (lf 1351717) (lf 9371927874227233570870) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 1022435873809694758) (lf 125907840344261) (lf 125907840344261)) (lf 1908841) (lf 3441003))) (node (node (node (lf 1138699) (lf 1144034160575987719) (lf 1138699) (lf 1138699)) (node (lf 846773498580074636) (lf 981897976518230094) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858267791) (lf 6789122472035066576908) (lf 114912858267791) (lf 114912858267791)) (lf 8121131093)) (node (node (lf 12013756563) (lf 119852807913500) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930791) (lf 1135030259722158176) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008925627905540248) (lf 7231916391796985692180) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3293443)) (node (node (lf 33537319477269) (lf 6863008546213539004462) (lf 33537319477269) (lf 33537319477269)) (node (lf 69823216672815) (lf 1022420479572934678) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 7010591498306157215776) (lf 1843297) (lf 1843297)) (lf 3350935)) (node (node (lf 100617059360931) (lf 927843785873408058) (lf 100617059360931) (lf 100617059360931)) (node (lf 1646665) (lf 1022425979412856888) (lf 1646665) (lf 1646665)) (lf 614443) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 138547525812252) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 9371972912422530613306) (lf 11879653543) (lf 11879653543)) (node (lf 1663051) (lf 1022431477776384068) (lf 1663051) (lf 1663051)) (lf 8523735087)) (node (node (lf 81000834017453136398098436) (lf 138547525812344) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715651750) (lf 1026943867054456916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8265082710607389065360) (lf 7969849200743446724620) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17114783927)) (node (node (lf 1677910037) (lf 1035951066443415580) (lf 1677910037) (lf 1677910037)) (node (lf 12416639145) (lf 1022413881831981068) (lf 12416639145) (lf 12416639145)) (node (lf 53332555816989) (lf 7674566193072293806102) (lf 53332555816989) (lf 53332555816989)) (lf 3277077)) (node (node (lf 1319055) (lf 1144009971320127534) (lf 1319055) (lf 1319055)) (node (lf 516145) (lf 1022413883174158368) (lf 516145) (lf 516145)) (node (lf 123709622460577) (lf 8560081973902582349860) (lf 123709622460577) (lf 123709622460577)) (lf 3293521))) (node (node (node (lf 122887) (lf 1026920779524898870) (lf 122887) (lf 122887)) (node (lf 12550774955) (lf 1135019264605585484) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 7010402336126691033100) (lf 44535388872717) (lf 44535388872717)) (lf 130857454665904)) (node (node (lf 2214731791) (lf 837769590141796380) (lf 2214731791) (lf 2214731791)) (node (lf 3691405331) (lf 8412724221582542372950) (lf 3691405331) (lf 3691405331)) (node (lf 1761367) (lf 7969714093854136991758) (lf 1761367) (lf 1761367)) (lf 2056411)) (node (node (lf 14563877013) (lf 8264961094718503436332) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029082) (lf 1022413881966198798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718491165) (lf 6789194537325686030362) (lf 68725718491165) (lf 68725718491165)) (lf 3178789)) (node (node (lf 2214830097) (lf 9371783759039157452854) (lf 2214830097) (lf 2214830097)) (node (lf 13624729795) (lf 1022431475628900388) (lf 13624729795) (lf 13624729795)) (node (lf 1099005867797004452) (lf 7969930289725995352120) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3539291))) (node (node (node (lf 1646727) (lf 123154362794068) (lf 1646727) (lf 1646727)) (node (lf 103915728511147) (lf 1135019264605880396) (lf 103915728511147) (lf 103915728511147)) (node (lf 990906280989769924) (lf 5903651734897633214476) (lf 990906280989769924) (lf 990906280989769924)) (lf 2007219)) (node (node (lf 11879587985) (lf 981896874993221660) (lf 11879587985) (lf 11879587985)) (node (lf 16443220153) (lf 9298185953719744233562) (lf 16443220153) (lf 16443220153)) (node (lf 53332287348821) (lf 7969687075554907602964) (lf 53332287348821) (lf 53332287348821)) (lf 8523849825)) (node (node (lf 981886983751221386) (lf 9371909854331165917228) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16980091053) (lf 1022424877485293588) (lf 16980091053) (lf 16980091053)) (node (lf 1843407) (lf 6789140497428692369440) (lf 1843407) (lf 1843407)) (lf 3457327)) (node (node (lf 11611185315) (lf 9371954895824997842998) (lf 11611185315) (lf 11611185315)) (node (lf 1026932878448541828) (lf 1022420481317765168) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13282196222757367775272) (lf 3285391))) (node (node (node (lf 9597722763) (lf 1135030260326170720) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 1008919574282502222) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781587041621250719886) (lf 7969714092754625363980) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16980549861)) (node (node (lf 46731190509587) (lf 8053751836) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 9298194966416557129828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866572952) (lf 7010609506107596963860) (lf 123159866572952) (lf 123159866572952)) (lf 3383707)) (node (node (lf 51131384602653) (lf 8264979110216524578862) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819325103) (lf 1022425977131155478) (lf 12819325103) (lf 12819325103)) (node (lf 6510321745) (lf 8117396142730743578656) (lf 6510321745) (lf 6510321745)) (lf 3227973)) (node (node (lf 6715398561535624495238) (lf 102262635135034) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047028807) (lf 1022438074040942648) (lf 7047028807) (lf 7047028807)) (lf 1958059) (lf 3506557))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 286725) (lf 286725)) (node (lf 1384489) (lf 9298122885732774887482) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 1022431477239513148) (lf 7047094345) (lf 7047094345)) (lf 1126030763894587562)) (node (node (lf 11476787339) (lf 1035953267547095140) (lf 11476787339) (lf 11476787339)) (node (lf 105015240155307) (lf 1144027563506466894) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396644407632502259728) (lf 6789194529629104635916) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8121147495)) (node (node (lf 1237015) (lf 1026938369496236060) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 1135033558257041510) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584816600607743361050) (lf 8117450179329202356244) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293449)) (node (node (lf 85837127663781805736280084) (lf 9371864819434403758126) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 17114325175) (lf 1022405086678351898) (lf 17114325175) (lf 17114325175)) (node (lf 6510288929) (lf 7969849211738563002400) (lf 6510288929) (lf 6510288929)) (lf 3293511))) (node (node (node (lf 1597587) (lf 1026915281966759980) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 9372080998813587701818) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 1022435875957178438) (lf 13893214411) (lf 13893214411)) (lf 1958063)) (node (node (lf 918828891648401540) (lf 1144052852273938439) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1450033) (lf 125352379449428) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 8560262104693537964044) (lf 14698602707) (lf 14698602707)) (lf 8121032793)) (node (node (lf 3825410069) (lf 1135032458745249820) (lf 3825410069) (lf 3825410069)) (node (lf 34638576115739) (lf 1022425976460066828) (lf 34638576115739) (lf 34638576115739)) (node (lf 51133398229021) (lf 7969849206241004863510) (lf 51133398229021) (lf 51133398229021)) (lf 3227927)) (node (node (lf 12819062927) (lf 8265123225404600696878) (lf 12819062927) (lf 12819062927)) (node (lf 4094042145) (lf 1022425977802244128) (lf 4094042145) (lf 4094042145)) (node (lf 1892579) (lf 6936804525309719674918) (lf 1892579) (lf 1892579)) (lf 3408215))) (node (node (node (lf 1237127) (lf 102263507845178) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 9371909871923351961676) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947084) (lf 6493920523659648335884) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 958515)) (node (node (lf 5435957261) (lf 927843783054671900) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 1026938370838528086) (lf 1466531) (lf 1466531)) (node (lf 14564384979) (lf 7969849201842958352398) (lf 14564384979) (lf 14564384979)) (lf 139105000128732)) (node (node (lf 32437539397651) (lf 9371783753541599313964) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094124061) (lf 1022425976594284558) (lf 4094124061) (lf 4094124061)) (node (lf 123160135155916) (lf 7010591495007622332442) (lf 123160135155916) (lf 123160135155916)) (lf 3162407)) (node (node (lf 1335331) (lf 100063611879478) (lf 1335331) (lf 1335331)) (node (lf 46734412128323) (lf 1022418281623388198) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214782563297027211302) (lf 7969930293024530235454) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457381))) (node (node (node (lf 1253521) (lf 1026938371845161046) (lf 1253521) (lf 1253521)) (node (lf 97318390243469) (lf 1008919572671791182) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523106831) (lf 7010456379322219577356) (lf 44535523106831) (lf 44535523106831)) (lf 2056371)) (node (node (lf 1812111379) (lf 1135019264605519900) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675520901284) (lf 9372081016405773746266) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 66526426865737) (lf 6936696429023057936404) (lf 66526426865737) (lf 66526426865737)) (lf 8389599329)) (node (node (lf 15944730714125) (lf 9298167914032467279916) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341883) (lf 1044959918052671508) (lf 8523341883) (lf 8523341883)) (node (lf 1794255) (lf 7674593220167616217120) (lf 1794255) (lf 1794255)) (lf 3309881)) (node (node (lf 1368103) (lf 9371981917422762115126) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 972874283179769904) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 893027) (lf 3473779)))) (node (node (node (node (lf 286739) (lf 117656804573212) (lf 286739) (lf 286739)) (node (lf 7046766631) (lf 9298140900131284402234) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 1022424880303865918) (lf 14564270279) (lf 14564270279)) (lf 8389501005)) (node (node (lf 7453250302387237781643) (lf 1144039658738401380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 117655797940308) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448521) (lf 8117360102938608271372) (lf 14027448521) (lf 14027448521)) (lf 8523800663)) (node (node (lf 10256777044238889312262) (lf 1144031961552699420) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076653869361651925142) (lf 1022395190134030348) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853147) (lf 6125012669280108625942) (lf 14832853147) (lf 14832853147)) (lf 3162383)) (node (node (lf 10805797007) (lf 8265069182209072152622) (lf 10805797007) (lf 10805797007)) (node (lf 4228358193) (lf 1022424877887946778) (lf 4228358193) (lf 4228358193)) (node (lf 15101304993) (lf 7674728328156437577760) (lf 15101304993) (lf 15101304993)) (lf 3457357))) (node (node (node (lf 172037) (lf 1144008872412823596) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 9371873843126332932172) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 1022438075651555408) (lf 13893198019) (lf 13893198019)) (lf 16040714415)) (node (node (lf 9961593089371192508422) (lf 1008900880973791260) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879702697) (lf 138546787582036) (lf 11879702697) (lf 11879702697)) (node (lf 51133264076869) (lf 7305586271203111387150) (lf 51133264076869) (lf 51133264076869)) (lf 113643491687329514818043960)) (node (node (lf 5973155865) (lf 138546787581980) (lf 5973155865) (lf 5973155865)) (node (lf 94905178115550791936065562) (lf 1022438071088152588) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332555767837) (lf 6936696432321592819738) (lf 53332555767837) (lf 53332555767837)) (lf 3375389)) (node (node (lf 1237135) (lf 9371954891426951331886) (lf 1237135) (lf 1237135)) (node (lf 466977) (lf 1044959918857977888) (lf 466977) (lf 466977)) (node (lf 59930162274341) (lf 7010609521500759752752) (lf 59930162274341) (lf 59930162274341)) (lf 3277145))) (node (node (node (lf 204817) (lf 1144026464464650316) (lf 204817) (lf 204817)) (node (lf 24741897609229) (lf 9371927886321861476428) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301387) (lf 7674512144379207122956) (lf 121510062301387) (lf 121510062301387)) (lf 811059)) (node (node (lf 9731956877) (lf 1008908577555300380) (lf 9731956877) (lf 9731956877)) (node (lf 12282388627) (lf 9372081014206750490710) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 5903651739295679725588) (lf 119311441649815) (lf 119311441649815)) (lf 2089087)) (node (node (lf 12550627475) (lf 963864884029325356) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 1044959917650018318) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553499295948) (lf 8117414153830718210074) (lf 138553499295948) (lf 138553499295948)) (lf 3309863)) (node (node (lf 11476983971) (lf 963870383869182006) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115941660810297348) (lf 1022424878693253158) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394278) (lf 8117540284307098763344) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309929))) (node (node (node (lf 1646745) (lf 119855693889626) (lf 1646745) (lf 1646745)) (node (lf 792728653582860428) (lf 9298122896727891165262) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12322920480632667160590) (lf 8117261023746805940236) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 2007157)) (node (node (lf 12013707411) (lf 113257751363612) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675520786580) (lf 1035951067651424352) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 103972048137830297584074776) (lf 8117288049742616723476) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3162371)) (node (node (lf 51129237069837) (lf 1135001672419835948) (lf 51129237069837) (lf 51129237069837)) (node (lf 34638576148527) (lf 1022408384944848918) (lf 34638576148527) (lf 34638576148527)) (node (lf 2089175) (lf 7674638256163890004000) (lf 2089175) (lf 2089175)) (lf 3473723)) (node (node (lf 88859811084653856798556166) (lf 918836586618650682) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 1022421581366280248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 909355) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 126452897726492) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 9298167921729048674362) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 1022435875420307518) (lf 14564335817) (lf 14564335817)) (lf 7449927759)) (node (node (lf 80999653353768227677749252) (lf 138546787581957) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 1026940568519524436) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432081) (lf 7010609501709550452748) (lf 14027432081) (lf 14027432081)) (lf 7986667575)) (node (node (lf 14429905047) (lf 1135026961187029020) (lf 14429905047) (lf 14429905047)) (node (lf 1515577) (lf 1022405085738827788) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 6493974572352735019030) (lf 53332555817045) (lf 53332555817045)) (lf 3326223)) (node (node (lf 12819112087) (lf 981880382318870574) (lf 12819112087) (lf 12819112087)) (node (lf 4228325409) (lf 1044959918455324698) (lf 4228325409) (lf 4228325409)) (node (lf 123709890961617) (lf 8117504229121800667168) (lf 123709890961617) (lf 123709890961617)) (lf 3178833))) (node (node (node (lf 1220741) (lf 95666438078510) (lf 1220741) (lf 1220741)) (node (lf 3959808043) (lf 1026932871938080844) (lf 3959808043) (lf 3959808043)) (node (lf 8043708269824413548682) (lf 1044959922884509788) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 15638077617)) (node (node (lf 7600842263877932630150) (lf 1008901980485435420) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 797232803100295312) (lf 981902374564741206) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 102762974726248130400632900) (lf 6493974567954688507918) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1007675)) (node (node (lf 14563877015) (lf 8043564137036567134252) (lf 14563877015) (lf 14563877015)) (node (lf 103916399583387) (lf 1022405085873045518) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556749) (lf 8117288053041151606810) (lf 68725718556749) (lf 68725718556749)) (lf 3211553)) (node (node (lf 1318945) (lf 8264979114614571089974) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 1022421580024102948) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 7010609525898806263864) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440987))) (node (node (node (lf 1187975) (lf 123151745449989) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 1026932873280389196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301381) (lf 6124994649384040972300) (lf 121510062301381) (lf 121510062301381)) (lf 2056437)) (node (node (lf 10805715085) (lf 1144016568389681180) (lf 10805715085) (lf 10805715085)) (node (lf 12685041813) (lf 9298167939321234718810) (lf 12685041813) (lf 12685041813)) (node (lf 14430036119) (lf 6936669407425293664276) (lf 14430036119) (lf 14430036119)) (lf 17114718399)) (node (node (lf 14698373275) (lf 1144008871808499756) (lf 14698373275) (lf 14698373275)) (node (lf 68723570745373) (lf 1022413882368851988) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101255887) (lf 8117540254620284813338) (lf 15101255887) (lf 15101255887)) (lf 3506477)) (node (node (lf 55528357437477) (lf 8486511180285328752694) (lf 55528357437477) (lf 55528357437477)) (node (lf 918844288368394372) (lf 1022438072832983078) (lf 918844288368394372) (lf 918844288368394372)) (lf 66527500755045) (lf 3457387))) (node (node (node (lf 1006739467) (lf 1035951068658057312) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 9298140911126400680014) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 6936696424625011425292) (lf 14027448463) (lf 14027448463)) (lf 8389566565)) (node (node (lf 14161240211) (lf 123151745450012) (lf 14161240211) (lf 14161240211)) (node (lf 34638441930775) (lf 1144037459111116896) (lf 34638441930775) (lf 34638441930775)) (node (lf 123159866687640) (lf 7969786154746709934100) (lf 123159866687640) (lf 123159866687640)) (lf 3326211)) (node (node (lf 51129505521685) (lf 8264961095818015064110) (lf 51129505521685) (lf 51129505521685)) (node (lf 105015911309487) (lf 1022421579084578838) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332555800657) (lf 7305739403486046912544) (lf 53332555800657) (lf 53332555800657)) (lf 3473729)) (node (node (lf 127005338427555) (lf 9298086856935755857978) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 1022431476971077688) (lf 4899528773) (lf 4899528773)) (lf 109412288176133264657432618) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 139646432673797) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 1035930176930496570) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 1022435875822960708) (lf 5302231115) (lf 5302231115)) (lf 7449731119)) (node (node (lf 112711552835723) (lf 139646903238776) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 1035951066443415636) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 8117423153333391573004) (lf 1728595) (lf 1728595)) (lf 16577781975)) (node (node (lf 2214797335) (lf 123153356161052) (lf 2214797335) (lf 2214797335)) (node (lf 12416639129) (lf 1022418279878557708) (lf 12416639129) (lf 12416639129)) (node (lf 51133398294605) (lf 7969714098252183502870) (lf 51133398294605) (lf 51133398294605)) (lf 3293461)) (node (node (lf 1564833) (lf 8043744282121173909550) (lf 1564833) (lf 1564833)) (node (lf 516129) (lf 1022418281220735008) (lf 516129) (lf 516129)) (node (lf 1013430876934635680) (lf 8117396144929766834212) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3375445))) (node (node (node (lf 188423) (lf 100064484589622) (lf 188423) (lf 188423)) (node (lf 11611234443) (lf 1144026463994544204) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140365) (lf 7969633027961332547596) (lf 51132727140365) (lf 51132727140365)) (lf 15973613744)) (node (node (lf 3288473615) (lf 1008906378532012060) (lf 3288473615) (lf 3288473615)) (node (lf 3959840803) (lf 1008923972329013334) (lf 3959840803) (lf 3959840803)) (node (lf 48934106488855) (lf 6936723447322287325198) (lf 48934106488855) (lf 48934106488855)) (lf 2056379)) (node (node (lf 12416458905) (lf 9371765739143089799212) (lf 12416458905) (lf 12416458905)) (node (lf 9224218816401005428890) (lf 1022418280012775438) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139103322218715) (lf 7010555466210603302938) (lf 139103322218715) (lf 139103322218715)) (lf 3195173)) (node (node (lf 53328528777233) (lf 9371864823832450269238) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161600707) (lf 1022435873675477028) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 8117540271112959230008) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3318163))) (node (node (node (lf 1187973) (lf 125353251864660) (lf 1187973) (lf 1187973)) (node (lf 97318390292621) (lf 1144026463994839116) (lf 97318390292621) (lf 97318390292621)) (node (lf 936861435992506508) (lf 6125012663782550487052) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023651)) (node (node (lf 14027071633) (lf 1008918473160097820) (lf 14027071633) (lf 14027071633)) (node (lf 12416491669) (lf 9371972930014716657754) (lf 12416491669) (lf 12416491669)) (node (lf 66526426882133) (lf 8117261028144852451348) (lf 66526426882133) (lf 66526426882133)) (lf 1040509)) (node (node (lf 18143888236565) (lf 8265123224305089069100) (lf 18143888236565) (lf 18143888236565)) (node (lf 138551150198956) (lf 1022425976996937748) (lf 138551150198956) (lf 138551150198956)) (node (lf 2089185) (lf 7010501426313609642016) (lf 2089185) (lf 2089185)) (lf 3408183)) (node (node (lf 15369281699) (lf 8486529194683838267446) (lf 15369281699) (lf 15369281699)) (node (lf 1630279) (lf 1022421580829409328) (lf 1630279) (lf 1630279)) (lf 13282196222757233557544) (lf 3482023))) (node (node (node (lf 10403029131) (lf 1144037459110920197) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 9298167932724164952142) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 8117288045344570212364) (lf 1712209) (lf 1712209)) (lf 2072821)) (node (node (lf 10182728842672787832836) (lf 138546787287068) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015777091763) (lf 9371981942711529554020) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 8117414150532183326740) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 33537050976269) (lf 837765196256067630) (lf 33537050976269) (lf 33537050976269)) (node (lf 140200551866543) (lf 1022431474689376278) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332555735073) (lf 8117414157129253093408) (lf 53332555735073) (lf 53332555735073)) (lf 3260741)) (node (node (lf 8486285992611741450374) (lf 1135009369000935482) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 1044959920468590648) (lf 5436416069) (lf 5436416069)) (lf 1859787) (lf 3359103))))) (node (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 9371909862027747311674) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 1022435875286089788) (lf 7047159881) (lf 7047159881)) (lf 8389501029)) (node (node (lf 13624270987) (lf 1035953267681312868) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 9372081009808703979598) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396644407632368042000) (lf 7010555458514021908492) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 8121147479)) (node (node (lf 10256632912558071889926) (lf 1035945568885194780) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 135802505322663) (lf 1144040757646000230) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696388194831515674) (lf 7969930269934786052116) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326217)) (node (node (lf 85837127663781805736280076) (lf 927837186387722286) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114325167) (lf 1022408385213284378) (lf 17114325167) (lf 17114325167)) (node (lf 6510223393) (lf 8117423164328507850784) (lf 6510223393) (lf 6510223393)) (lf 3342663))) (node (node (node (lf 1597603) (lf 94566926450732) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 8043708269816829296716) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 1022438074980466758) (lf 13758980291) (lf 13758980291)) (lf 17114718439)) (node (node (lf 1171471) (lf 1144052852877934716) (lf 1171471) (lf 1171471)) (node (lf 3288719405) (lf 1135032458745249876) (lf 3288719405) (lf 3288719405)) (node (lf 14430134467) (lf 5903624714399380570126) (lf 14430134467) (lf 14430134467)) (lf 8121032761)) (node (node (lf 5972893717) (lf 1144039658134208540) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665770) (lf 1022431474018287628) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605853) (lf 6125039693076896153626) (lf 68725718605853) (lf 68725718605853)) (lf 3277079)) (node (node (lf 1269903) (lf 9371927869829187059758) (lf 1269903) (lf 1269903)) (node (lf 499745) (lf 1022431475360464928) (lf 499745) (lf 499745)) (node (lf 1859779) (lf 7010609516003201613862) (lf 1859779) (lf 1859779)) (lf 3424599))) (node (node (node (lf 1368199) (lf 1144016568860000314) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 8265123241897275113548) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939107644646129676) (lf 6789068428839538032652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 974947)) (node (node (lf 3288604689) (lf 102260219002908) (lf 3288604689) (lf 3288604689)) (node (lf 1466515) (lf 9371972927815693402198) (lf 1466515) (lf 1466515)) (node (lf 14564384967) (lf 8117540248023215046670) (lf 14564384967) (lf 14564384967)) (lf 139105000128700)) (node (node (lf 32437539397643) (lf 9371864818334892130348) (lf 32437539397643) (lf 32437539397643)) (node (lf 8389107771) (lf 1022431474152505358) (lf 8389107771) (lf 8389107771)) (node (lf 138553499295962) (lf 7969822186842263846938) (lf 138553499295962) (lf 138553499295962)) (lf 3211559)) (node (node (lf 2617548835) (lf 1144014369366638646) (lf 2617548835) (lf 2617548835)) (node (lf 55530505150531) (lf 1022420480646676518) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777063) (lf 8117540274411494113342) (lf 131407277777063) (lf 131407277777063)) (lf 3506533))) (node (node (node (lf 1384593) (lf 1035945571099918422) (lf 1384593) (lf 1384593)) (node (lf 103915728511117) (lf 113257751412814) (lf 103915728511117) (lf 103915728511117)) (node (lf 43435743043599) (lf 7231817308207136849932) (lf 43435743043599) (lf 43435743043599)) (lf 1859795)) (node (node (lf 1812127763) (lf 1144026463994478620) (lf 1812127763) (lf 1812127763)) (node (lf 1098981675520901268) (lf 1026943868396666976) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 66526426865689) (lf 7010483405318030360596) (lf 66526426865689) (lf 66526426865689)) (lf 1024121)) (node (node (lf 33537051025429) (lf 9371954890327439704108) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228309039) (lf 1022401787874983958) (lf 4228309039) (lf 4228309039)) (node (lf 2089179) (lf 7969741125347505913888) (lf 2089179) (lf 2089179)) (lf 3359035)) (node (node (lf 30239724216359) (lf 1135007169977974838) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044291) (lf 1022435874480783408) (lf 127008023044291) (lf 127008023044291)) (lf 893003) (lf 3506547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362794012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 9371927876426256826426) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 1022425979815510078) (lf 15638012103) (lf 15638012103)) (lf 8389500973)) (node (node (lf 1155085) (lf 1135033558995271782) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 1135024762163740756) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101206735) (lf 7010591487311040937996) (lf 15101206735) (lf 15101206735)) (lf 8523800631)) (node (node (lf 10268893331) (lf 1008926169741606940) (lf 10268893331) (lf 10268893331)) (node (lf 9076626847213796245654) (lf 1022398488668962828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698504347) (lf 7010456384819777716246) (lf 14698504347) (lf 14698504347)) (lf 3211535)) (node (node (lf 12819112091) (lf 9298086850338686091310) (lf 12819112091) (lf 12819112091)) (node (lf 4228358177) (lf 1022431474957811738) (lf 4228358177) (lf 4228358177)) (node (lf 15101272273) (lf 7969876233336327274528) (lf 15101272273) (lf 15101272273)) (lf 3490125))) (node (node (node (lf 303109) (lf 918829990421299246) (lf 303109) (lf 303109)) (node (lf 3154485291) (lf 963882476215369804) (lf 3154485291) (lf 3154485291)) (node (lf 13893197963) (lf 1044959922079203408) (lf 13893197963) (lf 13893197963)) (lf 16040927441)) (node (node (lf 9961593105863934074886) (lf 94566053412892) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 11879702673) (lf 139646433427540) (lf 11879702673) (lf 11879702673)) (node (lf 51133264076821) (lf 5903651735997144842254) (lf 51133264076821) (lf 51133264076821)) (lf 1024123)) (node (node (lf 10268893333) (lf 139646433427484) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 1044959917515800588) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057741) (lf 7010483408616565243930) (lf 68725987057741) (lf 68725987057741)) (lf 3473693)) (node (node (lf 1564823) (lf 1135002771931463726) (lf 1564823) (lf 1564823)) (node (lf 401441) (lf 1022408385884373028) (lf 401441) (lf 401441)) (node (lf 64328208785445) (lf 8117414165925346115632) (lf 64328208785445) (lf 64328208785445)) (lf 3342681))) (node (node (node (lf 335889) (lf 1144026464598868044) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 1008918474770874444) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 7969660049559096819724) (lf 114912724082829) (lf 114912724082829)) (lf 679987)) (node (node (lf 10805715087) (lf 1026922976333217820) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 8412724223781565628506) (lf 12550824099) (lf 12550824099)) (node (lf 14430134471) (lf 6125012668180596998164) (lf 14430134471) (lf 14430134471)) (lf 14093884496544902529086)) (node (node (lf 14698111123) (lf 981879282807242796) (lf 14698111123) (lf 14698111123)) (node (lf 4094009373) (lf 1022401787740766228) (lf 4094009373) (lf 4094009373)) (node (lf 15101288663) (lf 7674701303260138422298) (lf 15101288663) (lf 15101288663)) (lf 3375405)) (node (node (lf 12013854883) (lf 8265123229802647207990) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943860034904068) (lf 1022425978204897318) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8781695141208057757862) (lf 8560280160873489334360) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359083))) (node (node (node (lf 1646761) (lf 1144034160575987717) (lf 1646761) (lf 1646761)) (node (lf 846773498580123788) (lf 9371909873022863589454) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448523) (lf 6125039685380314759180) (lf 14027448523) (lf 14027448523)) (lf 8389599349)) (node (node (lf 14161191059) (lf 1144027563506122780) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 9298194964217533874272) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297449857048) (lf 6789194534027151147028) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3195139)) (node (node (lf 51131384569883) (lf 1144008871808794668) (lf 51131384569883) (lf 51131384569883)) (node (lf 69823216705591) (lf 1022413882503069718) (lf 69823216705591) (lf 69823216705591)) (node (lf 2089167) (lf 7969786161343779700768) (lf 2089167) (lf 2089167)) (lf 3506491)) (node (node (lf 88859811120682653817520134) (lf 9371864826031473524794) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489772093574) (lf 1130507972423172152) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 811083) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 8926461980) (lf 1597573) (lf 1597573)) (node (lf 7046897705) (lf 9371954898024021098554) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 1044959920871243838) (lf 15638077641) (lf 15638077641)) (lf 7449927727)) (node (node (lf 81000833945388945089052676) (lf 138547391594616) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015105872015) (lf 1135026961187029076) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206729) (lf 8117414146134136815628) (lf 15101206729) (lf 15101206729)) (lf 17114783975)) (node (node (lf 7896026202252887867526) (lf 1144034160575987740) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120639543) (lf 1022407284762116108) (lf 8120639543) (lf 8120639543)) (node (lf 53332555817037) (lf 6789122477532624715798) (lf 53332555817037) (lf 53332555817037)) (lf 3178773)) (node (node (lf 1319063) (lf 1008901980485746734) (lf 1319063) (lf 1319063)) (node (lf 516153) (lf 1022407286104293408) (lf 516153) (lf 516153)) (node (lf 123709890961569) (lf 8117540257918819696672) (lf 123709890961569) (lf 123709890961569)) (lf 3211601))) (node (node (node (lf 1351813) (lf 1144009971790233646) (lf 1351813) (lf 1351813)) (node (lf 11745468587) (lf 1035940071327039564) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 5903597691702104670220) (lf 1679437) (lf 1679437)) (lf 15973810384)) (node (node (lf 1187857) (lf 95665565057052) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 9298140915524447191126) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 6789122473134578204686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2072827)) (node (node (lf 10805780629) (lf 783720901215895596) (lf 10805780629) (lf 10805780629)) (node (lf 105015911211163) (lf 1022407284896333838) (lf 105015911211163) (lf 105015911211163)) (node (lf 51132995575837) (lf 6789149501329412243482) (lf 51132995575837) (lf 51132995575837)) (lf 3244321)) (node (node (lf 2214830105) (lf 837769594302578742) (lf 2214830105) (lf 2214830105)) (node (lf 13356277955) (lf 1022424878559035428) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 8117414170323392626744) (lf 128108474179749) (lf 128108474179749)) (lf 3473755))) (node (node (node (lf 1253511) (lf 123154228576340) (lf 1253511) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 9371972922318135263308) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301325) (lf 7010438364923710062604) (lf 121510062301325) (lf 121510062301325)) (lf 2007267)) (node (node (lf 11879456909) (lf 112155823800348) (lf 11879456909) (lf 11879456909)) (node (lf 12685090981) (lf 9371954915616207143002) (lf 12685090981) (lf 12685090981)) (node (lf 16577650839) (lf 7010456383720266088468) (lf 16577650839) (lf 16577650839)) (lf 1148555360443678910)) (node (node (lf 120409073868947) (lf 8043744281021662281772) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 1022420479438716948) (lf 12685107373) (lf 12685107373)) (node (lf 17114603735) (lf 8560262112390119358490) (lf 17114603735) (lf 17114603735)) (lf 3522861)) (node (node (lf 10773096719422698307588) (lf 1008906380142968886) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8412634141899923931268) (lf 1044959919260631078) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 57731273498697) (lf 3506539))) (node (node (node (lf 1812045835) (lf 123154228772960) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 9371927887421373104206) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893198023) (lf 7010483400919983849484) (lf 13893198023) (lf 13893198023)) (lf 8389566549)) (node (node (lf 7748434236364146507923) (lf 125351037141020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 9372081019704308629600) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311374549144) (lf 8117360107336654782484) (lf 119311374549144) (lf 119311374549144)) (lf 3416479)) (node (node (lf 33537319477261) (lf 819750797746552878) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819325111) (lf 1130507970141470742) (lf 12819325111) (lf 12819325111)) (node (lf 6510321753) (lf 7674674284960909033504) (lf 6510321753) (lf 6510321753)) (lf 3547567)) (node (node (lf 127005875298467) (lf 9371873833230728282170) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416071) (lf 972878681226281016) (lf 5436416071) (lf 5436416071)) (lf 1958115) (lf 3441021)))) (node (node (node (node (lf 1335435) (lf 139646903238684) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 9371981919621785370682) (lf 15637749927) (lf 15637749927)) (node (lf 5167996995) (lf 1022438074846249028) (lf 5167996995) (lf 5167996995)) (lf 1958119)) (node (node (lf 774698310208405636) (lf 139647037456504) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651726) (lf 123153356161108) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 8117450174931155845132) (lf 5839167571) (lf 5839167571)) (lf 16577781943)) (node (node (lf 3825410071) (lf 1135030259721961500) (lf 3825410071) (lf 3825410071)) (node (lf 101717040758936) (lf 1022420478901846028) (lf 101717040758936) (lf 101717040758936)) (node (lf 68725718605909) (lf 6936723451720333836310) (lf 68725718605909) (lf 68725718605909)) (lf 3326229)) (node (node (lf 10403111055) (lf 8265105211006091182126) (lf 10403111055) (lf 10403111055)) (node (lf 4094107697) (lf 1022420480244023328) (lf 4094107697) (lf 4094107697)) (node (lf 827491) (lf 8117540260117842952228) (lf 827491) (lf 827491)) (lf 3424597))) (node (node (node (lf 319495) (lf 1144014369836744758) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 8043744298613848326220) (lf 11745452195) (lf 11745452195)) (node (lf 51132458639373) (lf 5682263784414951669772) (lf 51132458639373) (lf 51132458639373)) (lf 15570960560)) (node (node (lf 5435957263) (lf 100063611633692) (lf 5435957263) (lf 5435957263)) (node (lf 3959840787) (lf 9298167937122211463254) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419557713788998) (lf 6936768483318561112078) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2072701)) (node (node (lf 14563942553) (lf 8264979109117012951084) (lf 14563942553) (lf 14563942553)) (node (lf 9224227823600260169882) (lf 1022420479036063758) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766861) (lf 7231916395095520575514) (lf 139103053766861) (lf 139103053766861)) (lf 3227941)) (node (node (lf 6509830173) (lf 8265069186607118663734) (lf 6509830173) (lf 6509830173)) (node (lf 14161633475) (lf 1022438072698765348) (lf 14161633475) (lf 14161633475)) (node (lf 57731273252903) (lf 8560280143281303289912) (lf 57731273252903) (lf 57731273252903)) (lf 3514795))) (node (node (node (lf 1253509) (lf 8926462036) (lf 1253509) (lf 1253509)) (node (lf 95119232770189) (lf 9372081008709192351820) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 6493947545257412608012) (lf 990904631520952460) (lf 990904631520952460)) (lf 2023635)) (node (node (lf 14027202705) (lf 1026932871938015260) (lf 14027202705) (lf 14027202705)) (node (lf 12684927125) (lf 9371981937213971415130) (lf 12684927125) (lf 12684927125)) (node (lf 66526963769431) (lf 6125039689778361270292) (lf 66526963769431) (lf 66526963769431)) (lf 8523817057)) (node (node (lf 18143888236557) (lf 981879284820557868) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 1022431474555158548) (lf 1564735) (lf 1564735)) (node (lf 14698602703) (lf 7969732118148251156512) (lf 14698602703) (lf 14698602703)) (lf 3424567)) (node (node (lf 11611218085) (lf 1026920778652483638) (lf 11611218085) (lf 11611218085)) (node (lf 56630687948871) (lf 1130507971886301232) (lf 56630687948871) (lf 56630687948871)) (lf 15638257893) (lf 3359091))) (node (node (node (lf 11476770955) (lf 1144037459580928096) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 9371954909019137376334) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 7231862344203410636812) (lf 53331750412365) (lf 53331750412365)) (lf 2007269)) (node (node (lf 83418980732527781374738436) (lf 139646433132572) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091751) (lf 1135032458745413732) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765696388745191374922) (lf 7674701299961603538964) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3211529)) (node (node (lf 51129237020685) (lf 9297996778346138517550) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325179) (lf 1022435872735952918) (lf 17114325179) (lf 17114325179)) (node (lf 6510321697) (lf 7231979448788838760480) (lf 6510321697) (lf 6510321697)) (lf 3342661)) (node (node (lf 8486322021408760414342) (lf 1144016568389894202) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973286981) (lf 1022421581634715708) (lf 5973286981) (lf 5973286981)) (lf 1859755) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p22609 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16ca2dac59f0b693a2635c8e889d0316947404e55846e395204fc0d7013d383e35e8e0e9c0b086470241fb808e07ea0fec04703f907fe02381fe8407011c10143ed80920fb21f8c04907e10fae02483ea87d301241f443ef80920fba36bc6b90dad0806023820083c700dc0f1433f8d7a0cfa288c6bb0a21028e01980a2814300cc05041d18b5207421e0c5a70781040e01a8102816b010c05a45d18b4a174208bc045022d029601980a48b77168c2dd45cf8b4a173a2e6c5a50b99172e2d285ca87af00e41eb43d580720f521edc03907b50f6601c83d886731af419c433b8d7a0cea19ec6bd067916f62d185bc8d971adc36546c98d6e1b22363c6b70d8d1b1635b86c49d5f1abc7574e458d7639123e7c0470f9d1bb6376800e810f021c3024d0b87da169c1de866a98a7314c66481651a153ade33580f71d6912a62ff8247048a19ac253c4a7095200a275ac5ff0bfa0234713446f88de162c24d4eb384820dd414f4eb185920ddc2174eaf8d661ac45724d87993a340c0b88d869d5304fc0e148e59d52239451d852114953ab60ae817118d93aae63b8ce702fe361a657c045008e0c4a653ccaf186e05946534ea99d5214dc2928a969d5323f428e89149d4f188c244863c9d37168430b869303d2170a6f9cdf31d351d4e3ee875288c300cc01c849308c137662118dd89d4b05945c24d279a5233840b28c7099bf08d470b4c6f9a4e31bc0b28cde9d47096c3024ea18c46123c31e4e9f86f23a2274ec4a30a011e4e3ee87929d37069c1514e9984620d0c70b4e97806600dc155823704d939fe1538e7e9d2b17ec31e4ded9bda1942749c20717ad39ee73d80529d230a1c146833e9d1f014c73d809a9d1b188c24786369d17017403082b49d13188436b4e87806600dc31c8e858bf609b2741c55d11453a0630f85cc9cff08bc13f47c58fba1f12386c03b0fde1c3405645c18c261702380c7e90e02014a731c4851cc6014a3fbc7c30fda1fda144c28903f91fd63d487218fde1c823f0c7f50fc21942736c1c11cda1c9238cc7f10e3139f636e86e9110539ee73486fe9cef146473b4e79952614d45234e778a46147c5194e7581c6042239ac7351ce739cc528851d154139ce28a851714751cd656a8a4b0a522a5a384c7350e11126624c80708ebf1fb43af4e718d7a0d723f1c7ed0fc61942737c7ef0e191eae0e087ab1cdb1fa439b4e6b853a06c414d4e698fe21c22733c115061d399609f80db00e10bb602982ed0f59398e731870089df100c095858309de121c3d58e638fd21e62730c2b300e1397e02182a29cbb00ec0158075017202ac0ec873f8e221fa439f488d911622340384e5b81a601c272cc14100e11ee634684a30a021ee43df876f100e0cac2f686ce9caf099c1ae4e558556394e312829e9ca30cac72785069c631ae43158e309c9f1dc43bb87ba8d2f1ae434b86270dad1e9e3f687a69c9b037c0384df18d6a05242928df09c971ddc3b847cb8fba1f2a724cde90fe5385e35a83611c2d391e71386049c3b168470e4e458bfa199c2884e4387be1702720c0930792111a71fc4a309fd38f617680528ecb1ef43b245c98b92178a71dc6250c791f563ea85f49c730b247104e37848218123ffce290c091ec63ff87b09c331af41648e1889eb136c26044f189e201b427a4e3584520ad2217c6a1022a0c4a216c42f085a00a22e2c5a10b8938ce2128e009c630df436b4e2f87061b5a3e7c5a50b5207f237dc6fb0f9e17d23e8c5f504fe1f443fa87588df31be43dc4e2d8d7a0dec19f47b38fea1eca715c08b02ae10c40144e298856109c01446f78dee1eca713c5a70b5200a23c6c7dd0f1938960a681510051388e250851d09fd3886350811506191c0e35887029c3f08d413f4ddd9bba17d270ec3df0b891c0e117836b054e1b3c381827e9c3717d43db87dd0fa938661bb83389bc337843674e17856e0c9a70ac4ff088a1ec43ff87889c271ec43ff87f28eb71f743ad47038eb61f7440242ed8fb61c0a171c2e30cb60bb2708c0db0385027e0198267013d1cd63f8873481db03bc076866a9c1f0b0c19c4e0d8c4a027c04082430c09382e160830c9bab1a7c6ea4e098b2618f2264c4c5099219aa703c035027201c2702c1c903c5380e0e6824888ef11dc6e983ef07da11c41db845a9ba71024205845a88ef11dc6e94e018d7a08ec302400b884a1812000c00b000212c41e54dff808e0874038450f8a1e18126fec23709a710a430244cf89a6133c3354dfb8092103c0384df984d637de019809e8e7b1fc439e4df3808e37ca6fac219008e07240ff4df383fe005403847818fde1e023b3c6af0ece1dbc37d86f90fe61ee428085030c86179c3614de78d6a10840a48de70df61d9c3d88df1865a193c2824de78e5a1e246f381869bdf1adc33d86c68fbf105c03845e58bca1b0c3f986fb0ece1f7c19385f10ca117962f285e90ca20c9c6f6c7e30fda1daa6f5c78f0bea1be43eb4153829e054c0144de98ffe1d9a37bc6f71001095e30882569bc337841954de78b0e11126f2c2c305d516e62d185b89bc71a843354de190021da63fa876884af024c12b4ddf8e1a1fbc3ca4ddd8fea1f426edc2b70659376635984a10a3e13fa3fec7ff0ff9375e1a78093030d37562d2862903f217426e9c3bb07e1374620e83df08d124de11a8231126d) (ReplayFast.packedGroup 6 0x35c6fb4da384fa368a723c0dd1c8d3ede06d8ea89f6b06a419e4e7581be18da306ce750a4618327d9c4930c6d1fae2d087ea9edf3dbc0348ea89f630b04350830c9f4f22dc2ae8fa69f5f03d42554fad888211f431b4fab8bbe3ea630f86369f4f1b8445c4fa58d4a12d27d1c7cd0fa53e863e287b69f3f16c42208f9d8f1e1f1a7cdc6b90d363e66160866a9f2f1a7c3354f95839207ea7c9c22b063d37961618de505ca04e40814f9183c209aa789c6bd1e253e3e0768f849f1b09f40f547158f0e1c527c5c62905353e267c086f49f0f12c4071810088a7114c302471f87ea0ed407f871f07953e1609b81029f0716fc0f64f818e42041a04dc1710135000600080969eff03940ae80fe9efb19fc2de472b8f0e1caa7bdc0f905d126ee1b5836306ce26ea7bcc06f1eef01b418f4f7580ca13e27b9c107001a07aa7b8c13d038525367b884e309be25327b8c95309b6256238fc7730e3d3dbe09f84f88e1b01e438645cd8d3e18a40fc85cc9edb180c1354311889e1812184c3110cc20c227b5c12701c612f40854f6981e619aa7b3c0fd000e02527b2c0eb02053d8e03e80a08e3b1d0c38e4f6185ee071c0f7470f80ea02b404b8e690e1d3d7e334865d061d3d7611181e29eb702cc1c44f59927e0d4450a45e5856e17923cdc7bd0f353d5e09c82ea9eab30945e985bf186512be25780fe9ea71bfc3de85dc9ea32bd42ea8aea9e9f0c04099831e9be310246f84f4d838e075a7a5c26503c53d2614680d10569130e1ee84c29bc71af41648de29e6f0b2479b4f4781aa02927a2c0fd1e871c643914f41878200a279fc67d06b21b1a79ec6190d1a1b3a718c37d048238c4330833e9e770d5475fc6771d7d3ce63048f168e171c2c38d4f3786ea3cd6120833e9e6710842234f319c7a3cc2396c7b10e593cc63d684ea9e5f07e41894f2d83c20ba21bcc69b06f21b5a795c06502053ca632586ce9e4f19f43634f25862a0c323f2c69b0c561f92791c6850fc50b2e16581fc9e4308dc1374f1f846e0a7a78ec67f0cd53c6e11b86049e3312842804f17879216d278ac1e105d53c4e16184a91c1d3c46211861d08d93c3e37b8502885b10b43024ec58cfe3b12786c67f0b713c2e03d80289e1305243dc4f0789ba1302782c4dd096918363068ec09e0707842dd433b85860cea706c61d1c193c0638087109dff01bc03584fa8ba307942e844f5893e13d276ac5f11da93bf615b83289c8f035422e41598ba616ea0abc15902ae0cdc7234efb827a0c7a76cc49f1db13be60f085bc9def019427d4ef5868608c41954ef3858619aa778c23b1c1d3bbe03f8df69ddb076c1354eeb8f8a16c2774c0d3053d3b9e30484db0cf2127c29483c9096a11043c687a09dcb19c425184dd1da53b8e2a086c48163090c058829e9dc3087c0fd4edf86821b1a76ec7b309fd3b6e1e5877300a53b6626e84be9daf19ec36243d387a616e276ac6f90ca13b4e1e48e3e9da31bfc3a681ea9d9f0a7c150823f03fd3b3625f87a70f693b2e12083389d93161c2c08d909d8f359c2df8d989c5f18247174e3f8a3a38fc3df4ec583c20b92761c8010f661efa760ce130d853afe30786c29aaf351c3538d569d7b042c75dc7210de93ab633d85b88a2f145c21087d49d3f16c425a87a30f8d3a762a286c49d2314fc36247e988fe1fa2747c7930f6d39d62518523084213fa728c4a11c87108c27f4e3f896a1e7c3da4e2f879216c2711c6070d85385611a832e8f231e443d384be9c1b08bc3e64df1876e0fb23dfc4210f7d379e2928de69bb700ac7474dd18d6a39423f8c6b31c29179635785e48fdf10846f847b98d6a1ee23f6c0331c1913be06484ee8fd71a4472147038c361c0a23bc04908ed1fa630a8dd088df113423747e78d723a7a3f2c6b91c5d1f760ba8eac8fb71af474847d9807a39d22e0c5a10b810a2602382888faf1ac474e47d58d6638fa3dfc6b31c4500061ff800086571ad419545b18b3e16c207ec02d01f9076601781d883af00bc0eb43cb80620f2a1e6c031079902660158098812b00ac04a40978056025a04dc02b0135042e01e810a821300f4084410d807a0432083c03d020d04060168100815700ec05540ad807602b2057c03b015d07b601f81ec83df00fc0f741eb807e07aa1e7c031079d07c601f81f081ff00b407f477d8d6a376a1f1c04107c50f9602083e487c301041f045c38b42170a378c7db0de11dee3ed877c8e971f6c3a547418fb61d02385c7db0e151c4e3ed87128eef1fa43bd47498fd21d22392c7e90e491d5e3bb87568e671ddc39947a38f7e1e8a3c7c7bf0f1d1cc63df87308f9b1f743ea47c38fda1faa3cfc7ed0f3d1dfe3f687c28ee71dcc3bf47af8ee61eba3c3c7730f0d1ef63de87cc8e9b1ef43a647438f7a1d0a377c7f10ddd1de63f887788ddb1fbc37647458fde1d12328c7e70ca11f4e3f286508beb1f642fa47078fae17d2382c7d30be9014e38380528dff1c1402946fd8dfe014a37ac6fd00a5003e37a800e8de31bc400746f38de6003a377c6ef001d3ae61e486090cf2111c047827103a616d26f0c3710c361ac40a482351bc11dc63b8877710121b3a193c6b5064d0cbe35a832e86531ad4194432d8d6a0cb2361c6af0d851b3e35886ce8a071acc28145078d66141a27fc6b309fd140635985008a0b1acc28245b38b3e)) (q (ReplayFast.packedGroup 6 0x12620abc6bd02ad0f2e1ff83ca9db70fd476d4765823e1d92254c6bd0951342e0248d0a8fe310843f844eb87f213aa736c0e71cd93e5e3e78f968ef70fe43bd48e580f2239271fc4a11c7d3b4e33c8ed282170484085503d824a40f282dc45720ed39e605f8e788133030c04c43e388020f8a78ec5a31e39171e10f85c6a07f048481f4fc580663f12387c0b90e1d3e1e0908f869f0708347c141d78422075a82cc22520b513ce2c784f29e9b081c7a6501d82be40723f5c6150fd53cee29c8f3a9e9708847a547d982361f622e0c68b0b810a2610d82888fcf1a6c3f3473580f61cd27cac2191f2940e609b8f64a003034481c4fbf88123efa066c0cd20013be633f8ef89c0b00dc7024f21858e41622f0c2ab1e410f4e2f083d2a123188434d83850dad423e1ad8f26a11b1b9c54f45cba09a172a845c5df1f5611542dc50899c9e0cb2843c6f70d9d3ef622b863c9cb3089c72c44eb82420ed425e83cd1f7a13aa842c0d90149420e205847107dd416e209905a821712f4073810aa10300f409087009e1b3c340f1408781a202d481c80868c5b18b423d44af81ca049c0b484aea0ff035c836491581ba070a479c0d908ae3d8a3efc59b0fbd14ae28c890f11e614ac48a47df81ba3aa2045c2290fbd022604580890c09416616280288017188c00543cba0b20f2a779c6bd1de541f631583870dad41ee20e84409eeb102c1f542a180d23dd214cc2a10bf60a6283cc56f13e141de35d807d1c8a020283ac2c91d9503be09b81031eca03bc288506d80fa37da28cd06d0a2a146c28c88fca0e7243c549853915a908f611e808ca0e341c447a853511b941c629d8539146541be0c8851081ff038c07f506da0da247c28f88f4a0db149c2908aa09ed338f43d684ec8ecb0c643b2810681eb03d47b4409780ea025a835c593038541a603580670385025e05c8096a0cf071c0f5506586220282831c01b002604ec20a80708e131c2404b440d881a01c273cc0791cf1418628685448e7338f439c81c0a01f0364807505f82163dae39583e48ef712c41da8f6b0ef60f3282ec50d0a8d3e5e01181fb03fa0b347cb45c78b8e18940fe505b8b6e178a82ccfbd09d1377e6ef8484a0af050418f505588260f62829c40f07d94146286854aa09f03540504f1d85823c72826c3b708120f52825c0c50876025a812c077012d39b608e8e6d02111d963b2872881ff046c07f9024a0931a6c36b430380f6033405042fd86060bf43355047844a37ea7a1c0eb1e854116009801b00e1410e008801900e14106076810291c339a44704edb80820ed476d50218456178a7bfc1231efd020603f80810c0913ce20a8135099613ca73cc4650159239613c80aa91b700b481043e3876a16fc1f14735819a37da364c03301aa01c2297c35b0d91148e29187351cf214ac2978a308a4739dc39a429191ca0a4429185390a6a236a291c29111e614ec51842918a4e147c29188d6850f0a1c1488604a07f12f4084503d81ca03f204cc24f013140ee3a681ee9e8704ec08141d9840e071c0ec40ff9e8603fa81cc085050e02d23efc0df0fbd40de01883ff1c7940d603c80aaa067195c1ad86c6a03f407c0bb8161162540c6135827101ae0282817c4bd17052f6e1cc838f17b50e961d28bdb07522faa04dc0c101350e961d083a517b1400e0418e269f8b400c7e2502d808a011c7af502b81762d1a814cb51024e2ea2813c11b204b038c083500d8cba19a40cc8193062540268048c2107fa30ba749d00d1d262f02811c12b02462d82810ce3d0e3603fa80fcb8b02be2c7a80ec0c1203701dc04a5019827613ea80bc0cb017a2d1a80ac12f01d2040a809c137038540460cd82a2a01f115c0504f579eae0c7a806c213041a2eba805c031005e2eda804c4050802306a803d00702e605845a7500796ae05745c54f6781820324593491992322472470c7191ecd237e47085d511bd4016016803116b53ffe7ff8b1f02e22d5a7ffc1731ffd400e00c80550141400603d80b49fff05dc5874fdd881a3f727fecba302ba2e327fdc5990d892d665ac84b118193fe651c8a370baa28d23fac1090fea13a248dc58d0d891c2638481c0882310447f049198b46169448d85d512313fde5fd86ab18613fd600e80a09fe716ac5d14ff1823a04223bdc77b0e4d3fbe020803d16f53fb647c85d511ed3fae32e86670b4a169c26c8fdf88e20faa2c1c5830d4a1a9c5fc458397fa1aa461945758b062eac2ba8ba88b073f7c2c1857d18613f7e616857918553f667ec8fde9d3f18241e48e9e9fd33f8c5d14fe7974612c45d44fe5856618f27f1c58718353f862d185a707b13f7e5d3858117511ef63de86fe9fbb16942d384c707d93f6e06c863c9fb316142c38c2a9faf39a404a4fd585ee2da22bac575174d3f1e01a8fc68ee7197433485a50b520c34187838103f90f3e0298773079d3f4e7e98b2d02e22d8a7e9c17502f22c3a5d8cbb10b562fc27e4cc3502c63f227e8c17116c93f3e7e78b9d07562e6a7e7c3ad075e2f627e6c19b1735107e1558638878f18241e3841f088d3f2e1e483df18313f265ca8c3502ea05e45b28b2f1f8f03ac7e2c07d1c4d3f0e32b86c486531eec72583289f83159c5694f038cfe3c0a2e4c40f0b910bb617684e88b93087c2e44fbf876e0f627dec77b0f593eee10e81fe9f73) (q (ReplayFast.packedGroup 6 0x1b84058827f142e276c490832f15ae179c49f432f868a19cc2508149065d179633985e48b9b1ad43b487e081631b8413f80b103e73cfc49f40b184fe24840588ac10d0e137424f8673142e282433e85e70d8a1b1c56b851306b605244b381f30f6a1eec3cf87c31c9612d477a83c3072e240c35685d30b9a16e4441cf5115e11bde0a485210f71192e10c81fc8b630d4c46640b18ac602c2254c6bb0c4a37f2058c6e10162282413f887f11060b24350867d06b212a470c43d38dee390a0c2ce4f0a0d02c650486b704fe19cc160867d0dc21b1c3628a1710fe2b5c490834106b6144c0a48967046207cc3db87b50f761f143e187331c960cac77a832d135a0d7c1ce83970c9604542178e21030a28040588aeb1ea216c425886ac83e724840a48f18816318940f9831d0d420b0465783d31e3a37fc25382af0161282613f893e94030d7c1b289031e5e2bc23ffc0470d7a189479b824103e6053488c87fe936b189471b497b9c5a3aaa49fc6e10dce2bda49dc6251e35240e1b28363135922d610d82b4915b168421190e28f3b0d1c1a189648b7b19ec2de432f8a420cba13fc56704fd179e33e8e9088ef0d7c744427f8dce188433985e7212211dc33e8f3f0d8e1b1450489b506b6144c250856d0d120c5c49f8a0109ba1e744bd8367045e0a9c83c861d1ca21edc3da875b0f4e1f0c13f84bf0d5a07940f483dd0ba6173c508479d8ada280425083870ade1a5c4f8908b142111de56a85470a3228542b6837f09e22afc34b84dd0ade2bbc23b8a7d07be372a2f3c6e70ce644b433e86c70d8a0d041ad85130ada13c456784a12122240c26e8c130f3a25d41b185e68f3b0c5c1978149115a2f9445a45e7894222f449d89750292437c11882a706561d3c3ce876f096a1be41e190c70a0a26fc2f391112251304e34384dd2122128433983870ade1a5c6098361137e2754845ce5107be3b32609cc1321160cbc6f681491159422e45e893b137e052411890d09207240c4e48149065d2b3e559895d093e42444e78ded0b3e1684567908b15a144ae0a48dd097cb0a9c6f68be522562fda896c91f068a19cc2a38ad50a3212840a4832f13b215b41c2912d09e22afc4d584dd06c6371a899c3350c091f862f887e08bcb128428f85e4a2631134302512f9c9e3c62896c4a10ade15b453e8abf1ca213743438ecd07ba0f7c6ea8aeea25742dc86051298912109422e4f4581c6046c7a2511f86b2447a197c6b50d120d8415b832f21e1435e04490d6a24f1edc3dd87530e66392c1cc47578eae1eea892c5151ca141ee8198f1a9bd737ac83d5123899213c2890c039006e16f288fc37d21313b4e2508ed29e0f127c783511d8bbe1732791c5a11e45446e2ea8a588bcb0d1c1b085e4a23319741648377213a0544657814d1c4d445e35084a8a22b08bc15390ca8e73020405144e589ca139c39c504da09a16e2889c47d088917c62f8864d064d44460478254a21f0b0c19f510d8a3e3c62885c51f0a72245a884c16518f9441e1e4907aa20b055484e510396b23052880c2c30fdd43fe0a48f02a1bf37a43d884a10292437a3a5c1eb0e961c9a2f2c6890bc943f612a90c7036e1c22781c4a11e0543ee0e481fc8e1301dc060815f0e113d167a28106a1f3052487bc55315c51bce3a686f29bdb1ad415b8e990d2a37b287ac149065543ce1c08e2086570d8c11a832a87a719fc1e945b18c1616c21ccc3450462432c1a280931dea0e640c350f186c23bf27cecf9d21c143be1a28363046a43a2328c4b50f461942876c4350c0943ae2d086150f9943a60a490db21cf393c19550e5894a19aa871c6150df5438628e8f32a1bf14142f9832a9e0b127c78250dd80fa056a0fcc1f90615436e0a490b4a1b3007408150d781ea056a844d08921690cbe197876b0a0a17bc3f150d58efe1c123a1c7430de5434e11687cc865f1ad43da87bb0fc6392c2f8832ea16b147485a50c789421484781c4230a093be628e8421218d0ee62d18ef907723c0a868c4231ba1433e11f90cd83ea07421eacf7d07aa16ea458c345068622c2796c67f1e593c1e3438f069e073be478183d588260f5278ac67f1e29432e049861104a9432603580650569431e70d90b499e333c469e8165190d431667e8c9702e235f2861c6110f99430611382b4a17f05f40bf8d7ca17b04e47b250bb84760b0c1ab833c9de30d5c77850b98846141a85bc06700ca0c7a79ac37d1e6916d633c83c90b6a42d625090b09af735246bd815f192542ce3db87c50f1a3ae2858c4210a0942be04080a0a15b40c403e82708b6b3e842da43b987721812855c0d7014942a6113831ea0eb0dd483a4eab86f642626c3cd871d5605d40bc8c4a87cf01241f38028a14f08740fe50a581b241b27c5c1f91f153cbe34f8f2ea14714dc2908a4c9e3f09bc1818f1e877f0efc25550a18d6612843f0509f863e0ba22e2c7cb0b8942761648377067d38b616187ef02a20534713837b1d62388435081f305b6129c77947ef848238b22fac4210bea1f3472587b70fdd3b7676e88008e631db43b787530e6209541d781869ddb01f4051423984723bb284dc6e70dba2aba84cc2411c1d425e214815692a723ec51c809312a54256152863ea12700dc030803500be0c7c17150779d12194c3634e9b8baa3a6a1f4cdd50b9a103c1f44499892e) (ReplayFast.packedGroup 6 0x1b8458147d7a10e1f5a50fc9e1028a286a3dec47f083a3b9a2edc7bd0bb528763df8fa10ebd1fc629287f0942328745088f73143d1fc630880930fe128763758a1c9ef7149c76a4a1f8aba287a7b9c6e114393ce600f802302b51d2610d81cd050607ea392c7250e923dca799c07501553c8e49f8af30dba2bd256ec26720fd11162108611012611141fe8adc9e2f17bc1e48f9c9dd71094244845a9dab128c7214e7b80da070a717c7b10a052b762928f3292431bac4904ab39cf64072529c559159926d61a2834311651cc637081450e621bac55147318dc205144da8731156126d60a2909a8e631b840a288ff068a19f48478ee312aa28f436282311d32024c30885130a7a1cc40a48a9891b7038c46d493f8dd624fa456c6b31159258635e89b491cb19e478b48b1869e4452439c171217d1f4e1a388b089a71aec269476b817a23923afc6791e711d7635b907a8e8717fc88c45ef8cf238ba2e6c03f1f11153e18a8f7a87670adc5598cde865f153c5664145a0221b9c0a242fb8aba02c20a2d04d0dc20cbc57286e11f4a293448b85ef12c2024c30882310b9a14dc43986730d120adc18b83611d321db43b587310ea611243af8145028e095c56e82fb03a6071c3a1867b07660f522f7c6e104963b0a2e6c3491d850cbe33986e10d120adc35a84a1065e3bac2f7851d1daa1f4c4988927116619ec7d286730dc21a2415b86b5062e0d8474c85cd0ed61d7479182fb125607945294eeb865e3e9433986e10d120adc12590791daa3bac498432f89423e943708689056e1ad41a0832f212a14743e9908b06923c9c4b8432f868212847d286e10d120adc35a90790a3a1f4c197908a9dab128435a814921b63b5484445ef89423e9433986e10d120adc35a894711ce08c485181490bdd42564a3834911cd422e4988def124d41e68478a5e8fa719cc3e9504f882a126a3e9c59f0ca20f2430487d2a09b15743be50118aa61df27d6c4930c793e963738fa50efb1bac05845ef8efa1dac2f7876e9f4b157479286e112621b841978ab78aa62b92485cab70a42242a7acc67d0d893d46498852115c93c9633e8ee29e3f128424f8ab89e3b019424d4ef780d23bda6f5c41d1bd53c6e11a83269e1f0d141a389309dd7423c4594ec3a11e25826fec1d31bf936f61a28dbc9d73137c5474e49833a404220fc625083d38de3128638885b188c21647f582421fd23a1c02f0e860762716cec30d9d0f4e1e986f094a7187c5294dfd8ba619c430485b29bcb3c3c3784dcb846e1894155829a9013392c404876f0df2128c36785eb0a0d36f60a48efc982711f431e4bf78292149485847d38fa61a9477549d98c4627625f2c52121fd173e30f85ce8ca3167c1e48650822f04bc08b4b298112129a577ce91085214fc32c81a90a2121f6339887c95d70c9c72486c295af0b0c17580eb1bc92b063088ef894a7177c5294abf8ca63a22559c1e90ed61d7c17d4a7f8942127c5594a53a09a173a50ac67b0b9527662448636935b0a6410f8ece8b7708d42dd49ab8d6a08c420e90c292cb19f41ac8f128bdf1f8c37c85ef0a09240e044815a910301f4827444981260f2430587c50f1a1d4c71784492196174c23e909490fb0f247d28e2e8ea3029c15146f18c321b3a2f2ce1b1e0516ee30e841d0df5150e2fd826e88d711f423543d187a20f02260c5a121c5129682c83c083e7041479240b18162423c2a1893e81f719ec2dd40b183e61b8426080fb0bca25941ac84a509e21b8405886730a86285c529892113b62b0424f84dd01260c5c6f68b29142a2fda07dc6e103e603ec260c56712cd03ee2f28965016207cc370867d06b21b1428982ef094a13c41a086731356150c50b888114a621f456082310126127c26e868713b226b448191150ea21d3c3cf87a71bd212d425b8ef5064e0f1407d8147057a1bc43939027098127661c0862515ee326c1cb839b073a32446458c7b063a38424d5c5671241259625284f10dce1794058835d127e15345288965123e2afc3f380930a6e13744ec8ca3062e2b5a252c6e10bca0d040f980b115de19f41ac86c50a2612944d58aeb14fe15844b34a7f8ac2285c52982311d321844049876d0f1a1d4c88a90cb0abe26b41528a7f0c4a18f420e911295d715844ed49ab8ac22482252c4a50d761a844d58f1d0b4e17dc1ed856112ce294c4908aeb01260f245918af7a10a42ac31e4aef8ac224fa56bca151b792b3e29b891e94fb1ff43a74a15a16e02924d5c6bb094a1a844d54a09806e00d417549ab8cfa3e622f2c5431e4e24fa2a1c56703e50ee6124860483e71b842f281f30bca0ee41ac8a0887731b9c50a85e50d7a02c4291854315aa188421089ab06ae08ec85d83b902862ba485990b493571b9c3f389d9058602c44b28a7d13560df479a891f03223bb40498c7d073a327253ec61108421acc1b382a7045e1f44577837f0d2d172e30f85ca8fa3168430b81e90fa128562f280b1142a1b9c1ac8a50942b02c452985e50dce2944504c37f20ed243e3c687c50b3e18248698eb88b97177c2e585b88bcb179405888cd8cfa3a7245ec6090792108431087bf0f6e1f143c68e2f0ba63eb22f2c93f21221b9c4ec8ad5142a0cbc2f2479d8f3a3d622f2c8bd123e23342f2890e940308dc1558f1e8fc305543f7427f8a7e1b2a058ca091e7e)))) (q (q (ReplayFast.packedGroup 6 0x11063058e0c86df1b8405941f981ae38d2059c1f901650c961558fac85b71634288428192ee0dbc4be41878a6a23ec29d8a38816702cc36e818715ea43dc0c38af50502288c0598187155e147c19b86070d5e167c336865b125e0d4c36187f90fe61ec422084231e06050c85d87ef12de38344d84281830e0cdc05986070cda0d1c14082db064a2abc571851f0d861fcc3d8892f17ca11062ad8a84864b1b7405942db830e19f47914281830e19f42a98f22830f061c2ae8fc103f31ba405941878aba02cc0fc82810166157419b86070cda1ba40c3835312390a062b780b30aba1ba453d41f98dd22a7a0c3cdd90a3e3b02059c1870cfa02cc5858aad0aba2bcc0fc8a2106fe159c2b6892d0a8e2b24278852d09b6371a0fcc67d01662c2c0fc82810ace2b82140c2b70d6a19f40598b0b0aba2bcc55683370b3e19b4140856d15910a0625086950fc61ed4892856f150507e684889e6830f19f40598b0b0ca611da059c67d016626bc1b5867d03f2288419b8aad030e02cc4d7861b05022b842278a830cae195431184670b3e1ac4221896d05b6002c1228247084a128444b889b0cda196c32c855b0ad62bcc56484db0a2a1a3436787d71006050c3cf87a7064a12dc27a84bf078603e408283dd01ee3d0216dc67d155a128405989af0c36061c3588899112a0cdc2cf866d14b60b6c1e4851d084215cc3e687050df61e843bf878904d612d43af85ef21c21104093840703aa02447314443a17638cc0a1844288cf18243058a5b1c6625b2227c4a10d62167c211844f0f9a182c4b6823b21760d5c70c81430952279a227c42309421edc71584fe8503159433e81f9144202cc4d7861b030e1ac455683370b3e194c54181550aa6158c85d8af3159225b426d868d093e3cf4305880510061f343ad87a7097e0f741ef8467160a0a0430f85d0864f178c31f4325893e0c9a16dc3370cfa296c3048aad0792061c44c88950b3e19b416d837515c109ae25083c90a3a12e20fcc67d03f21b8c579867d068a2ab42ac8ac90dee154c57041f98cfa24b2059c67d155a07e451080b304d62b842a9844e84d72a0c3718af306ca09ac40087b30fed09ae79e8559159102ce135867d03f2288455683370b3e19b4244856515c21284212855b01662bcc316856b0a2a0f74564868d09b612fc3d287a70f6642844018f190faa0c942f586ce864f136c25a426b8cfa296c13583370c122ab40fc8a21030e226444a859f0cda0dd4570892d068a0c9c2b28a82864f1ac430c841d0f9a1db44028f29064d0b6e52d86b1155a2bcc29485651506186423f8dea84d719f40fc8365144107e60c386b10cfa2ab444b83370b3e196c329824104d60d7c1b48ef106720cfc4f3896d05b6050c3f081f90616182c5708b050ffe184c221cef914b509ae33e8187066e19b432d826b08861f84570444f8dc62bca221caad14b6226444a837588421474250860907921ac42cf8a1d0f7e3b4c3db87b50f8a1e343e6879f0bde111c22086130972084c20280c5024e176a135c2410c4a061c358867d155a0cdc2cf86570caa002c2698a8315c2186421184a1125a14841ba8e511de21edc4b6860b0f99061e33e8aad066e19b432b8655045a17a42218ae104d625b411789af0c4a24b42908187049a024c52d800b150639443db87c50b66174c3718fb315e5061e33e822d04d625b41188a210cb6194c3dc82db030e0d7c1b4833f13ce068c70541878f720b6c33e826b12da08bc4d78231144208b42f685f308862b8455684a1125a0d3c290844f0cb60dd419f8c8f028614143dd8733075a061a1bac37513ce1a3c76e86ce8f7319f4135896d045e26bc1188a21045a110c5708aad094224b41a78521089e196c32b86551d9641d464b835f13ce152c347800b07a62a0a254c5070d1e421a227c67d04d625b411789af0c4a08c45108aad08862b8425085ed045a195c32a892d0e6a1fb429082af1d660a7c4f3835f0d1e0f4c5418e2d095109ae33e8aad08862b8425085f30cb623944d7826b06820b6c1ab8a21125a052429083650a0a1ee43dd8ac91c963bf487989e684d719f447289af0556195432b893b0c4a2ab42218ae1094217cc2f4822d066e19b4135826f03a6023c4878a5b089e24b431d85210ba613fc7d085b2921f0f247ce875e91cb19f42218ae1155a38ac33e890f13ce1a3c11a8a212176050c778835f06ae2ab42218ae1094217cc2f6822d0d620cdc32b86550a0a0f4c47287b6921f19f411a8a2106ee3bc2472c90f150612a60058a5a888708b433e84431442441433e8443144217cc2f685e9045a2ab419b865713ce1a3c2548357125a25b41178369135e18942698a5b079214dc04984470f121ff63fe86ce895319f42218a21045a196c0aa833c888717cc2f4822d0cfa2ab419b86570caa08d411889af12da1894254893b0556296c21983c91ee63db413781d3011e23943e3878f1826110a7b9c67d046a26bc118896d0556189411682e104da3f6c0504ee789b62b22715c52112591fde5f2892c8a6b14d429c88e28efb14d42f787f70d850cde33f83370efa38ac36e8b009c571df433f83370dd2157457343378dce1df20fcc37520ea0b6c0fc4157866e055c85681db1c5507e632d865303f1244628f891095ff132c278477d8cfe19f457f8aa70efa19fc33e8aff0aba) (q (ReplayFast.packedGroup 6 0x50c24e85631d5e38e478982d71de225ec0f286130dc21b9c2f689b315ca2ac4584822f0c2e3d442d0868500162b0452f400b80162a1c78184b90f6e182c3e58b0302b2170a309ceaf0c261b7484d8ae3160e25bc4d8910b0b4208bc307861709723be4542800b14b9184e4b68b05155a24b45858ae1135e184c345852106d639fc1e9875915061ecc00590b514b51b3e79186e3127e1ba458546cd848e054484e44b98b42185425c46af81b64302356c4151cb514ae205807087630ec428c852b0a5a2a5a349c0b102a91a06373889c8cfb15b416480b314120d6432d866d913a1b9c451465b8dc21b7444b45ed8ab215b42b1865b12ce257437085ec8cb71b8c375896e88d70aac72a863d014e11aa32cc037208d194605981db15ad1036024840c8c8b370464e817d1a0517ce33c85290ca1176e0f287508ba31a3440443558c1e0d5436145c186160684187444788463b54747846c859f128c85c41558be6174457985ed15a6179c2e88af3211e055207dc5df01f5055648e8a4f0ba22bcc54f896302aa284c1a482310c8a2bd416783c307922b9c2ed8f7d1d5a074c2ef825715da1d3c30987fc859f247416785ed15a62a7c29b8963012618443c785c1088d195620583ec8c8b17b47e045d18bda2b4c2b385d08bd71a442f545f38bda2b4c0aa8a1306ca159c57a43b38d260eca2f6c155142624740a482cf0df22a7c2908f188b8310742b28a7a89a716942d185e2859f134c579908f059d134e0aa8a130ede0d1c2698e170b82275a269c15514261dbc11a89a9123a055450986bf1e461f9426989d71b7a3f021a5c34b0c1e08c43b787fb0a4e05243618645065917a62cf8609083a1c1a167c76f12c605545098e9913ae0d0c3aa8231059e26a431287e515ea3c8c1b28ef5016624740a48ad307023a445278af72196024c15283af0756323c31e8c7701ba3dc2167c76f02aa284c74c89d706861d5419580b321223c8c48e814911622b4c7488a4e848b08940f14157859e091419f415582aa44040ab45e58102027a0abc5e902ae0d6457941578ba217a44d4837f06b22bcc0ab85ed13ad055e0ab89630c1e159c56986b306fe0a9c11785e50d2e2bb42b785f30fa117b634d8e888bd305542f4837f0675140e210850282ab17b40aa464f884e2582324c0b305d60b9c1118efa8bdb17b457a837f0c923cfc5794649923a17b457a81431d12055c4b186490df21fec79d8a9e8c931a6455e84a30a4e14022f9c42314f517b636685e99e7e3c8a281c5250a061cb46eb45e58bca17a41ac8f228bcb17944d487e513ae0da457a85e5135215b455e86950ace2b4c251862b04820d7c48e82c3223e3cd457981430a4e1a5c2b781a715da140453d82a30f6e18541ef81e50b8917ae30a8e1c8bd317944d4835f213117961b58af506ce1f9c4eb45db8d021a2c50a8aec8b831afc8488f228b6b0d5c85d82c31e2a42f4762452f80fa00a20abc5c110f20d5c43b852f02ae2b4c527891d0a4a42ec11d90ad03c22b9c0a181d30c1216d454f45c1923a42ec2e0815582aa2b4a2e0c62115ea187c576868b0c4629ec778835f2176050c37888010f66431c54f452f9de214bc1bf8af48a5f21dc43c8357217602cc35e852f0d161a343478aed157a275c56b85a51bc6076c594452f8bb62bcc819852f0a2617022edc6cd0ba31afc79145c19de242ec43c8877212e2b4c1af814304761af40058e0114f6106c6f245bb8c360dac36745358d76439228ac64f0c920dc43b88e1489a7134c1b089d689a71f941b189a8896b113c57a84db159512a678788d506a628921b7c0b3006e00d417441f38166018401b803500be427a059c1f301660dbc25a82fa8883188431b43b18a6614aa1b7c4a903e6157433e836e82af055c85d436f81661bac55041f383e60dbc33e8337a1362ac2197c40f07d50b862cf844084d71ad42dd407f8bf601fc04f8fbc83e702cc33e893f06de19f42548ab70cfa0dbc2548a5306de12a427e867d04d627ac7a8855b150e0cbc059866d0cb6194c26e86871daa1ed417087a70f86289478386ad06ee07ca170c7b50f861e9c3db87cb0eb60cbc1b780b30cfa19b432d865309ba1a1c7838ed90fd61ab408283dd16120c541d583971baa0c3c4d981e50c3a387a135c36f016619f40a2826b0dce2892135c0b30dce154c197836f066e19f43368ae509420b8452f86090bde3c5c210851d0f821f1c3d887a30a0a09ac0b2893085c30dbc33e8ae51146229c0598689065e0cdc32d8657086e156c543851505c224c41d889b309a61fbc12089610f6e053471487cb219a074458481e50c2a170a1d8c31706ce0ec228ac317086e3aac4d9836712620ec630e8ae508463abc2b9859f09ea25c4305822f054e0d3c70686fb0eea1edc3a790fd076113d685d81a91de1134e2ad87ef150e050c863893082af055c778449b8c6e18e406f849a897f180c22d44b988461792197c4a9065d12de3438ed8865f02cc1b7867d15620cbc05884b58dd602ca197c4b506de19f42498a5f156212dc19b836f0cfa2ac42498a5f0c12123c543847d220e1e2c3cf877f016621f41b7867d1562128424f832f15c912de29b8930896b0cdc05985d50ba60dbc33e84a91f522c22254c6e7016511de2ea85c088cf024c78b444f89c602c2221c7bf1da61edc35287c50bdd) (ReplayFast.packedGroup 6 0x7544568e628973089432b86810d8a162c3e882250d021f3432b8ee3063640cc05285f70c6e08a43b982b500c6103c3f08743044a195c362853d0a26169c2d18ee307b640cc2ac855b09721d623dfc7bf0ffb05c40af8b4e8fc32c541ce838116411f4611286810cae246a3acc5a512d6251c4ad894b07be1d6225cc5a30b4a024c52b8a3d13de29645168a4d0c161ad4118814909711f362fb86570f863fec31e4681863604c434087c38bee18e431e87b19f9e1e3e11585c28d030c6c0988497044a40cc3408635175a0eb41ce8bfd182e0e0486046818bee1a0431b87738452134a340c31b026217dc31b84191fb2056230bc5f708223f842098636892f0c6c11290330b4616943c7843d045e185c3b9849702621a040df84110ebd125e1129033092e16942d1822f0b4e195c771877f21560f6c33b83c901262c8a3b9c2250cae185c36285a31602162c3758680892f168c2d2849712d11a062d185a5110519de2d185a50d02295a30bc5d3093317dc31b443d8b4616a438341319ee2070c098806b0ee50f5e591843d18350c6e03485a50b46019c2f185f71cea01a42d285a300ce178c3c442518bee126431b422584a20c6c45382250bee18e431b8227063a1262128c31b04a2089433485a30b4a16a432b822b0bc601a4207841907ae3d2c33b861705d519de45385ff0cd23f1c16c833d0cba199c80a84a916e613646038c03097a2b321ebc22b0f610c6e11283d704a20c6c2ff86690b46169433b822b0bc60b6402d8fc7066e0cf45c586cf0dce288c87c892e8cef0b64605835310460cde2ff86691f8e0cf4254431b86360cdc12882250f12035c30bc26715ba0e468608f3706b90cde12885f70cd2168c2d4865705d63d2c31c431b84a200cc3a18225045609442fb831b0b86395c31e431b844a094411585f70cd2168c2d486570b860bac7a5863c84a308941eb85a50f860c6c12883370722416430b4391844a094416b82dd07ae2cbc5b28c0b02fa0e443e846178bfa168c2e1845d0f9a426c1a38676866f17fc2d485a3044a1f0c18d825103c60b5c13785e105ba0c741eb85a5114e28944d9878b06c6185c1a287d120b20cda3e8c2ef16ca305c1808f4517050cde3e18a250b52168c112831b04a2078c16b85e113660d8c2ff826f063a229c3c582dd006e106419b46178b4a302c5ab90590832300460384b11561094611287c306360f5c2fe85a30b4a185c3e882d904a2178c2e1841308ba1f844b88a2514be0d0c3fbcb1f180210ec60247e18bfa11743ea8b1f1802301421d86e714b91f561a38351128909465978bc1181609444b8834712891f4630b86690cae0bac3e1835c893319b424c86ce8c2f08943e1831b0bfe168c2d2827104da0b6415586170bc6104c20c805b00c61f343e38363066f0cdc180865d0cce19a43318657036206a475b46778cee1b9c5808a5d0c0e1df219bcc1516b20cda3e6ca250dce288a30bc5ff0f8609c411282d90eb6092c1eb82ef165e2f045eb8e9316ca3d340e3873b0e421d140f587cd0602185c60b836311aa40340b88bac8f9b0bbc8138b828f8f26cc37389b08f8719b43a147a381a618f22f6c6e7125d0c2e373896e844b0c2c7e782250bda1e8a3dfcea516a11d4620c84d28bdb19a42f6822506de1d422f6c5ed06b91ee610d87ce8bdb19a41b78742861716942d485ed0ee20c2c10d81fd05561ee41ae818b1e6d1ee611287a2861717b43b8865d0cd2065418546f180d2019c26945ed8cba19a43dc85ed0de11ee632e8669061617b62fb85a30b4a18f431c8417043e178a2e0c5f70c79089601b865d0cd2168c2d482250442078c15587cf0b820c2a112c5f70f1208942f647b18bee17b23d2caf1037e24aa3c5c5a30b5200dc1108e6103c513362d285a7099a0fb22e0c5a50b520a243b8902d0cba19a42d186570e5a3d2c17380e90356170475a4775975e16ac5e643d78b461e2c1eb878f0ee216943ba902d0ba617dc33486570d9e1e94396822105ce04bc24c86368f4b0f5c334865705ca0f5c3c785a50eea1e942d287750e851e961ae8751a05a197433482ab0562099c3e7875106151e8e334865705c91e3e2e987898bee18e23bac8910baa2272340d11b14b90f5e2e985f707ae18e224bc96f0baa25aa1ebc2270eea174c32e85f70cce168c2d285a70c6e1e3c3c482c90d9e1a04583848f0932125c7d983eb150a050409983d714ba136484d8fcb15951e3e2d1878b8b4a0b2458047899126175444f477f9556175455747758b4616945818b090baa2c2a3b8c65d0cd216942d4830d05123d7a3afcff3172d1d4632e85ff0cd209b43ad82ab05620c3c3a8811103563ad23adc5ff04da0aac15887ce8eb3308c60c843b16491d5610f87ce865f16942d3832e8ea3197433485a50b5207f42e043a5874a2e7c5ce839f17351cb62d185a904c61c1e11081e28e0b3f4459746fb86161bc60ca830e8d9b2efc2d58c1e8d172e8c5918b8d0182048c559467d81e2400a30bcb4d182e09f45eb415982b20552309c6e102a911ae312846a8bdb18f42e1c41709a5127624e85870b0a373224ecd970b023652157c2af1c6d0b2616486e716110b262ea86e7160508be49789270baa24aa0fbc6eb02b302c4551400b86ee15b4350867d059232bc4b287430d7a3ac436680b31bc6129c0fb9117213a))) (q (ReplayFast.packedGroup 6 0x230439a813706de2c72208c397011d0dbe0498e111dc626f2178c08f06be02442fb85ff04a625e412ac29b074a18e2129c091107e2104047835f0bfe19a44dd87cd067d023e1298091011e09544ed86eb13d1094e048808f04a627aa164c15313d5095632b86c504aa174c04885a3011e2784819893d0c1614f477189d3137a271c23388c084ab024404785a513ca168c4f0822513d217542c18bfd0dd60eb44ed85971759094e048808f02a71b9c4f4408f8592054c04789810e6226c2047c2c9011e095412982ab06b90b26047815305e219b4164829d13610b2611285a30b4a0b2418b8bfc85e3023c0a987c704aa1dcc031829c854b16942d4821b03fd0a7614e804705490abe1788b9c854b17dc2ff837b1cbe0a763e686690fdd09562ff85f704aa39ac04883a50f11020e01a85a90b4e020c075802884ab054c3e3808f853a094c0a9835920660d0411280910bee17fc18b89b1144625bc49782311d321db43a982af074a023c2d7829a811f168c580860b0bfa0a9431a877304aa432c209808f08ba2972157d03312de0d645118231125e227c2d18b01044a19a41b783410bee195c31c8637055e0a9439682ad0822432c1748a5d075a12443e8813700e10a761298359044a17dc2d18bed053a2ff431c86370e5a10445d88a1b0e622c0214ec35901220e941c482250bee17f42ff8677167a0a7431a877317ea103c23d8bf308ca27dc3988a848cef0a3433b45af8cee0a722cac171162d0e962d285a90743087c0ff425384a62ffc1d08b73044a2fac0ca83ad173d0e861128beb012219a42d2865705ee2f1c6fa82e4866f2db45c185bf16f50c6e5c38b6705ee2e22129c0910b4a195c112866905ca37d40a985f70bfe168c2d4825300b2010c41c81e305560a72129c2250cd2195c17381530bfe094c19e831b0d7e0d1c3ea83370bc2260218dc6690bfe054c129833d0122169432b822505ca37d42fb83a113022894819843d074a0a740cc829a84a7094c18d83a1936a40cc787431b844a19a41b7831b0f9a260218dc2250cd20dbc32b82e701d6389c04180910b4a0b946fa85f70bfe0a74151843d20660dec51242f19faa2e62129c2250cd2195c1738fc706a60d4445c85e11165054e04885a50b5209d410183a107122f240f485af02a62ffc1a38343161240cc4b541538b4a16a4048827504060e841c48bc903d208945f685af046a168c57e82f716ea0bc4334865706823c6c3b6875302a62c24819896b054e182c12981d30635054e2d280910b5209d410183a107122f240f481530b5d0e861d086690bfe0cf43ac83590b4a07a4584809104ea1b9c2ca47598cd217fc1d08275067e16942d48091040608945e2819d075a2e621d0c5a50b52024413a8203044a1d645e28bc90662063c5e383a117311d6613a80910b4a1ffc0f488910f9919de0cc8fce82a7169444885a315fa224c11a82b70b52169c33a860715d6144c33b81531c8919de04885a515be147c3ac45af942207a44c04595960e27a40f489b0892f161460e4225844a3f840488f78881b2e945cc85bf1759101e2008407183909465db81d91799089633b82d9044908be2d285a91f75089633b8225092e02442fb85a30b4a16a432b86370c723de411380df0e5a07fc12886c51df608bc0a08595111a1dd43af87a50b7e2024206887f037e207a117c091092e17dc31b8639044e094477d8f3f0cee1cb42d285a903fe3a4c32e8f79044a19a433185a30cae16bc854822f023204cc7f58d0b0efe287c580477f9fde40143bf875f183a30645bc85850376101c35284bd1ed109462d280910b52125c2fb8639044e07fc33b872d1ef208942d185a71006094416486cf16022c1c746877f0eea16fc1f58c18901330642d58bb8900716bc11246778cae19dc3e0c6c70d9d1dfe2d58bbd09622d4a3becb23165612c4587467784a2089424b80910bee168c2d286570c721b1c7d982270cee42a477d81390b5e0b2458083c917460e9c3e045af8b4616943bf8aa884a3050424b80910bee42a431c4225892e308404885f70cae18dc31c80df1ef2089c12890330d8e3cfc16c8efb16ca2eb41128c33096216b64ff841f938e1cc45574225844e125c0a08225165e05c4411881f1cb1094624b85f70c72089c04886371ef2037c61085a30b52200c20f81e3178220240a08251111a229c41685af0b5a39f41a88fb3109e1df44314809892e17dc31c8227012218dc7bc8c210b4a169c61986cf063e3a3409c813307d62d945c18feb185212c425e8a909007125c2d280910b5217dc31c822703fe2f5c31b8f7901be30843ff8e0716ca094461984b10eb2266a128c4970bee18e4113814104a11ffe420889303d220e23f0cfe716a11f463af8bac8f9b05340a88e268f83301c60084b116ad1d6655581e9138d0ebe1d78ba28e87036c7b84681812217fc33485a90b4e20dc4bc883906c22604712833e89732f4c2c28b98892f16942d1822b01223ddc2f1431ba02a0ba2112c0d7208637da048c225063602443e681310f8502461129033087a12e424b8091124224ba273c4190ee50f6e375892e849b308431a8fe88123089432b86c50a2640cc2d185a50b4e15cc771853d07b623fc40e892f1166245c49588e7124e208433c8421094218441e485ef1d3e3c5c5db8f9f0f82100c2738091049a) (q (ReplayFast.packedGroup 6 0x99c56e82b5171a09d4151807903262e8c09187010e2202aa0c9c13d03863d1c1bd8ee306b903462d485a31e9603e4334865705d5026e045873d015e2f340f88719008607bc0c98ba30246026c019807b1c4e03842088c0102e603f204dc02d015e2f34045873d03e207bc5db820703d600fc0c98ba3024639a42fe8b2308ba034412590330d16026c1eb9051183d03465db820701a2089c15a8f4904ea303426682ef05f22de4101c133215107be0218227011639a42d185a9006e078c7a582d704962c8c600817d11c2406c08d8b8d0cfa2de20c9c22701161cf40578bcd03e207ac5db820703de3d24606802d031a064c5c68b7901ca046c17c85cc83df07bc5e641f19836168c2d480cb017e03145f08b4316463d2c24b81ef8b5e2eda057c1eb183608743e780af019602fc5f0828b168507ae1f98250815f02bc117830516f2046c17f8c0d034200b471e87270406088a057c21d0f9e09d42d185a903d61c9c38981ef17c20a2c5a18f33015e2c8c23184651e9630645db832f042630820f7c22f05fe30341078bb705ae0e34600408b8e46022c0f5c1f1045d022e0168bcd007e07ac0f78b790236022c18086fd062a0fb460d431583de2de407183150e461054205839f18390fb606580c917c22e8c1138efa862b07bc5bc872301c6197433486630b4a195c18a8c1d1fd6342c1cfd03f18310c560f78b790e4605043ec84bb0b1e13e2180c5a50b4e0fcc128878f18420fec7ef8c1885930fcc32e86690cc6169432b8c1d07f23fac16442518b46169418041ef84a207bc5f042a981723cca128c2a9181a0944063831484a32f3410482a9181a2f3401f802d0b4616941cf86fd07e609421cfc123062b06545d14301a0424022154c1ef04470e6c5f041ef844e04cc18f81eb979a07bc0f58123032e2e8a0f5c301181a0bbc3a3802d0b4616a404582a91842101c0f583ed038e2edc01b822303c60b5c7788c01073e2d0c05e80b906290e7e02285a50b4e19f45c68323142216fc60c847909aa0fc2154c2a906023034099804505de00fc3a3839f176e071c1f6cf8d035a2d0a1cfc22b0b4616a401b80710b860fcc60d86fd018a032c18acb231e962f82045c04f040e08241068bb717c23084396863501150aa6099804500d20aa41038209176e1e2c5f042a9816e01a401f85a30b4a1bf4128c407204230820f7c2ef0e4607ba101c2270b4a16a40ff81f1860a0bbc0f7d02716f107ae01f820d0df9068601f803d179a0c145bc408b81f230040458797074e2e8c06d813d183619a42d185a50cae0bac810839f087a196420c82ab183230743aa8581090a11948068b428117089c60083a71df62e8a002c00501160bbc17b81a116f1022e209808a834306540c98c0d04062d0a045c31503ca1974334808b0df630842fb85a50b4e278c2df8c190c6e102c1f683eb1d1a15a40aa86e3011d022e3b9867708ce2edc0e3900b0416105c20784191836306460e8581011602fc0cd8b42811700fc37f8f691cc61d341ef81ee800b082c01f85a30b52094401a85d70342104c2ec83ad1746036c09b808b05520c645bc87610ec61c843a281eb000a071c71e8bb704423d2c59180b91686010c04186ad00e22e3460e840b02163062045c251025e01140d085d9082600d410580db05520c64045876118421d140f581f1038e16fc5db8c19044214aa2ecc119025204b45d18c1d0b223842266c03f176e402c0e38ed08343175c1288035041600fc2fe85ff0b4616a417b82f316f2303402280e91c4e1a040d581a1011a2e8c5a18b8d1e9604a4266903520163c02154cc1b062a19a42d185a90cae0aa406280bf16462d0c7a5841105c9175e18a81e50b46169420985d916f23d7c17b86771842277c2eb89e28cef0fcc3b945d987e6101c3b98c20899b02ec0d58b4284a309441d68ba2880f0fcc20383fb099a3062128c31504fa1a04128427d8cd2195c39682e684a32d6c09290050416079401f8bb7038e07ac3a387450e7a1d84128831904fa19dc37a85d91841104e20986778ee610643548c1c873f0fcc3b990088553306c105803f06321d843b1874503d600140e38e3d176e40241fb8037044237ec60c427d84160e7c5db81c7075a0aa45d1874504fa19dc0f542a98e760aa43b0804d04160eb45d183190d030bdc33bc2f316f2065460645af84963d32154c2a9073f119c5f080bd01860e7c5a18b23180209a439a44678e5a0e8c60042a9976e3d3412582a917c2119c60d80c51646125c05f8b42892f01ec7dc44678c6a104e3538c20882301ec04f43a5971a3d0c24b439d824603f21b7c72d087a3004125817701290b266858c1884fb082c17b81ea84ab0da44b942038b4a16a413a827d04062f32129c0bb018e2cea112c6e10dc62b9a048c21f0b85023e129808f06ce0244047835f0d010246047835f012217dc2ff85a5044a37d414d82ab08790896047835f012217dc2ff822505560952112c091044a0e941528788844b0894334865705d20b941b7808f06be17dc2ff829b0546010c04182c886df094c0478f3f06c2023c1cb8253011e0d7c11280910bee17fc1b3839d073626045ce8bd9054a0a8c5e2819305e30be45b842c98fb60d72129c0910592023c1af85f70bfe024417882a504a625e415182250cd2195c819893d087a10441ce8b9d05d2) (ReplayFast.packedGroup 6 0x307c03385fd0b22163c5d1845b071a3f14041405380a62d0c01680670ae616442c78fdd1746306c60c80bb07ee39e42328dde81072c8c0298b43005a000c60f80670b1e3f7460d83d7183211943874053805a000c60f80670ae600145ad804301062e3402981ad16f216445d1811d01162c8c1eb87088117014c00185fd08b60c0a029c02d0b1e019a016c003183e00145ad808b003a03ac5c6805302da05bc5918c0105b2027c0164053983a00145ad901516f2014c056808b01d62e3400e8067012e164c5d140ad897612f40c9409780ce15cc73680b701822c8c24980a08117000c333800516b6405402982c916f2307460f80670ae617f47c28103174601b47f5818f183212f40458b8d0a22039c0b189010fea147428f88d91e4a242a045cc1d000600145ad901516f2014c081806d1fd6063c60c84bd02722fc40458f8517460b24090803d183e019c2b98195071a2d0c478880b017602ba029c00300a616740334053800617f422d8c1f000a2d6c32b80ef0d8a0a42001c067000616345d1400380ce00145ad85a50b4e014c5c68f43183a000c1f9840307f2306c60c848f07d5000e03380030b16306a001c00516b6014c5c68f43024a11f40028b5b032a2d0c05d8c1d0bee068c5bc8097000a2d6c0ca8b43015a1ea4067872100060422056c00516b602b485e8bf0819f00ec2d285a90f521eb473787211c7a0434084820505de001c0ff80ab03ce2f32029c12500ce162c2c48c1b183a100c0648053015a2fc40028b5b074e0b6460040ad983a306c20180670ae600145ad85f70d5213b480a8b79012f063431b4053812e1ea473787af000a2d6c06782dd176e402c0298205040e083c5e68be10f9e0a2c13a80ac824b00140928b5a873f19743338045009213621cec0431e150e360028b5b02f605e46008b2315ba0b645f083a917e10c562fe866720dd06362d285a7097612f48298c1880cf019c5d1818d02aa00145ad8fe30b0a0c521b7c4570a99094609d841509f106360c6825080cf0634033819d181a066c5a1800516b604dc04785f70bfe38445f0829f0dbe09ec0d0c0b1132d019e0c6808f00ce17fc33485a50b4e15940c8819d0ac60fc419f8c0d18320d945088a0307be27ca0c6c56700cf06340028b5b0cba17dc32b86d7033a2e8c03381a10d8d019e2a380670a32307a18acc1d0603105480c418d831a0946370808e849b03a471342239cee39ca0f8c5a30b4a237a0f7c1371229067e86c8df6831b07bc2a281ef000a2d6c0cf818d02a9067e2fb819f0c6d06360f7800516b617dc0c6863d033f124480c819e831b174c0028b5b0c6a063412641ef80ce195c60f86c50a31067e01a85a50b4e124424484570ae20fac0cf8feb008a03a40d18eb483d7195c16c86c6833f19743338571035a1362033c19f183e151c32b8067174607ac3634067a06607bc455800516b604dc1118b230386168c2d4806701b6078c5f0824f176d07be0cf8c1f03de07c45d18545000a09445ad41f1a06606d40f88b231fd20b5e22b908483e300145ad815f074907be819800516b625740f88b230126291c1288ba302ee07ba128c5fd026e391c0e141f1a06600145ad81f11746088e06a8df7003a3e120f8c86b000a2d6c7e38b8d02c207be60081eb800a2d6c0d0c2d9012d067e0cf81a120e507062988533149506861d8819f8a263f0a0cac0430105064e60c818f8b4a169c32a418d8bfa3e142a38545003a40cc22e8e471bed049608e901516f10396274844f09d903462d485a7006614ba04dc21b05161f3a016c0d117c10016002809b174500160168bf1024a03940028bcd054a065c3b840e597c200b4068c3ab17e1026e0168097875a2fc2045c217042a308431a8be0805b00b45f083af0322026a016c09b005a022c04d809702e205d459188f3183d00b604d80f90cd2168c2d48657005a2c8c7a5809595ba0baa016c09b005a022e0c88ba2805b03440458e6901ca2d0c03a80950496025c06f8227087a2edc15a82750c6a308410980cf0e3200b409180fd01c62de420387010e223cca072c09b01161c640c68ba3024603f4071819f16f1034604d80c101722e8c0c68b42815f13947b4409b81162e3404d8b2302ca039404b871901fa049c08d8c1d09e62de204dcb8d015e026a067c03f034208bc5e640af812e036404587191ee2166c2cc8c1d095e307a04dcb8d01ca022c38c8ba31ffa0e7204bc09717c2026c1d740ada06a2d0a04dc09b012e2f840578bcd033a303413b85f70bfe0a6c09e85fd0386163460f845b1f4e05a40bf8b8d1ec62c8a04dc09717c202bc5e6808b0e7a07c473480d5019e2c8c5a1809b00ea02540b281911719026e2d185a90496093c7ae8bb6812f022c39e80af179a07c40f58e69005a026c5a180d1164601d40568ba3027a064c0c78097012a0f5c1258c1f087a1abc5db8275040e38440ca85971e662de460e90810e21063e0b2818f1719064e0568ba301b604f404d8b4301a22c8c03a808b0e7a02bc5e681f11cd217dc2ff82a30d5e092c04a817f0386163460f40ad81362d0c0688b2300ea022c39e80af179a07c401f81eb183639a4016812306de05c45db8097040e1c0439b8711015a11fc0e040d181362d0c113808b0e7a02bc5e681f1007e07ac01685f70bfe168c2d486571e96035c5db820701a2))))) (q (q (q (ReplayFast.packedGroup 6 0x13620decbf905ee2f4a0a5c6690cae0ba209fc0c90172031403d8ba703362d1a07cc13f0192031403d8ba7020e03e209fc0b7020e3aa40a540f9827e03e20d5c003078616ac3ba8bb105ee2daa0a5c4150192030c05c807b016e000c1e185a30b4a2cd45cd8043029618d404d8b99081a06ac72c80370fa222120d5cbad16d216945ce877105ee1a9c4f141078192041c2c780c500f616445d341078cba17dc333810709b21554129832f0c6d041e064807b020e06ac0ec827d037a164c5b4427d8b262ea20ecc003078617f42c5845e837b15cc06180b900f6013402880030b4616942c98b3517362e9431a809b076a12f420683e514822b0c3c083c90f5213a20d5c1070192031403d8003078617f422e8ba716fa308c61584bd0b1a30ac0018c2d087e12b45174107819202e406285a50b4e063c1f88479168d03f62058fea81f302dc0e140c980f62c54064819b16190326064807b162a02dc05f80bd164e2c6c2c981c30cd2195c09e81aa8193032459380bf161a01ec0cd8b14819301ec58a8137016e41aa03dc0510006030405d80f900f63d9c586863501362cbc58c814b164a0ed42df80c91622069c58980e701fa041c1f2872b1fe1041e0a58b25097612f4595858f04a103f603d80c101922c440288f6701762c3407c809b163218d4597814b164a16fc07e8003076a010c05b86690cae2c3c08384bd1656105472c81ab84fa0ba2083cf6b0fb103f600185a30b4a00dc44285ab162d032603d80c1017606b4586407b81f2032408382970822026c6028bd100f606f407e81ab071e30420dec5a90b463d2c5dd8f4d049641fa07ec0c9020e2df407c829701362f442088c050cba17fc3348b8f067a05840d88c1106260be419188ba80f7032408380f9052e026c5e88043006601ec71380e10822013405b85ff0cd21cec3a0871b01fa2df47c081b505de304414681a5016a15bc19e8f5a81fb00cc016824d200e03f45af41b5809a0be47c041078b5203e42d18f4b0176000c2d28635020e2d3459b85ab043a2d140de81d916920e5402382a505120bbc0da80ad167a0c143558a8107be045456241b596922d140da800316661dec5988fc703650e5605d810703b22d2410e8b45000603e431a8b4d0b52168c7a58b370b56169459c85bf15f218d43528b4c860b2d245a685a30b4a2cf414dc6ab15f1076605d8107043a2d1400180f90c6a2d342d485a31e962cdc2d58033016e169420a84f316660a6c59c85bf110e39643b88b3d05ee27720dec033020e16a407c85a31e9602ec59b821d037a01142318b450c6a2d3405b86690cae12340ec8b39043602b40388b3d025e153c59841d9800616ac1f187830e7a07620dec46301762d1400180f90c6a2d342d5865d0cce168c5998305082a122c5a484d9097a2aec0de8904860b02ec5998003076a03e431a8b4d0b56014405b85a30b4a0c145a48feb097a0f8456188650f0616fc3bc8b39079a0a9410d84b10ee201c409c8b30860b02ec59980030b5603e402780b70b46169414d8b3907c616fc3c288870e9a39647b08b3c8537011c1528e590ee108762388252829711cc1294107834e010c019807b1c4e03e404d86350b52168c7a5804b016e19a40838475016a09d43ed821d04a606b407080030bfa199c2d28b6716d62db45bd8337201e071c1da8f83142214440a5874684a716942d38f74843b03e40838635035a2e0a0a5c0030062168c2d281c70b561bbc0a58ad8820f01ec05b810708ea02d20ddc3b507c1041e07c807b008600cc71386670cd2041407b828d0376038407c809b0086013405b8ff1020e12ec0c7821d05f20bdc6078bed207e089c09c86ad182908760708bc9179e0bd481f8bc517a6089c83141bb81f20a3413a807b013e010c04d85a90b463d2c02787290e9a06ec10e8bc9071e2f1a10ec5a90b463d2c019804f016e0be417b8bb517da071c1138635027207b40388c17081616fc60741bb8e9a06ec1c78bb520ce2f220ddcbc720ce2eca07fc74b020d03e606380c904a60c145f1807b01f2403c5f440f9818e094c0648be308ea031c0648be3000603e42568be7082a12cc5aa813b060a094c05b803300f617dc2ff80b503622f7414d821d072a2f6207cc0c704a60c141fd81bb008600cc03d8e2701f206c45ee40f9872a2f6c5ec80f905b22d5207cc1050cce19a407c80ff01ee0d840a688c687f706b45b743f79fba30a21f6c0c11efe1c2c1f643f39ffe1cb42ca8b5287db057c81243d785e202b47f7421d8bee17fc2d285a9043a07f40ff8dff05fe037c77443af91ee244449243a991e223e41ef88e8874b2e4c0ae8b62871b30c40ba8b6086370c6c0b1816118110936022824c86372e4c0bd8b8a860b031c0608b1a85e3010401f8bce812f025c61342c982522fe2102c2050f9e3a4a14bc0c920550a2e54e85d5153508be32e86690b4a16a40fe81ff052e0c32115cc33205e30a20f3cbc505e22fb20c9c909156a273450181490635063602b81c2812b199c3348657012a03da092c22b1c0d03c62c08154819f067436b40af8236236a056c305045d025e61884bd1701022e3608b9e8007185c001408389061c343ca406780ce28ac2938a2680cf149429d8a7480a717dc3b9863c805b011407880d0800b2d445d5817f1629000e0028b5b00a62e34075802d0006) (ReplayFast.packedGroup 6 0x24c6e1835b104d070e32d80f8837b00f475e41b5858607ca0d5c6e101f106968948570833333ac63d81651a6506560649092829f0ca4280412599da442469a40f981f2041e059889d10c219b40fb80cb1e4a222c42684430d8a14f443840f981f2041c2ae88570dd6217a083c107024a052e2ae8154824b0bec083c6eb0fca18ac422883d024a15a443481070dd2225a092c8510fca20f40928e99027f3a5c41341258ede1be4892856710d9041e06588890cf2167c15b86b5093e1a5426d85f31bda212c41384250eb903e607c8e3101f2041c1be82410c56017c02e806100c61a5c6f941078c560de207cc0f920ea0d6433640f9913a20fc0f987310586211a068c6a101660b0429a40cb8cf64482064c0b30582282205bc0470086180c2fc82a2813f053416887ee8117075c38e903c80a30b3407b404f8d2623d2025c25d1ddd003e37588d0801b012c03d800f16d2003405b8003078617f40278b7d017e2ccc181873508b6070c09b8050809f012c03d800f16d2003402784571e8e40cc2a6404f801e2e04025807b16d2013632b86c5013d012e03d800f16d2003400183c30bfa164c5be80bf16660c0c2c6845a801f003c0258593001a012c045908508ae1cd4026804f016e37dc2fb905b0143195c3628094809b003404580b71bee0074026800f0b4616a47a58f850295022e007808b009a0274025409f8bfa199c8378094813b19a432b81ef05cd022e0459033001e00341338315012a2fa405e819b169502561d8851920e5022e819800d06de012a026c00f016e01347b8404f97d202f45a5404d8096164c007404b801e0034027804d016e012a027c0b700060f0c2fe866708b63d1c1818f63206614441488c2d017e2d2a026c00f001a02dc2fe8667009a3d1c7b190330a9a0b6c2a5404d801e163400780b70386013c3b882a5001a013400780510bee17fc72490c880a3015c33480330cce40cc04e85471c4e053c07b404f809a003c00686670cd2013c028873501ee40cc2c6905c809b003c00680b70cd2195c0268f85003a37dc04a82e504ce022a04ac00d001e168c2d48f4b0117066c027404d801e01347c2404fa02e2cec05f8be2809b003c00680b700060f0c2fe801d0142116c025c58d1ee1003e006807b0b4616a404a8b8501ce003c5d380bf01962cd45cd87351e96092c07c400f80f602545c280e70192003405b86670cd2003c00d801d01ee37dc045804f082e049403d800d019202545c280e7001e199c33480f7016e00746fb86bf00962e6c05e8b3501162e5c00d804f013e2e64125804d055e3e0439d8f4c809f01ec00183c30fa2013a04fc417043e381c117408b803a403c5d582690115013e03d800d0cce17f400e900f0a222eac2d1804f0a72149c54a404f97561afc2d183ae8097199c2fe801d201e14445d58b8500060f0c2d185a91e9618d404f87d1173e05bc1d7400f80f62e1400685a30b52014459a80bd00f22e6c7a58635172e012c10e800e809716a402885a5051206ca007c00300f62e941da8bad0096013c0188b99081a071c00786ef0f0e1d1c1f180a903d90256006807b00060f0c2d185a50b5202545d3810701a201440238049166a02f45cd8f4b0c6a1f442068886820f01ec04a8ba7001a168c2d480eb034e2cd405e8b9b1e96000c4798bab16a212cc1e185a315ba18d45cf87d1030223da04ac00d00f6168c2d480948193003403d85a30b5203240838ba7012b02fc0658b35173601440ca8f4b0129041e00680b7019241b4819807b00060f0c33485a30cae23cc5d5810701d62d442598aa711fa06045cf82690fa21e3c174410780f616940688051008e01244478b35081a02f431a8b9a8193003403d80030786168c2d48657020e04fc0288b35017a2e6c7a586350fa20324819908508ae1b12064c635043a032209fc10700f62e1400680b700060f0c2fe86670cd2007407b8df7201e40cc5d585110332069409f87d10c6a1ec20d2c003175203f4256818f151e12f45d2419980f600748078bab016e37dc819800304d2077c5cf906302de2ea425688fc827f168c4928adb0a36163c574410780f62e14006865d0bfe19a45d380bf01962cd45cd809b0e6a10445cc9033173e0cf40d88ba106260be419189b881f301ec5cb809b17323d3439d81b503622e82064c5a30b4a16a457d81b305121032028c0330b52169c1ce400d8192003406180b9167601ec7e6400d827e03e407e818f020e032405c807b016e000c1e185a30b4a18d40cc800d05de0a947b88b69166a2ea45d68b99081a2e9417c84bd17422b0c3af81a505ba1efc483400d8332041c06480b900f602dc006809b1ee22cd2006c199027e18d407c80fd031e041c03d804d00a2013c05b800303563dc45d48b99081a2e941da84bd07ca417c3c2800d207506ae06480b900f62da40cd8b32833304fc31a80f901fa063c06480b900f616943b882a5033207640d58b7f17062dc419b81bc83b32e742d28ba9175a10340dec6ab13c506ae3b882a50c6a03f40c785a50b06278c4e68f55097a066c5a241998ee20a9431a80fd031e0abc0cc81ab0e5a06f417b83a3178d06f61d18b728357168c2d281bd16fe2e0c19b81ab053506f60ec81bc83331dc41528b3d0332079a0ecc0030786168c17b8bcf17ae1dd425e86ab158903f632e866701fa)) (q (ReplayFast.packedGroup 6 0x325c0af8d4c830705bc0c18c5a82ef05840bd8176839f37d40e78106869f0d4c1a7894288af115c25e817902ea311201ac485006a057c62244cd82ba05c463440b5848e02d225ecc8d02e233da22dc5fd08b512be2fe845e894f091c01442238a1a15220e0c1c1044614ec2938a4685a319a433382d0892f059c69a411781d2045a247c6870d121a144e5448d85ee001a18ec03d0639122e3ee8cdd02be3142242c03519a1120e630817119a511e63df8b150ffa2c3c0ae8b1288eb05e40b18c6282ef05dc636447398fa05ac69a43e39fba0f8a22bcd7108ae3382138c5ff04e111c623a847108e631040c18cec88eb11d40bb817302f6314223ad0c502ea05e46244473830221cc63e447198ea21cc67244678d7203d4231c567120511860b28c7888af05fc63844498c563b3a222cd211b6a0be46d2431d80820c721d9c3b30422085c6d0444385ea0be46b040cd8ade0332064c69b01910b4607b82d0885b00f4216420f841e08546ad43cf8422085c6cd402f805e16ac20083ce885b00fc01d8caa876736741098dbe81830ecc6ae40b9818232d405c8c708443088411381068183030405d8c388853106427c436786ce0d8c4db411b8246046a18ec03b1959030e05e80c3186d0b3618e82cc8237049c08d8d1c884304740958cca882f16a43348f0d020d01ce0398fd688271b8453944118bfa11720ddc4651cf21c540dd42798d3a1362003c279000d00e653c89f1131a00e44df440b990a33bc0b28d3a880f128c7668ed487f702cc2d2869f1f310f9e1728e0087cb147c8868e131d7d0f8e2fe85f708f50f8666b8d2f02e231920e7c1cf03fd0f566a985871a650f360b2815f19cd0ade15b8d790b0235da15bc5870b0a36ea0a7c2b7029d07b61a481ec805700c4017802b18fd0ece6c485ab1afd0ec61d885850b0e37121d8cd850b02360a1d7d043208a056a0f6c2310c2207b21d1c5ab08023d4a1cec6e702a9097e2ef85b88217036412f80ff81024192055c03d02160fe475d4009858207ca003c2090e4a1c440558007001203fa1cac4210a4a13fa1c7d0e71e050df635b861f0c090de6114821b1d01081e01f86f3040d0dd621383c0814b028c052801d1e550da61b483d286e70da479e424d8d220f7c30a842309461e4423442238446070456a40118022093214ec01105390cde00887cc865f0044216432980220f9a191c0111e410c560088e58860b00447e442fb8022129a175c0111d6d0ba60088eb485cf004473242e5802238a2168c0111c4d0b360088dfe805300440144071802201c214dc61b05350a06140837306e226da165c6751c450abe00884151c990a6e34687d6852f442c7a841c18a360702146c61b0a2909f63398f0484cb149422241bb87ea06ea030c2c300c1081e103906684a703547b8422f8b4e193a10fc0b31de507de0598f9a83e702cc17241e781660baa0efc0b305cd076633f83d4838f00c476d41b586c236f20d5c26520fd065625980e302361c7a0a5c5171d1e1fa2045c1c70115041e05982e881cb1eac07240cb80062c8421d8c1081930c24165830c80c70084012815a80c302cc1ab82e480bf3d3439f876a80bb02cc16382ea806f04840844015861a0a24187401180221b9c374814b03b2041a008c011112e005400881d91d0500ce2518504802b1bac43d4013802616042c28ce88027341c2c38cea80233c9c02f8037002a00441ac835b04923a2c05980130d6e0174030806309a6188401986c480bf00dc1ad8e8b03e6004a01cc361076500d60b8815d18bd00ce31e846f0c09004e0ec801310fe1bac44e401783d217aa009c0cb0d7e076402f805d0026005c0308063032a223444488110aa206d42ab8849095613dc0198093211e06aa019c0cb10ba0764030805f00ba018c4468035006600e43be80b31e7e3e6c0644195806e065441a803703b220dc2a888330ce206d441781df1061065601b8195211e3a2a0cac195054e079c7ac41ed8d6617d20f3c1e7000614f42a0859f01961adc0ec8011002e01840318ea1086a07dc2e985e303da187c426886110a621c430286090bde187420e86b3045a43520fbc1d90c723a1c310882a83cf1504065806100c6079c0f685e303e7188431c41ed8c4e07b20cacf590a8206540f3862103db162c31e41e783b221341e48860832b3d6429e85410d6e076401b80350066004c0088015002e00e40018c8919e6423c0ca83590492056c69f8165103e188475090ec83bf147445e41d98cb61b843718037106a205c0aa836b01663cfc7938ee30d8a21141a0884b10be14f411a90e910d9075e1b882352255070e2908e50836b150423041ab9052032c412413f8c22390207cc67906e902be01e80ae8193217441d8145108500de01980370192070c0d58827046e0d6c13840c981f2196c06480f90356217c425819506b2205c4228365027e21b40a48521225e3bd209fc033007210a429f845e8193070c06580f901921b8444440c9835604fc0d580c900c2017c18f80c9107a075c33c8035006e06d4171884506823a6411888170eda14dc22440c98192075e0d5885e819303e40eb80c906820d6c1ac86e1102e21b44138845094210840a4823106ca37420ebc1d903ae14dc0d5881683b303e429e86e30d25075e0658035006600e40d58889102e0f246828c9f02fa) (q (ReplayFast.packedGroup 6 0xcb6847894e853729dc8778a6884ab2624784898a83af08d45168a4d148a052425184230b29054e0a4829a80cf06142ad8066820b0dac12a40bf8d061a345014067830a15740c2855303ae054c0338acd150e289457282cf0f76392c05f81b513d502fe51282cf0f76392c3da87a70f6e1f2c0a484a30c4a0e042548b0b0d0e0b04082897104620cb432680bf161218543f581ed0ba63ecc52f40bf9baa02fc7974105846e0aac6e58f8b03ca17ac584406780ce165a053c3df0b42128c7218447020a1edc053822d0f96120c15140678b8a019c192c6e11591019e2ec81490c4a0d141b28f090ba23bd403383251291054e2a981530dba17320a9c6dd0b620d2c0a48527069a1d9c0da8152869716c436e84c30702149c1a6848f08463dec3db86f90f261fec1a582cb0dce25bc580846b223a185458341d7830a154c28881d7144a27d44bf8a0d140a128c346836b07a614844fe41d78a2206142a981d713662b345438ae5059e1eec72584a921e9075e2e281490bae29b44d18423051a0d140eb45d78d1a175c2ecc2cf0df2201c1b28f3c8baf263c1a28de08b8b1b845704511830a154c2e285110b9b283c50389f7144612a4293866f1daa1be43fd82cb0c1a286c4f784931f56173450845118bae1444293868d09461b644f9897d06d60f4a2ebc6d91415171636e85b10292149c1a687670dce43d44d845b18dba154c3738ae28b5f1b844f345978dc228822bdc3df096d144636c8a028a03297451e81451379130e3738aca891f1b9c54243178dc22a32135cde906c617c41354185809e00e61ce8f3f050215bc2d8815501622a2c140839d02aa02c42888567212200e483e86530d8a144c54984a3029214043dd8e4b036a270a01cc48f01620d142bd84c30eda1dbc0a487cb0df2061401c85131dae2a6c4e18e9b132d00e62eb8ed5062e00e2288d0910d2e0d7c1c381550ace02c41a2857b0ede1be42d7823515261444532814921a106162518a790b2e108c0c244c395a2273c53884c3134a0f7c30a81e90b8a1db21cec15501620e7455045d793923b544df457b898605242bd45cd8a4e16e6251868707be390c20387b70f961a943f544c3934a337c4e744338ace0a02082c4231c363b5205fc1050985020e05f80828863429c18940b7886610c405b80288b631a4c4fc45af934a267c4c682cf82920b3a2ccc4a317ed120e0f285ea88eb120c23a4597a1e2275227fc6e109fd16561b18dd08af70cac8788974880b10142ee879b090d0e961d28baa8ad3401c5cf45558b7629f445843e186ca0f4a1e6c3e1079a31dc0ae8c4a88eb338c63981651a5502f605e84748a9f352c67d81651929048e091811b19d5138e37484e28823000c1e1841089c7153c2718ee68a9f3ae4556427385ba09ca29ac5850a69072e0e587068a871b14367442b848610aa29fc2c103bd14ee2a1863a8a73160465c45358b0234c203cc07900ee30f20adc5871aa501f603e815a8a5f31d40b68d2c8a5741c45288acf1541147e090851e8a3b036428e90848a3f04b468b40bb817635bc65d8d791a3a11d46b3451d9dde0c4228dcec71b21031e06c8f628177146c06380bb1981146e6b780bd1975137e26f84e309b6268226fc99909be264a253c4a71259146636586ce8a2b16146184511894629fc54544b58dc22ad224ec4b51522137c26d8aae868f0d1c2d843518a2a12721a3c3470a210d3e1a887d3069d145e24a849100e10e8e0368f1c8427084c1d145158af615fc2bb8d928a230d1448f433f867e24ba017c003005e071c5dc450593a61cc450744ff942e1cc44ed44bf862218f2253c6e112610cfe27f88fe848f180c12384bf08be12546fb415781ee055c253833e89ff23540a288c089f313e436f86e5156113e655786db155910fe001843f08722c9a27bc5f700a618da279c6210c7913b631289ad0c711356001840107ea30a21c7c149071d125e15882b300e106060c08d6a86d317e431e428f8d1e0da2045cb1d16262c3c58b808b16310a16142828f0c09102e1cd83970815109e6a78c9902ca33fa210c155016228ca0b9c6e111d904263ec810901ce333209fc537027d0216042817283a303540e843cf842a0f3a091c12308410df62d2837c87a3109c1e841939ebe064a127cd5b049e31ca1b6c16302be2cb219bc3ab1a290cce1ad8734852b1b84457428182aa1b840ac420f8d7a0ccc19b866a830331dc1278d5c82f7083c6ac82111ad105ce14a8e0282df0a040b78a2306da27a20b7c2811361058626a817302de33b40b08cdc82df05ec0b78ccc82e713540c08173092d135626a8ce502f633f226ac1811afa05746a64169860a2eb2092c12509aa05a462d817f199905a60b68169188112f60b484bc899b007c0e68df882b703ac0ad41d19fea3e12061c45f0c06074417240b9818602e2241c48302be0574623446188c233642668d3088c31184266815f189911862308ce8891b12346b44181830205ec0b48d2c88931a5c3f2844886a31f4c454835111a500d601a8d2689d3109431644e58cae19a433382ea89ab1f74092816302f230fa061c0c7018512f60bf818118c510a609d842888e705dc2398d7c81931f94064448b84ce42aa092c48b024912361cb8d6a890b443c1ae417b82ea05ec0b18cd488eb047c246442b885602320bbc17708ea) (ReplayFast.packedGroup 6 0x310c0af8cce84cb05c40ae8c5c84af04ac28f4255987a32ec0b88ca88483407c5cf42359986348c05e8da6846709ec65e422f99d2346c6c687d91b261c8c38c8f86820b0d9408241a1834205520f6c40305d9075e0348e7a83ab37046db83931b5d074e6d18cbe8097035c02584528387059467e41b783de04dc708863c836b11d41cb83cc831b0f341cd803482971a5c5708a8314b6052c5824189874624520c2c625140105fe02a818c82c74324708415394460d8c4d841518aee15fc63d817f19d505366848d9702e2328a0a2c3490462024c3088de6810711940414101820205140bc816318bd05166a1815f191904066948d7102da31c2054cd7b015205e40b18c60815334ac0b68c72813f115c1cd809e814f321469d815f1ad1027e09283311b0d00ce3488687160d005e0c2855b030a157403386bd030a070c0198017013e0dec0548acd150e229c251842305863aac77887ef068225c40a181510a0e1edc3e287cb0c4a029c52f822f1f6600a42e987eb1612177c8678b0b028a2c0a053c625159a128c54384230a0e1eec39987b70ea61e343da88a511421acc29280930c221fc42818265014e062423e8481036e2c247d581ed160627ac585859f1dca19c41e386950fc60aec15c81010e2e1c6c3768e3d0466075412b40a980660c9400b8067038600cc31282c30fde050c1bd82410d7a128c13584230c32141c3db86f9036a201c0eb81ed015105160e9860b0ce216ca054c3730b5d005e01981c309fa019c0c28235159a2a1c00b82551da9005e54389b30c3a108c25186b309fa1edc3da87930f961e9c00b8971028a0b8452f8b0309263eac58483df015212dc55840178f6e1f2c3e289b3114e2a1c047823b1de20d5c2da90bb06ee2c0c0a6815113d6005c584861f1c022c2c0a9865107cd054e52f90311bfa054a11ac2350a421b84556423584fa29b44d1836b046909f6251868d04d60f4c1b586e1135d09ae3708a8284ab0a5c5584235846a1284547423587a61a0c56441d78dc22c12019c1c300ce075c36e84c305861fbc0a18eab06820dec778829d0a4e00cc7bd86f90ff60c2c1f283550cde2aba019c527129600cc37c87fb04a900ce019841b12c1075e0e186dd04d6130c24785271ef61be43fd830b03ae08d2135c067091e108c29385b52176050c1358ac706a60b2c71787f284d7149c7bd86f90ff60d4c37382cb1601095679d8a68846b26c4337835483af108c29386b30c1e0d540eb86430f6e390a054c42307be1fac2f58f1108d20834054840483af0d543208e0c838706140e185530b8a2b920e1c5b1030906d61ef87930f9611b42ed85ea814f1acc30a80a6828b05141ca4153a15a10d47ca83bb0b9d051e314829e80cf06142ad8066828b1d5c458413f80c63eba05fcae3028a274a033c1850aba051c0338185017e27dc50389ff0aa6283c2908e510f6a1e7c3d38a2304fa12dc1e183df142202cc792825f13de3b9450d40bf828e02fc3708a02817f06140338147036a054c05f81d71e4a070c37c88070f6a1e9c3cf87b70f261e342908423094204fc33d8235084618641e9835f0d6227b414785bb136e25f4312846b223a25045088611014d04fe84786e113da286409f8940846b09f425b83c307be081e12f8a1083af1b844f941b58aa61b8450541538dc227ea0a3c1850aba019c35b818502a6154c0eb908f1e4a08d412a90a3028e05245f287b70f761d4c3998e4b036a09ac0f6820712b60e64522420797ca1eec72587330f6a1e9c3db87530292081a135c501073224f2103c207073225bc2bd896a840f29742bd8a58828f428c78f834504ea1ad435b886f15723b0c5268ae30d0e08c420e86110a0a051433981ed15be168430a90eb098237747d1872f0eda1e843a787c9057a0afc13e839904ae17ac1e28147040d095635a8a991522107c4aa8a3d059e108c0f682310c221edc8758aaa846b29bc53b8a69129628b40a48521224e16620ebc553046a0c5c12a8619211e3c940eb84b50a4212841f042558dc229aa11ac5530d1a08d412a849f04d614841f0426ba11e18641a283651e7a201440087690be209ac4d586e112bd09ae79286e11491095630c8f25068a0d9479e880510021ecc3b482cf0be20cb44d58a30846b02cc11a86c706820d9437b8412846b1b141a2851314c209ac53141ed9baa0fa41de83fa83af191c3418ab5148607b44ac41538aa6054c0eb8991134e266c5f281490a421edc3dd87530e66392c8478f2512720e644c241d783ae08d40598edf0a4209540e187bb1c96423c0a483651dea1bdc499426b86ca3c2212ac34506ca095211ac99d13160d141b286191e7a201440087690be23c948478983135624d20ebc987132a17644c941538aa6054c792823505360d140eb90ef068a09ac761429b853628b211aca6915222a6416787bb0df2392c11a8f25147908d654c814914d2187411a86b50bd22aa46f783410655054e7928152851b14841c7415382a6144c7ac41538aa60d141b8823502a60a341c7834d0dc20d2a1a6ca3f211e255c135c8b10c2209ac3a7434b8c360dc479e8f09100a20043b485f11492423c4d5895e851b0dc411a86e10695054e1b8823502a60d345178a89083a05241468dd0869b0dc43468f0914621554196415386e2298c0a98a60869729cc53390e91451)))) (q (q (ReplayFast.packedGroup 6 0x125401a88b5056a43040c1837908ea0bdc07a40238ae2188c89484250912276423d83b708120f647d59052803b018c0d98087027e00742b388cc803f18d406f849b00de0ad200ec08700c606cc09f835901661b142a282810ac61594285850909e2022400e80a30916421439c80a5003e18fc00986250b8e0e2417e80ba803b02242788281036604fc059835901820b6416a82df0cd6057c18b801d068a056c0738d5f0422008c30f86a305de0c1c3b280bb0c620d4a011c63d0c6e0a1411490c907120ad4081869f00d200940ec85e2803b13c41d1810300460074070814a81130224140414b82be0c5c0a5862f0c3e18cc1e7830b0d460bbc3b2414b8366181412482850526050a060c4f101820a020a1c0bb075a0c5a09fc35d06fe1b3a079c0570645030e061831681930b040598107061e0724702821904be07f2061c39705e903060a480898dc61272032c4d709a2087a031c0870682018c16c82d501d601940d4856d0ad6158c710808906b2240c312816e81130664032c06301d60b7c16a82d901663d0c7b290150352069c01c80890ace15bc0328359027e19ac368890280cb1a5c03580c9010e0194836805700da0d7482e809506a2027c31081ed08960b947be80c3038a178c10083b304ea138c6e78cc71b3e328c6e485ab1cb9027e37486eb02962b22044c06301d61b3c1ac821b0a1a15c4311890280c7021c079856d06e603cc04f850d010e41742a284f10352069c0d1856f00720d64031869707e204fc79c86210112188434b81f7018211041d883a10dd606fc12a81430b023b246b38d1d08ca0be44e041439a36359417c80f4818311f422a844d0c0a092427682ad039a18d478686eb037e030407a83611422280c4fd84db0a3503d64e289c1139a27444f184db0499030606082ba81e7027c2868087016606a4367835901e62b74776906d01ea045c35090b70475045e1b8857081e7027c28686cf06b23ce40d181a9010e0d0408b856b0386050c14080b302de189407984c90762096e37186eb13d20d8451141458dc61bac4b78a5d144605145714143813e14343678359022e06a40d18f39038615ac0a1808706822334226822d850205bc3128605045a1b8c37585ad13d22a145118ae30942108c1b08dd082df0a0437186eb0b5a05bc5428a2315c624dc14641c381660b040e1826b0d421894186423b850206fc14e83ab0919045e04f850d0d9e0d6403181a70ae2188c08b9129084a12244ec905508f6177c6f84117a0c2027a080c3590d9d027e04380b30352086c0d3856d00720404362835d066a027a080d06d214a045a04fc35d05861a5c3f38621013e088408082a120ae0ad40e782a2843702cc2a1415f98b234740af8d10822f045c01c41cd8c02086c3a48283039a0fec0fe415181663e3a043c08704ce09841c986b904760cc20a6c5f901fe0da208bc2a106a1021e043839306b602a62b38546810f0e4c0548263010e38443a1819d026e041c3308e88810f0d6c1ab83930152098c12d814d05aa1ae4059862105563a8c1ca85670ada15bc8488087022e06cc369866b01da0efa0a6c0b3024a18841588467071e03cc34d8699020e00e482b810182a2138c0a640a9872602a40ce837b20d2075c34b862121223a2431c8efb0cc23cb42f140a987260d5c19682d9073204041d580a887330d5c1c9832d072b03ac35c862108c50cb6059812508ae188423386d306590e4e1ad86ce81e719940798902871f1aec287437b85be3a140db41f9888207e431e43778bee0dbc31e42cb9c8a0b2a1b9c6210a3a179431e43718c4617947534311809618f211dc621097d031e35e90a5018e08ec18842f59b0a35440af8c9a85e70dc417a82f318aa34340af8d1286e30dc417b8c831ac6057c69c4317862e351a1b8cd1918ae057c687435f8886345a1aacc811ac2057c69b43538d520c2a1a6cfff162a2e7c0be8b50861b10c4186434b856e0e5c1d84349957e1b12002cfd300090d1629a83d486731b3c2b084e307390cc631090af01b23f92196c39b1b0d0cae6f7837d20410c961fa83ff184903c60b6829f01e2109a03ac07518d505b66a88c9b02ca3402078c6a901e1057625e8c4902da3352009c15d002506ee65d81bb1b1d0c5e6bc815f19210c2e3538d57194a057c6cc42ed99ea35040b28c8a85c32ea45c8815f16550b3e6e983ea859702541d2423397be2d045f78bcb017a2dda0e9c23303a50afe1cd82bc84ab14e412a42bd9ade16046b642bb9b0a339c68c8d7f1b0212c427540f581ea437215cc0bf14450a7e67c8c8f02ca351214ec29b0dd61b8c0df89e914460d846b9429b89fe055213ecfb5067106662b686ce82e309f42228d2305ee369a0a4c171033102fe0a480be82b7161c2c28ca102be056a14bcd25198a36e46d480bd1b610a3e2c28f3107f20ffc6c5415d8b0e16140ae8d528097035c025427d888a0bd41798d1e8097012c857427b80ae0bea07fc0d901fd09de6db8d4902d6324a135c5a50c3e070a132d06903ae035426990ae846709dc11942359b6a08d46d642579dc23e5426641b984ae06e405d41ed8d7a44ca0e1c6a10016435a0c1c26518dd05de64b81c31a99048e2398177030614ba090c1550162215442c81ec823706e408d8123024233220b8c171189e057c66d417182e20574635426584ca) (q (ReplayFast.packedGroup 6 0x3a24010826706fe0d72010c1a9003b000c1e185fd08be391400e81c1175500560038013002a0b64396808f0bee168c367822520663f0c010863709ce3f64140402180060f0c31a87d105ae0fcc2d58704803b0db45c981791625005600380130cd219742d485a5002a17dc00e863709ce3f6436783590535007600380130cd21cb4083808f00060f0c2d186350602160c0aa81bf0fa20892009c7c3000d002e0058b9d023e2da2005c11d02522dc2003c087003a001c00580230ac615ac2b6819d0322021c1a0801301aa1fb4777848506b205ba009c087000e06440ce80230ada002c14090690682004c7db80db1c220ad409b910106ba008412d8024804302cc362819101b641a415a91010ac615ac2b681d708de009c1164013800e002c01185630ad615b40ce819b032e064404380131c763a5424283590041004e3ef8013020200861a0816e80270084276400b800e008c2b6819d032e064404380b300160b04350842f1f6213247c781e504a63dc43a180dd1c76004c012803500520dac1b286df12f900a60a9844f13360d8c4ff4025884e16040b64023810e001c0c8802501b641a415a86251c2204dc0118efb033a066c0cb81d702fe00ac2b786971d12073c1f786610cbe0a8c08380f70c0608fc12181cb00520f441e09059093500ae04380070322009406d9069056a44041ae87ed1c2204dc0118efb00723dbc0ce802b0ae2179c0c480f101120e5c37586e3192225bc0498a5c8057021c0038191004a036c83482b522020d743f68625033615940158637119a13a48948df11f7e16dc07d402b800e0644043802501b641a415a8565220200e42448144804b008c003819d0322021c01281ef1d2a0da4242837d09e61a8c0a84025800e008c0ce819b032e0644043802b0ade18848348efb00723dbc0eb817f0d2e112474484f3039e0fbc330865f0a3a0624083863920b20dd40ab8037004a137c3758366806f0a5c01ac39b05d900ae0118007033a0644043802b01aa3d1c1b88eef0ae2179c242402b800e41a477d819d0322102c012c29f075633c2011d091000e008c3a1825305b23dbc0ce819101120bb41cd816c8047001c0ce81971c160c2432f8023000e04dc70881ef20d202cc71d8f971f09008e003819d032e382c34f865f06120094160906902fe06440438051020e43ec70281dd0c4a008c0e68605065e02dc2b8402383ba001c0ce819b02fe394c12180291ca6180c3128e3b0c72420c25240218532011c059869d028e07d412182fb04f219ac1638328800f021c003801d8d6e39c2009c15502b2068405886830e062542003c0210ac615ac00381b10ada010c0318087068202cc00983590d8a144c140801d0992008c16c8e210dc61bac14e85ad13d2288c5718397094202fc0a740238ada233414080b30d8a1cd40a4858108c2034c2268491036a008c0b782870319008e166842e803b02cc16282c705820072010c4f10072021c0038735035a06c4031801306b200842b3856f0d2e008c16c82df119a3d64012834b0e6a11f422686eb037e030c31080f5129a1814042900105e60d7c0c040258d36382a011c4f1024a05242a28581031a11843109001226100860438063000e13c439a81b10112030416c80c2802706c4367856f090a004c31090010f45004e1ae848505861fbc05a400780c6021c0598007008a06bc009806509ae13442b6856b0ac6044c08a866b058a007616a82d30682150c0b785450c4a0b94302807f0369004e003901515fe06bc0318087003a004c2f3802106e640540da818d2122080a010c063022e0302009c007035e2bfc80a801d0072018c04380b30026159c74e40138182122c84283b100260afa00ec03900c6021c36784e306e60522003c01d00c606cc04380b3027e0d647ac8021097615b4140800705ae116418886250c3e0e2416086a10992133c1a2802305be41042de806d00d643241934023802608bc2c081bb1d91001e00e808700c606cc09f80210ada0a047ac8aef06b202cc00382d905aa0b7c89184cf00460adc0ad8345004a009e37186eb057216b2012c2810d420e0482090c907560af2011c31d097610dc0d98455089a124424a85bd0056008c1c4842b0c4a0a1431c860501720a4c11f81b9028616140bd80250cbe1a741ba85e300b200a407080271a56356c0538355196e093c02f40278b0a1aa414784e10dea1c8401b8336804b136413d9040804700ac18e84bb03660bbc35083811cce410445a811901720094011807900ea32ca012c58502f600946ba8d2b0156345a012c6a906320a3c3b184e11c79008e0af8317021a1c8c73483ad18f6357c04c8d6e800f15b414081b30166001c23085810292132416083890856189431b863d08320a142288022800f15b414084bb036611542268491092a001c1c4827508560a1431280b9006a1814149842d03060824011811b029216146298ca702121c9c38990370ed60aa463340238166132426384c509f60dd40794007836602cc17782c10d420e0426480c90236052486082ff0b0a02e401a818318a6001c6534021803a021c03181b3027e2bbc0108373022d008601c801d010e018c0d9813f15de0d6405980230ade0e141c386d30daa009416a80ed0cd612ac1df8021004e0ee2012c4f102921bac0df8581129a137c6298461054e) (ReplayFast.packedGroup 6 0xc52039c003078603f40d28544807b012c3968669020e00440258053004e01b481980070cba00f4744808f0dc6013a036c04b00a6009c008800b00da417400183c30bfe19a42428221007a105a036c01120ba002c025872d0022001c155820500a6009c3ad82b10496087426a803b000600c403682af023204d40a0800d05a2022c03986fc80db01a42a68547086e01b403d80811bb6022a036c3391751014e24c800b809600443b9806d1c22012c32b80790d8e1dcc207806d0c6a139c03780110bfe19a47ec804300a60cf4005879d180a300c5c5807f0072025203fd0ab0e6a10dc0418b3e801717fc334833d0cae1b1c7ec8043013609c401c802305ba247c005834700fd026e33485a30b523d2c0f9807d8cae1b1c85490910d9d010e82e8043009d01e6025877300da18d42738011000e38447ec804e80cb02645e182151789012e02587c3002217dc0db405380223f1c2088222809700442fb863d00be1f0c0c880a48023162c2c48010807b089c32e86670cd2198c32b8f4f1e920baa008c58d002214f42a0804b03d640542e08771054a00f432b86c72066014c1ac80030062168c2ae808f0dc20a5447d892312262344471823101f1014e79f80368097004432b86c70096014c32e85f703521b5c047807906b21b84032836511a101e601b86570d8e1974333820e80a7014c32b86c70b821cb433481ad05d2043c08890a9020d014e32b85c10cba199c334866305d6195c363872d2066026c32e86690442041c7a484f706263de2025c541206642ac2e040118b1a012c20890510022012e02580531f8e029c2ff8669067a00da029c079009715cc02581a9034619742fb86d7011e199c31b84f7081e136400b80508097012c008c0530ae619742fb8667002218dc27b840f09b2157400b807c814f157403ec051011d00462fe85ff0021014e208854b0aa21434047847900a31b8436e892c8097012c2e0826701ae067c03684f6809717dc03e804b0bee170413380d71f66014c0368051072242a2052c65d0cc6066c0cb84e4810f021c00140a38aae023a04fcbab075a2fea01dc03b01360bc204cc20b04122f6204ac003078617f422e88dd0f3a1fda049cc350af230ca046c08d175215dc5d5408d8afe1452040c07b000600c41e183d701021bf46ed87190efa2c3c7bf8b128113000c5cf8c0716ae2e2c58f84b107d9021e25684b316c102167e1852281030c94001407f80060f0c5cf87f7163e1c245c5407d8aa6152a03cc6690b4616a42e080759e96079a02ec55d011d010602e82c9175100ee020803b168901be00183fd07fe30aa035c65d0cc6011c04d80ad09c901a6811902880cf000c1e187e080cb000c1e18c152206304406584ef1741018e5d28b5d02ea309a030c30307c5017e1b7903305ad0176096812b173900fe1c68ba8807b00fc01e8b6c80a319a42d185a9048a041a025cadd0c79010e2b49007170a059c5a84039a03e090458a816b170900de2b9855900cd00d6138834e803b17f433382db05222e4c596816516c5004e0598007003a1b1c00981a30ace40542a381608057076c12c832e8027004c00e8035000e188435c856d007202040158fb9009609740b080ff088210a41a8402b8026007405980070d8e00d42b3856d00721ae404a854709e200dc01580cc806f15b431086b90366424431e8639070e036428e810b04ae138c1258d9f1b6636ac663805f1aa900d60038621006a031c161862101661f9c31e907f03560ac47ab8060806b188435c856700fa437402e81ab0c7a042c852402f82aa02c4145402b8e6a24ec11b814c8037006c02b81028027004c003801d024602cc36380a88027001c0d48013003a41dc82e402981661b1c82e4021846a05c40e9810512f10026705800906121a7c325401d8166001c3e04013800e02cc23885190042007400380b30a32188423880eb00263aac8648f64804302cc003851908e206a42b3856f0ada00e400e90910166001c28c86c50c4211c40758e890d2e027c33086390026383c123905903e604e47c9401d89ea0e5200ac5bf10cd004e35c8462800f004c0cb8013000e005406a901304a619a42d185a9020e09a483481e2802b001c00981910bee06dc32e86670cd2198c059817f03360baa009c015000e17dc2ff8669003a40cc009872d00420ccc06b90150442041c15a8f4f015a0a8a010c5fd0bfe068c23c80118052004200ec015000e17fc010801d04ce2b74015401d800e008439680150bfa17fc00e8011034600a2011c12f0022011400183c30bfa17fc24b802308ba088c014c1ad0119008e24881ad044608f200ec01d008a19a423c80290442041c11181330a2d008600a800700420ddc00f4021802a001c2ff8021004600ae0d784848043068c00a401f803a00b480a82ca803b068c00e4015800e19742fb80b3002a007c16c802120661b1474481a908f20b5c27b81f907063de2014c003078617f422e822308f1009e13382d6804b016c02c84d2804717fc13682df08f1007e003865d0bee199c009801f0c6e13dc273840f09b23f6401c401f800e19a4009872d020e16a432e80151d121694144800b001a17dc31a8e93004240cc1ac8fc305ae0c042c180fd02aa063c7f7856f0ace41f40d4801f03260b8421b822b09b600ba010c013002a02a4003865d002a))) (q (ReplayFast.packedGroup 6 0xf0c00d4001800a16440058fc30016000400285fd00320a44722855101de22040478593010e10fc36c8a3a8003001400580030786000461a8015001a006e2c9845a802b1644002400d80060014005800d165a006c00a801d8016001481c8b9300060f0c2d1802d02d6302416c82df1fee1b3452a401b801630c4002800316c612c401380158876164c61640018016000c1e180150036116c0004015800a166c01440018ae60014005800318620ffc0068b2d003630b421d80c5090e1e643cb87771cd20054000904b16c601dc81c8b92802b002c0068b2d000630c41ff8005006200547c2903901d22e4c5c0816b2102302416c82df17f608445df401580162cb461886570d8a00140018b63003a12c4093817d0029006e2c98004802b002c32b85a50b461b142b985a7146e28d451c8a3b0ce2181c36187f90f9600541ee905308ee028a00ac00b186200140018c27076a0f2c0c58096801b000c0058c310cae1b1400281d111022d8c5c984b1001a059c47d88fd0db20172006c00b000a17dc604848b1c11001600580030786168c2d285a90046001402c8047009200940068bab081a2eb443a88870ebe078c819888f0a662052006c0050036001402b805b0046002c27d8015006a021c01f857910b500160058003078600e422d801f082a008c80c8003007601045d68401003e002c1e1803908b6105421b8005004617f42d285a716a213ec2598119028204d45ce800d16d23bac10b81c7059e018c057403b8072002c00183c3007a008c25780431f8e00142bf803b1231010e0058003078600e422d801f082a008c33484fb0282077c00580390046001401e80a10016000c1e185d3095e17dc7228add0c7100f601e857f000900f60058003078600e42578023003e001421b845b082a00f47e382510082002c25d807b060a2e5473684cb1705010600f84e70f8500f600580031dfe13ec3a88135060a2d945c1819507ed00e601180050082168c2d2802f007214c4294803d11f50106002801f0046002c2788ef71dfe1d445d68041185e413c2af80848083000c21c857d084100160058bab00f6007c0118003078613c477b8eff097601040228071082a116c01185a50b46002c77f8751186a00bc6168003008600140f883c908fe10ec475806116590116001800b0ea230d420080310b4a16a408c813b028204d45b18bfb1702038c10b81bd05de0bdc0ff8bd48087001400185a311c60f24491400580463bdc005800517550106005801f00463bfc3a88c35175601ec00183c30b4a169c020843708b6145c2488eeb023205041f58bfb184e085c0e34041803e0104011800b1dfe1d4461a8ef7175600f4002c0051e8600ea020c00b003e008c77f8751186a16942d1802f00162eac0df88fa807b168c2d28fec8077002c003831a8073009c296802d83e2238a00fc00b004616942d1801f011a00ba00fc01f0016008c0b48bad0126013a00fc00b0046000c1e185a50b4e007c21b845b09223bac31a878f01220fac046804100ca05540588a9d14ca00b41da81c707be01ec1e58ba8805b30943548bf2803f002c011801f0f1e3f0c04681550a56002c61886a917f5007e00580230aea007c01c852a803f008c0058575084201bc2d285a30b4e2eac6188c2d00f604ac01c801f20a6103c2e484bb0ee640845ea80990241007e005802302aa02c45d58c31025601ec32e8667005a2a2c26c801f01c900b601181550162002c55080030b462a6c5d5843b165a19c404b802d1c8a2a4c1d3860c802b0e7c0128049008e011400585a5186a2f5461380970029008e0058fc3004500e60058fc28047008c2c78023093200a62fb84e70c79009e2d185a51ff1001600583a51ec60012011c00b0b3a124c011855305222eac1d38c088047002c2ce821d0ae6154c2ad8559002e008c16c84930522027a011c00b000616942498291184e30c45b184b1075100660c38a5b125a14dc556400b804600640bf800a8033002c02b805b004613ec00580190046195c363800700690066011803900160064013900f005100e6005881b10321b9440740298046002c02b805500b2016c2ff8669000e00e413e8028806b0e7c0128049008a168c2d2880d1032204c40a85d5045500a628683ae804f002c01284988047002c02d858b09ed004683485c28017014c025800b00221d0c013809c8017009c32b86c70052012c029821d007600d40088301004e002c01e806d087a0c0410e803b00da168c2d48f4b0b4a160c0aa89290bc2008c3dc88b70ee212e40f488be8053012c00880270cd2168c2d4803d03e63d2c0148038807b00d409c8011004e01f40254035804e195c36380270cd2077c0258027002200f4029805f043a002c2ff866900e601a4021854d20ba10dc19e806b011212e401a843d049601d45d68ba900ce1a9447d4075810208342c28c3280e7037c03c405f8022017a01ec6690b4616a403a834c804f012c00885f70bfe009c06d81311c22064415281371c9202941338162804f012c3968011000e002c00180310786168c01382d900a60c0410e8041007600f2036c041000600c41e185a3007b160c0aa89230fa201ec2c28c3304262ef2013c04b00a6009c036803d0352069c32e85f70dae1434819872d0cd2041c02580df002217dc2ff90c1054602b40398079882a) (q (ReplayFast.packedGroup 5 0x23fc4778011121a1ef44938017125600cc00c40018166007413f8000803b000c003401b80060034004400380063d6200cc49f0fd20f7c26d8790802b1bac004400d87b61b8c30940098d26423455080b30d8e001c47a4005803a0d3a000c023002a06740c8819b032e009401480010d72159c83b86210ade07042a4818909e60acc3a18e11001a09dc09b86450716009a000d06903ae0614010800104720014004813d00323dc2002c001047241a40eb818506763bec00281fb0466006c06a800d0d9217ec311861f1f220e8c193401b8036007c0b58d3d1a1e32c405e8d388003061419d8fb70e86384409b82e303be14fc0f081db1e961994163800500020e8c0784021830a0cec01087431c2204dc171853f03c2076c7a580050a9d008683481d7030a0cec11c8021027a3dc418f86c901ba0b04137853b04e63c54300902102ba05dc1fd85090a89008600481fb004100a600a802302fd009600a8023004a1d0c09e81d720d23dc418f80dd21220da474a863f06561b3a012c0151e8e06740c8833b00463c9c1a78027026e3844012854903820752013c0150322008c0ae81770a9200962b386ce803f321c62b8c3b017a320a00dcc8f02d6351200cc6c901ba3a5413740059376001200ac02300250016082897906c22602001c55d0006001429e80230036245a001c55d004600142a0853d0a26007c2ac80250032156c00a80030942156c1f08172802b02cc46188c911a23b9426e8673119e38fc00a83c3040d00962ad88e711fe24bc2ac867311de24343438ee509ba249c71f84070cf60f0c1ef825f1255008e01b801f9e7e001200ec3411e4d006e3708912802f19ec00b40198dc223ea00bc69f0b95005646585b911890006000802a80270004009401180020342006c001215d00162ae80050017129c02885ec800b15cc2ac801680071a0c34689088003000c000817f0009000e0058003000201340024003801a000c00080050bee18dc31c841520d20b9a006c001000600143788ea88007002c000800500060f0c006845b002207bc0058c3100062d8c2588c35078612bc2fb85a30b5218e47a586a50d9a2a92008c0030786002c22d8011000900360058001000a000c0068c35002a0744596801d087607bc6164015801600645968c3100062d8c2588c35002a1a944a94019801630c40018b63096200147a38015a06616942d1800b186a00bc002865d0bee033c27c400d8016000400286f1001a404c5b1400d801600345968003002a10ec61686350f1e2fa41d58bfa802b002c61880030962003459688d702fa001c604400d8cc600142fb826480030004002800b0006) (ReplayFast.packedGroup 3 0x2008c00180090c42004c00380051d1219840db86488013000c3109049000b00140ce8012800300042ae800580121ba43758004800300040054005800224b2001c6cf0003000c0598001000e1b1a000c015000224242b6801a8003000400b800300121bac00784a300060024002800d211e22bc1a183210c420d2482485130ade0042007c0031e7e003c0044005800a000400bc913002b000c00a400580360dfc84780050ade0e147ac85130946000c004908f0dd6004646888bf115e23b41188e171c9e390a000c0110dc60002008c0030865000600184330002159c79f833f0002159c2b285e711ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22609 : (runProg 6 (evenMask 217) (s22609,get4 s22609 0) p22609).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h90 h96 h106 h111 h118 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22609 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z968,Z5552,Z968,Z968⟩,⟨(R u4 Z1834 4),Z6538,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2750 117)⟩,⟨⟨(R u65 Z208 65),Z4671,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1155,(R Z5740 u124 124),Z1155,Z1155⟩,⟨Z2034,Z6807,Z2034,Z2034⟩,Z2999⟩,⟨⟨(R Z464 u26 26),(R Z4868 u78 78),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1373,(R Z5861 u124 124),Z1373,Z1373⟩,⟨(R Z2318 u47 47),Z7140,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3353⟩,⟨⟨Z671,Z5234,Z671,Z671⟩,⟨(R u79 Z1596 79),Z6218,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u64 Z2471 64),Z7454,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4047 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),(R Z5584 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),Z6622,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨(R Z276 u78 78),Z4729,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1180,(R Z5772 u106 106),Z1180,Z1180⟩,⟨(R u57 Z2089 57),Z6869,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z555 4),(R Z4888 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1447,Z5994,Z1447,Z1447⟩,⟨Z2355,Z7238,Z2355,Z2355⟩,Z3422⟩,⟨⟨(R u79 Z743 79),(R Z5282 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1618 32),Z6314,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7562,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4368,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),Z5675,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1945,Z6733,Z1945,Z1945⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z345 4),(R Z4812 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5801,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2212 u47 47),Z6977,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u64 Z3174 64)⟩,⟨⟨(R u68 Z592 68),(R Z5112 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1500,Z6068,Z1500,Z1500⟩,⟨Z2388,Z7338,Z2388,Z2388⟩,Z3493⟩,⟨⟨(R Z780 u15 15),(R Z5461 u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1706,Z6394,Z1706,Z1706⟩,⟨Z2634,Z7737,Z2634,Z2634⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4586 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1110,(R Z5708 u106 106),Z1110,Z1110⟩,⟨(R Z1976 u118 118),Z6768,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z2938 121)⟩,⟨⟨Z387,(R Z4844 u78 78),Z387,Z387⟩,⟨(R u90 Z1332 90),(R Z5835 u124 124),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2253,Z7070,Z2253,Z2253⟩,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨Z655,Z5171,Z655,Z655⟩,⟨(R u32 Z1554 32),Z6150,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2439 111),Z7412,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3581⟩,⟨⟨(R u90 Z908 90),Z5498,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1787,Z6462,Z1787,Z1787⟩,(R u120 Z2704 120),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),Z5559,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),Z6554,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2759 53)⟩,⟨⟨(R u65 Z218 65),(R Z4682 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1160,(R Z5753 u106 106),Z1160,Z1160⟩,⟨(R u120 Z2059 120),Z6821,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z3003 57)⟩,⟨⟨(R Z515 u15 15),(R (R Z4873 u78 78) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1388,Z5868,Z1388,Z1388⟩,⟨(R u111 Z2322 111),Z7163,(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3373⟩,⟨⟨Z677,Z5259,Z677,Z677⟩,⟨(R Z1601 u96 96),Z6250,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u111 Z2481 111),Z7459,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4182,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R Z5660 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),Z6646,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2845 117)⟩,⟨⟨Z291,(R Z4754 u78 78),Z291,Z291⟩,⟨(R u32 Z1196 32),(R Z5778 u106 106),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2125 121),Z6896,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 Z3071 64)⟩,⟨⟨(R u4 Z563 4),(R (R Z4895 u78 78) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1470,Z6009,Z1470,Z1470⟩,⟨Z2359,Z7295,Z2359,Z2359⟩,Z3428⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z5295 u124 124),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u32 Z1623 32),Z6330,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7600,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4490,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1070,(R Z5684 u124 124),Z1070,Z1070⟩,⟨Z1950,Z6738,Z1950,Z1950⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z352 4),(R Z4817 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1274 121),(R Z5814 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u111 Z2221 111),Z7038,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨Z609,Z5146,Z609,Z609⟩,⟨Z1508,Z6082,Z1508,Z1508⟩,⟨(R Z2398 u78 78),Z7349,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3501⟩,⟨⟨(R u65 Z840 65),Z5474,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z6414,Z1729,Z1729⟩,⟨Z2649,Z7808,Z2649,Z2649⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4610 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1119,(R Z5716 u106 106),Z1119,Z1119⟩,⟨(R Z1998 u47 47),Z6773,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4849 u78 78) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1338 90),Z5841,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2264,Z7076,Z2264,Z2264⟩,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨Z659,Z5182,Z659,Z659⟩,⟨(R u32 Z1560 32),Z6174,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2444 111),Z7423,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3591⟩,⟨⟨Z935,(R Z5507 u124 124),Z935,Z935⟩,⟨Z1813,Z6478,Z1813,Z1813⟩,(R u53 Z2725 53),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4026 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),Z5567,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),Z6578,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2763 53)⟩,⟨⟨Z244,Z4706,Z244,Z244⟩,⟨Z1165,(R Z5760 u106 106),Z1165,Z1165⟩,⟨(R u120 Z2068 120),Z6834,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u79 Z531 79),(R Z4877 u78 78),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1392,Z5962,Z1392,Z1392⟩,⟨Z2346,Z7183,Z2346,Z2346⟩,Z3385⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z5267,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z6274,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨(R u111 Z2487 111),Z7469,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4214 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5664 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1914 117),Z6674,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u120 Z2892 120)⟩,⟨⟨Z310,(R Z4766 u78 78),Z310,Z310⟩,⟨(R u120 Z1221 120),(R Z5788 u106 106),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2151,Z6923,Z2151,Z2151⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z577 68),(R Z4903 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1476,Z6030,Z1476,Z1476⟩,⟨Z2363,Z7301,Z2363,Z2363⟩,Z3456⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z5311 u124 124),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u32 Z1627 32),Z6358,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2581,Z7655,Z2581,Z2581⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4542 u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1093,Z5691,Z1093,Z1093⟩,⟨Z1955,Z6744,Z1955,Z1955⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z366 68),(R (R Z4823 u78 78) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z5818,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2228 111),Z7056,(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u111 Z3254 111)⟩,⟨⟨(R u79 Z639 79),(R Z5150 u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1515 32),Z6110,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u111 Z2430 111),Z7365,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3530⟩,⟨⟨Z859,(R Z5485 u124 124),Z859,Z859⟩,⟨Z1744,Z6426,Z1744,Z1744⟩,Z2665,Z3803⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4646,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1127 u118 118),Z5725,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u111 Z2008 111),Z6781,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4859 u78 78) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1343,Z5846,Z1343,Z1343⟩,⟨(R (R Z2289 u106 106) u124 124),Z7109,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3323⟩,⟨⟨Z663,Z5192,Z663,Z663⟩,⟨Z1568,Z6190,Z1568,Z1568⟩,⟨(R u111 Z2448 111),Z7430,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3596⟩,⟨⟨Z942,Z5535,Z942,Z942⟩,⟨Z1817,Z6502,Z1817,Z1817⟩,(R u53 Z2732 53),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4040 u78 78) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z5574 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),Z6602,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2820 53)⟩,⟨⟨Z251,(R Z4723 u124 124),Z251,Z251⟩,⟨Z1176,(R Z5767 u106 106),Z1176,Z1176⟩,⟨(R u120 Z2076 120),Z6850,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u121 Z3037 121)⟩,⟨⟨Z546,(R Z4883 u78 78),Z546,Z546⟩,⟨(R Z1418 u26 26),Z5978,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2351,Z7193,Z2351,Z2351⟩,Z3413⟩,⟨⟨(R u79 Z739 79),(R (R Z5274 u106 106) u124 124),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1614 32),Z6298,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2495,Z7481,Z2495,Z2495⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4252,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5669 u106 106) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1935,Z6719,Z1935,Z1935⟩,(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩,⟨⟨(R u4 Z335 4),(R Z4783 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1250 57),Z5795,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2161,Z6940,Z2161,Z2161⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z586 68),Z5072,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1495,Z6050,Z1495,Z1495⟩,⟨Z2367,Z7323,Z2367,Z2367⟩,Z3472⟩,⟨⟨Z771,Z5429,Z771,Z771⟩,⟨(R u65 Z1692 65),Z6374,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u118 118),Z7700,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4563 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1103,Z5701,Z1103,Z1103⟩,⟨Z1968,Z6759,Z1968,Z1968⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z373 68),(R Z4840 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u90 Z1326 90),Z5823,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2239,Z7062,Z2239,Z2239⟩,(R u64 Z3265 64)⟩,⟨⟨Z645,(R Z5162 u124 124),Z645,Z645⟩,⟨(R u90 Z1533 90),Z6134,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z7399,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,Z3538⟩,⟨⟨(R Z888 u26 26),Z5492,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1762 u106 106),Z6450,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2680,Z3809⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4664 u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,Z5733,Z1135,Z1135⟩,⟨(R u111 Z2021 111),Z6787,(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u57 Z2954 57)⟩,⟨⟨Z440,(R (R Z4863 u78 78) u106 106),Z440,Z440⟩,⟨Z1358,(R Z5854 u124 124),Z1358,Z1358⟩,⟨(R Z2293 u124 124),Z7119,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3337⟩,⟨⟨Z667,Z5221,Z667,Z667⟩,⟨Z1592,Z6202,Z1592,Z1592⟩,⟨Z2467,Z7439,Z2467,Z2467⟩,Z3633⟩,⟨⟨Z961,(R Z5544 u106 106),Z961,Z961⟩,⟨(R u4 Z1827 4),Z6514,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2744 117),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R Z5556 u124 124),Z969,Z969⟩,⟨(R u4 Z1836 4),Z6542,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u65 Z212 65),Z4672,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1156,(R Z5750 u124 124),Z1156,Z1156⟩,⟨Z2052,Z6809,Z2052,Z2052⟩,(R u57 Z3000 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4869 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1374,Z5862,Z1374,Z1374⟩,⟨(R Z2319 u47 47),Z7141,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3355⟩,⟨⟨Z672,Z5250,Z672,Z672⟩,⟨Z1597,Z6226,Z1597,Z1597⟩,⟨Z2472,Z7455,Z2472,Z2472⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4048 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R Z5585 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),Z6630,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R Z279 u78 78),Z4730,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1181,(R Z5773 u106 106),Z1181,Z1181⟩,⟨(R u57 Z2095 57),Z6874,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u4 Z557 4),(R (R Z4891 u78 78) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1450,Z5998,Z1450,Z1450⟩,⟨Z2356,Z7248,Z2356,Z2356⟩,Z3424⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z5283,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z6318,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7568,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4398,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5677 u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1947,Z6735,Z1947,Z1947⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z346 4),(R Z4814 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5802,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2215 u47 47),Z6992,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3183⟩,⟨⟨Z599,Z5113,Z599,Z599⟩,⟨(R u32 Z1502 32),Z6070,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2395 u106 106),Z7339,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3495⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5466 u106 106),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1712,Z6402,Z1712,Z1712⟩,⟨Z2635,Z7744,Z2635,Z2635⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4588 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1113,(R Z5709 u106 106),Z1113,Z1113⟩,⟨Z1977,Z6769,Z1977,Z1977⟩,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4846 u78 78) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1335 90),(R Z5836 u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2254,Z7071,Z2254,Z2254⟩,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨Z656,(R Z5175 u124 124),Z656,Z656⟩,⟨(R u32 Z1555 32),Z6154,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z7414,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3585⟩,⟨⟨Z913,(R Z5500 u124 124),Z913,Z913⟩,⟨Z1788,Z6470,Z1788,Z1788⟩,(R Z2716 u124 124),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4013 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z978 4),(R Z5563 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),Z6562,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2760 53)⟩,⟨⟨(R u65 Z219 65),Z4690,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1161,(R Z5754 u106 106),Z1161,Z1161⟩,⟨Z2061,Z6824,Z2061,Z2061⟩,(R u57 Z3010 57)⟩,⟨⟨Z517,(R Z4874 u78 78),Z517,Z517⟩,⟨Z1389,(R Z5872 u124 124),Z1389,Z1389⟩,⟨(R u111 Z2323 111),Z7173,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3376⟩,⟨⟨(R u79 Z732 79),Z5260,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1607 32),Z6254,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u111 Z2482 111),Z7461,(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4186,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),Z5661,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),Z6654,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2847 117)⟩,⟨⟨(R Z302 u15 15),(R Z4760 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u120 Z1212 120),(R Z5782 u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2131 u106 106),Z6904,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3072⟩,⟨⟨(R u4 Z564 4),(R Z4897 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1471,Z6010,Z1471,Z1471⟩,⟨Z2360,Z7296,Z2360,Z2360⟩,Z3430⟩,⟨⟨(R u79 Z748 79),Z5296,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z6334,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2576,Z7623,Z2576,Z2576⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4502 u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1076,Z5685,Z1076,Z1076⟩,⟨Z1951,Z6739,Z1951,Z1951⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z353 4),(R Z4818 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1276 121),(R Z5815 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2222 111),Z7048,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R Z3209 u118 118)⟩,⟨⟨Z619,Z5147,Z619,Z619⟩,⟨Z1509,Z6086,Z1509,Z1509⟩,⟨(R (R Z2399 u78 78) u106 106),Z7353,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3503⟩,⟨⟨(R u65 Z843 65),Z5476,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,Z6416,Z1734,Z1734⟩,⟨Z2660,Z7823,Z2660,Z2660⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4624,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1124 u118 118),(R Z5722 u124 124),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2001 u47 47),Z6774,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z418 65),(R Z4853 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1339 90),Z5842,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2266,Z7077,Z2266,Z2266⟩,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨Z660,Z5186,Z660,Z660⟩,⟨(R u32 Z1562 32),Z6178,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z7425,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3593⟩,⟨⟨Z938,Z5508,Z938,Z938⟩,⟨Z1814,Z6494,Z1814,Z1814⟩,(R u53 Z2728 53),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4028 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z5569 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),Z6581,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2817 53)⟩,⟨⟨Z248,Z4708,Z248,Z248⟩,⟨Z1166,(R Z5761 u106 106),Z1166,Z1166⟩,⟨(R u120 Z2070 120),Z6835,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u79 Z532 79),(R (R Z4880 u78 78) u124 124),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1393,Z5966,Z1393,Z1393⟩,⟨Z2348,Z7189,Z2348,Z2348⟩,Z3386⟩,⟨⟨(R u79 Z736 79),(R Z5268 u106 106),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1611 32),Z6278,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u111 Z2489 111),Z7474,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4222,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1033 53),(R Z5665 u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1917 117),Z6682,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u120 Z2895 120)⟩,⟨⟨(R u79 Z327 79),(R Z4767 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u120 Z1224 120),Z5789,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2154,Z6927,Z2154,Z2154⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z580 68),Z5064,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1479,Z6034,Z1479,Z1479⟩,⟨Z2364,Z7302,Z2364,Z2364⟩,Z3458⟩,⟨⟨(R u79 Z752 79),Z5312,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1659,Z6362,Z1659,Z1659⟩,⟨Z2582,Z7678,Z2582,Z2582⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4550,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1098,Z5692,Z1098,Z1098⟩,⟨Z1959,Z6749,Z1959,Z1959⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z367 68),(R Z4824 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u90 Z1315 90),(R Z5820 u124 124),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u111 Z2232 111),Z7057,(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R u111 Z3256 111)⟩,⟨⟨(R u79 Z640 79),(R (R Z5154 u106 106) u124 124),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1516 32),Z6114,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z7383,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,Z3531⟩,⟨⟨Z864,Z5487,Z864,Z864⟩,⟨Z1750,Z6430,Z1750,Z1750⟩,Z2666,Z3805⟩⟩,⟨⟨⟨Z175,Z4647,Z175,Z175⟩,⟨(R Z1128 u118 118),(R Z5729 u124 124),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2010,Z6782,Z2010,Z2010⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4860 u78 78) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1346,(R Z5850 u124 124),Z1346,Z1346⟩,⟨(R Z2290 u106 106),Z7110,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3325⟩,⟨⟨Z664,Z5208,Z664,Z664⟩,⟨Z1571,Z6194,Z1571,Z1571⟩,⟨Z2454,Z7435,Z2454,Z2454⟩,Z3613⟩,⟨⟨Z954,(R Z5539 u124 124),Z954,Z954⟩,⟨Z1818,Z6506,Z1818,Z1818⟩,(R u53 Z2735 53),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4044 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),Z5576,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1871,Z6606,Z1871,Z1871⟩,(R u53 Z2821 53)⟩,⟨⟨Z254,(R Z4724 u124 124),Z254,Z254⟩,⟨Z1177,(R Z5768 u106 106),Z1177,Z1177⟩,⟨Z2078,Z6851,Z2078,Z2078⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z548 4),(R Z4884 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u90 Z1422 90),Z5982,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2352,Z7196,Z2352,Z2352⟩,Z3417⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z5276 u106 106),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z6302,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2498,Z7510,Z2498,Z2498⟩,Z3694⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4346,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5670 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z6722,Z1937,Z1937⟩,(R u120 (R Z2908 u118 118) 120)⟩,⟨⟨(R u4 Z339 4),(R Z4799 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1251 57),Z5796,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2189,Z6941,Z2189,Z2189⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z587 68),Z5095,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1496,Z6054,Z1496,Z1496⟩,⟨Z2368,Z7332,Z2368,Z2368⟩,Z3488⟩,⟨⟨(R u32 Z772 32),Z5430,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u65 Z1698 65),Z6378,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u118 118),Z7718,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4564 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1104,(R Z5705 u124 124),Z1104,Z1104⟩,⟨(R Z1971 u118 118),Z6764,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z377 68),(R Z4841 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u90 Z1327 90),Z5826,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2243,Z7063,Z2243,Z2243⟩,(R u64 Z3267 64)⟩,⟨⟨(R Z650 u78 78),Z5164,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u90 Z1544 90),Z6138,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z7400,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,Z3540⟩,⟨⟨(R u90 Z895 90),Z5493,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1763 u106 106),Z6454,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2691 u56 56),Z3823⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4666,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,(R Z5735 u124 124),Z1137,Z1137⟩,⟨Z2026,Z6788,Z2026,Z2026⟩,(R u121 Z2977 121)⟩,⟨⟨Z447,(R (R (R Z4865 u78 78) u106 106) u124 124),Z447,Z447⟩,⟨Z1363,Z5855,Z1363,Z1363⟩,⟨(R (R Z2294 u106 106) u124 124),Z7128,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3341⟩,⟨⟨Z668,Z5228,Z668,Z668⟩,⟨(R u79 Z1593 79),Z6206,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u64 Z2468 64),Z7440,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3635⟩,⟨⟨Z964,(R (R Z5548 u106 106) u124 124),Z964,Z964⟩,⟨(R u4 Z1828 4),Z6518,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2745 117),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z970,Z5557,Z970,Z970⟩,⟨(R u4 Z1837 4),Z6546,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R (R u117 Z2752 117) u118 118)⟩,⟨⟨(R u65 Z213 65),Z4674,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1157,(R Z5751 u124 124),Z1157,Z1157⟩,⟨(R Z2055 u56 56),Z6818,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z3001 57)⟩,⟨⟨Z493,(R Z4870 u78 78),Z493,Z493⟩,⟨Z1375,(R Z5866 u124 124),Z1375,Z1375⟩,⟨Z2320,Z7148,Z2320,Z2320⟩,Z3357⟩,⟨⟨Z675,Z5257,Z675,Z675⟩,⟨(R u79 Z1598 79),Z6234,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u64 Z2473 64),Z7456,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4166,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),Z5586,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),Z6634,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨(R Z280 u78 78),Z4731,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1182,(R (R Z5776 u106 106) u124 124),Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z6876,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 Z3069 64)⟩,⟨⟨(R u4 Z560 4),(R Z4892 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1459,Z6002,Z1459,Z1459⟩,⟨Z2357,Z7260,Z2357,Z2357⟩,Z3425⟩,⟨⟨(R u79 Z745 79),Z5285,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u32 Z1620 32),Z6322,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7578,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4410 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),Z5679,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1948,Z6736,Z1948,Z1948⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z347 4),(R Z4815 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5804 u124 124),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u111 Z2216 111),Z7004,(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨Z605,Z5114,Z605,Z605⟩,⟨(R u32 Z1503 32),Z6074,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2396 u78 78) u106 106),Z7344,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3498⟩,⟨⟨Z811,(R (R Z5470 u106 106) u124 124),Z811,Z811⟩,⟨Z1717,Z6406,Z1717,Z1717⟩,⟨Z2639,Z7782,Z2639,Z2639⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4600,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1114,(R Z5710 u106 106),Z1114,Z1114⟩,⟨Z1984,Z6770,Z1984,Z1984⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z392 1),(R Z4847 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1336 90),Z5837,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2256,Z7072,Z2256,Z2256⟩,(R u64 Z3276 64)⟩,⟨⟨Z657,Z5176,Z657,Z657⟩,⟨(R u32 Z1557 32),Z6162,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z7417,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3586⟩,⟨⟨Z917,Z5502,Z917,Z917⟩,⟨Z1789,Z6473,Z1789,Z1789⟩,(R u53 Z2722 53),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4016 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),Z5564,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),Z6570,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2761 53)⟩,⟨⟨Z225,Z4692,Z225,Z225⟩,⟨Z1163,(R (R Z5758 u106 106) u124 124),Z1163,Z1163⟩,⟨(R u120 Z2062 120),Z6825,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z518 u15 15),(R Z4875 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1390,Z5954,Z1390,Z1390⟩,⟨(R u111 Z2325 111),Z7175,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3382⟩,⟨⟨(R u79 Z733 79),Z5261,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1608 32),Z6262,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u111 Z2484 111),Z7462,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4188,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,Z5662,Z1023,Z1023⟩,⟨(R u117 Z1909 117),Z6658,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2848 117)⟩,⟨⟨(R Z303 u15 15),(R Z4761 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u120 Z1215 120),(R (R Z5786 u106 106) u124 124),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2147,Z6910,Z2147,Z2147⟩,Z3076⟩,⟨⟨(R u4 Z566 4),(R (R Z4901 u78 78) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1472,Z6014,Z1472,Z1472⟩,⟨Z2361,Z7297,Z2361,Z2361⟩,Z3451⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z5297,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z6342,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2579,Z7643,Z2579,Z2579⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4510,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1082,Z5686,Z1082,Z1082⟩,⟨Z1952,Z6742,Z1952,Z1952⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z361 68),(R Z4819 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1277 121),Z5816,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,Z7053,Z2224,Z2224⟩,Z3211⟩,⟨⟨(R u79 Z637 79),(R Z5148 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1510,Z6094,Z1510,Z1510⟩,⟨(R (R Z2400 u78 78) u106 106),Z7358,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3505⟩,⟨⟨(R u65 Z849 65),(R Z5478 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1736,Z6418,Z1736,Z1736⟩,⟨Z2661,Z7833,Z2661,Z2661⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4638 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1125 u118 118),Z5723,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2003 u47 47),Z6775,(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z2946⟩,⟨⟨(R u65 Z421 65),(R (R Z4856 u78 78) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1340 90),(R Z5844 u124 124),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2267,Z7078,Z2267,Z2267⟩,Z3317⟩,⟨⟨Z661,(R Z5190 u124 124),Z661,Z661⟩,⟨Z1564,Z6182,Z1564,Z1564⟩,⟨(R u111 (R u79 Z2446 79) 111),Z7428,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3594⟩,⟨⟨Z940,(R Z5529 u124 124),Z940,Z940⟩,⟨Z1815,Z6498,Z1815,Z1815⟩,(R u53 Z2729 53),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4032 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z5570,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),Z6582,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2818 53)⟩,⟨⟨Z249,(R Z4721 u124 124),Z249,Z249⟩,⟨Z1167,(R Z5762 u106 106),Z1167,Z1167⟩,⟨(R u120 Z2072 120),Z6839,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u79 Z538 79),(R Z4881 u78 78),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1394,Z5970,Z1394,Z1394⟩,⟨Z2349,Z7190,Z2349,Z2349⟩,Z3390⟩,⟨⟨(R u79 Z737 79),(R Z5269 u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1612 32),Z6286,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2491,Z7475,Z2491,Z2491⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4242 u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5666 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1919,Z6694,Z1919,Z1919⟩,(R u120 Z2904 120)⟩,⟨⟨Z330,(R Z4777 u78 78),Z330,Z330⟩,⟨(R Z1229 u96 96),(R Z5793 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2157,Z6934,Z2157,Z2157⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z581 68),Z5065,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1481,Z6042,Z1481,Z1481⟩,⟨Z2365,Z7303,Z2365,Z2365⟩,Z3470⟩,⟨⟨Z758,Z5424,Z758,Z758⟩,⟨(R u1 Z1663 1),Z6366,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z7688,Z2585,Z2585⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4561 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1100,(R Z5695 u124 124),Z1100,Z1100⟩,⟨Z1961,Z6751,Z1961,Z1961⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z371 68),(R Z4825 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u90 Z1320 90),Z5821,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u111 Z2233 111),Z7058,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u79 Z641 79),(R Z5156 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1520,Z6122,Z1520,Z1520⟩,⟨(R u111 Z2432 111),Z7388,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3533⟩,⟨⟨Z877,Z5489,Z877,Z877⟩,⟨(R Z1760 u106 106),Z6434,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2668,Z3806⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4656,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1129,Z5730,Z1129,Z1129⟩,⟨(R u111 Z2012 111),Z6783,(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4861 u78 78) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1347,(R Z5851 u124 124),Z1347,Z1347⟩,⟨(R (R Z2291 u106 106) u124 124),Z7113,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3327⟩,⟨⟨Z665,Z5215,Z665,Z665⟩,⟨Z1590,Z6198,Z1590,Z1590⟩,⟨Z2465,Z7437,Z2465,Z2465⟩,Z3617⟩,⟨⟨Z956,Z5540,Z956,Z956⟩,⟨(R u4 Z1822 4),Z6510,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2736 53),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4045 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z5578 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1874 53),Z6610,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2822 53)⟩,⟨⟨Z264,(R Z4726 u124 124),Z264,Z264⟩,⟨Z1178,(R Z5769 u106 106),Z1178,Z1178⟩,⟨Z2083,Z6852,Z2083,Z2083⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z4886 u78 78) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u90 Z1423 90),Z5986,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2353,Z7197,Z2353,Z2353⟩,Z3418⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z5277,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z6306,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R Z2506 u128 128),Z7518,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4358 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5671 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1939,Z6726,Z1939,Z1939⟩,(R (R u120 (R Z2909 u118 118) 120) u128 128)⟩,⟨⟨(R u4 Z340 4),(R Z4806 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1253 57),(R Z5799 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2198,Z6961,Z2198,Z2198⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z589 68),Z5101,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1498,Z6058,Z1498,Z1498⟩,⟨Z2377,Z7334,Z2377,Z2377⟩,Z3489⟩,⟨⟨Z773,Z5453,Z773,Z773⟩,⟨(R u65 Z1700 65),Z6382,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u118 118),Z7723,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4566 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1105,(R Z5706 u124 124),Z1105,Z1105⟩,⟨(R Z1973 u118 118),Z6766,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z378 68),(R Z4842 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u90 Z1328 90),Z5827,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2245,Z7064,Z2245,Z2245⟩,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z653,Z5165,Z653,Z653⟩,⟨(R (R Z1550 u78 78) u96 96),Z6142,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z7402,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,Z3574⟩,⟨⟨(R u90 Z899 90),Z5494,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1765,Z6458,Z1765,Z1765⟩,(R Z2692 u56 56),Z3830⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4669,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1146,Z5736,Z1146,Z1146⟩,⟨Z2030,Z6789,Z2030,Z2030⟩,(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨(R Z461 u26 26),(R (R Z4866 u78 78) u106 106),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1368,Z5856,Z1368,Z1368⟩,⟨Z2295,Z7133,Z2295,Z2295⟩,Z3351⟩,⟨⟨Z669,(R Z5232 u124 124),Z669,Z669⟩,⟨Z1594,Z6210,Z1594,Z1594⟩,⟨Z2469,Z7449,Z2469,Z2469⟩,Z3637⟩,⟨⟨Z966,(R Z5549 u106 106),Z966,Z966⟩,⟨(R u4 Z1831 4),Z6526,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2747 117),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z973 4),Z5558,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),Z6550,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2758 53)⟩,⟨⟨(R u65 Z214 65),Z4676,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1158,Z5752,Z1158,Z1158⟩,⟨(R Z2056 u56 56),Z6820,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z514 u15 15),(R Z4871 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1385,(R Z5867 u124 124),Z1385,Z1385⟩,⟨(R Z2321 u47 47),Z7158,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3359⟩,⟨⟨Z676,(R Z5258 u106 106),Z676,Z676⟩,⟨(R u79 Z1599 79),Z6242,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u64 Z2474 64),Z7457,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4178 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),Z5655,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),Z6638,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2843 117)⟩,⟨⟨Z281,Z4732,Z281,Z281⟩,⟨(R u32 Z1184 32),(R Z5777 u106 106),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2123 121),Z6886,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u4 Z561 4),(R Z4893 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1469,Z6006,Z1469,Z1469⟩,⟨Z2358,Z7294,Z2358,Z2358⟩,Z3427⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z5291,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z6326,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7588,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4418,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),Z5680,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1949,Z6737,Z1949,Z1949⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z4816 u78 78) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5806,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u111 Z2220 111),Z7027,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨Z607,Z5137,Z607,Z607⟩,⟨(R u32 Z1504 32),Z6078,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R Z2397 u78 78) u106 106),Z7348,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3500⟩,⟨⟨(R u1 Z814 1),(R Z5472 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1718,Z6410,Z1718,Z1718⟩,⟨Z2646,Z7787,Z2646,Z2646⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4604,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1116,(R (R Z5714 u106 106) u124 124),Z1116,Z1116⟩,⟨Z1990,Z6771,Z1990,Z1990⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z398 1),(R Z4848 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1337 90),(R Z5840 u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2258,Z7073,Z2258,Z2258⟩,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z658,Z5177,Z658,Z658⟩,⟨(R u32 Z1558 32),Z6170,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z7418,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3589⟩,⟨⟨Z922,(R Z5506 u124 124),Z922,Z922⟩,⟨Z1805,Z6474,Z1805,Z1805⟩,(R u53 Z2724 53),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4024 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z982 4),Z5565,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),Z6574,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2762 53)⟩,⟨⟨Z228,Z4704,Z228,Z228⟩,⟨Z1164,(R Z5759 u106 106),Z1164,Z1164⟩,⟨(R u120 Z2064 120),Z6830,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u79 Z520 79),(R Z4876 u78 78),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1391,Z5958,Z1391,Z1391⟩,⟨(R u111 Z2336 111),Z7179,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3384⟩,⟨⟨(R u79 Z734 79),Z5266,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1609 32),Z6270,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u111 Z2485 111),Z7463,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4206,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5663 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1913 117),Z6666,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u120 Z2891 120)⟩,⟨⟨(R Z306 u15 15),(R (R Z4765 u78 78) u124 124),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u120 Z1218 120),(R (R Z5787 u106 106) u124 124),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2149,Z6917,Z2149,Z2149⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z4902 u78 78) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1473,Z6022,Z1473,Z1473⟩,⟨Z2362,Z7298,Z2362,Z2362⟩,Z3455⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z5310 u124 124),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z6350,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2580,Z7648,Z2580,Z2580⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4512,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,(R Z5690 u124 124),Z1088,Z1088⟩,⟨Z1954,Z6743,Z1954,Z1954⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z365 68),(R Z4820 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),Z5817,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2226 111),Z7055,(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u79 Z638 79),(R Z5149 u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1514 32),Z6106,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u111 Z2428 111),Z7364,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3527⟩,⟨⟨(R u65 Z851 65),Z5481,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1738,Z6422,Z1738,Z1738⟩,⟨Z2662,Z7844,Z2662,Z2662⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4645,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1126 u118 118),Z5724,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u111 Z2005 111),Z6780,(R u111 Z2005 111),(R u111 Z2005 111)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z422 65),(R Z4858 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z5845,Z1341,Z1341⟩,⟨Z2268,Z7107,Z2268,Z2268⟩,Z3319⟩,⟨⟨Z662,(R Z5191 u124 124),Z662,Z662⟩,⟨Z1566,Z6186,Z1566,Z1566⟩,⟨(R u111 (R u79 Z2447 79) 111),Z7429,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3595⟩,⟨⟨Z941,Z5531,Z941,Z941⟩,⟨Z1816,Z6500,Z1816,Z1816⟩,(R u53 Z2731 53),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4038 u78 78) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z990 4),Z5571,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),Z6594,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2819 53)⟩,⟨⟨Z250,(R Z4722 u124 124),Z250,Z250⟩,⟨Z1172,(R Z5766 u106 106),Z1172,Z1172⟩,⟨(R u120 Z2073 120),Z6844,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u121 Z3036 121)⟩,⟨⟨Z543,(R Z4882 u78 78),Z543,Z543⟩,⟨(R u32 Z1401 32),Z5974,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2350,Z7191,Z2350,Z2350⟩,Z3412⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z5270 u106 106),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z6294,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2493,Z7479,Z2493,Z2493⟩,Z3690⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4250,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5667 u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,Z6716,Z1924,Z1924⟩,(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩,⟨⟨Z334,(R (R Z4781 u78 78) u124 124),Z334,Z334⟩,⟨(R u57 Z1248 57),Z5794,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2159,Z6935,Z2159,Z2159⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z583 68),(R Z5070 u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1487,Z6046,Z1487,Z1487⟩,⟨Z2366,Z7321,Z2366,Z2366⟩,Z3471⟩,⟨⟨(R u32 Z770 32),(R Z5428 u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1689 65),Z6370,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z7693,Z2602,Z2602⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4562 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1101,Z5697,Z1101,Z1101⟩,⟨Z1965,Z6755,Z1965,Z1965⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z4839 u78 78) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u90 Z1325 90),Z5822,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u111 Z2234 111),Z7059,(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R Z3259 u128 128)⟩,⟨⟨Z644,Z5157,Z644,Z644⟩,⟨(R u90 Z1531 90),Z6130,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u111 Z2433 111),Z7390,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3534⟩,⟨⟨(R Z885 u26 26),(R Z5491 u124 124),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1761,Z6442,Z1761,Z1761⟩,Z2669,Z3808⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4662 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,Z5731,Z1134,Z1134⟩,⟨(R u111 Z2014 111),Z6784,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u57 Z2952 57)⟩,⟨⟨Z436,(R (R Z4862 u78 78) u106 106),Z436,Z436⟩,⟨Z1349,Z5852,Z1349,Z1349⟩,⟨(R (R Z2292 u106 106) u124 124),Z7114,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3331⟩,⟨⟨Z666,(R Z5219 u124 124),Z666,Z666⟩,⟨(R u79 Z1591 79),Z6200,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u64 Z2466 64),Z7438,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3620⟩,⟨⟨Z958,Z5541,Z958,Z958⟩,⟨(R u4 Z1825 4),Z6513,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2742 117),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4046 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),Z5580,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1877 53),Z6614,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨(R Z275 u78 78),(R Z4728 u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1179,(R (R Z5771 u106 106) u124 124),Z1179,Z1179⟩,⟨(R u57 Z2086 57),Z6859,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z554 4),(R Z4887 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5990,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2354,Z7217,Z2354,Z2354⟩,Z3420⟩,⟨⟨(R u79 Z742 79),Z5278,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1617 32),Z6310,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7557,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4366,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),Z5672,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1942,Z6732,Z1942,Z1942⟩,(R (R u120 (R Z2911 u118 118) 120) u128 128)⟩,⟨⟨(R u4 Z341 4),(R (R Z4810 u78 78) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1254 57),Z5800,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2210 u47 47),Z6972,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3158⟩,⟨⟨(R u68 Z590 68),Z5108,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1499,Z6062,Z1499,Z1499⟩,⟨Z2382,Z7335,Z2382,Z2382⟩,Z3491⟩,⟨⟨(R u32 Z774 32),Z5457,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1703 65),Z6386,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2623,Z7728,Z2623,Z2623⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4578 u106 106) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1108,Z5707,Z1108,Z1108⟩,⟨(R Z1975 u118 118),Z6767,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z379 68),(R Z4843 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u90 Z1331 90),Z5831,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2248,Z7069,Z2248,Z2248⟩,(R u64 Z3270 64)⟩,⟨⟨Z654,(R Z5169 u124 124),Z654,Z654⟩,⟨Z1553,Z6146,Z1553,Z1553⟩,⟨(R u111 Z2438 111),Z7406,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3575⟩,⟨⟨(R u90 Z901 90),(R Z5496 u124 124),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1782,Z6460,Z1782,Z1782⟩,(R u120 Z2693 120),Z3833⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4670,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1151,Z5737,Z1151,Z1151⟩,⟨Z2032,Z6798,Z2032,Z2032⟩,(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨Z462,(R (R Z4867 u78 78) u106 106),Z462,Z462⟩,⟨Z1372,(R Z5860 u124 124),Z1372,Z1372⟩,⟨(R Z2316 u47 47),Z7139,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3352⟩,⟨⟨Z670,Z5233,Z670,Z670⟩,⟨(R u79 Z1595 79),Z6214,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u64 Z2470 64),Z7453,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3641⟩,⟨⟨Z967,(R Z5550 u106 106),Z967,Z967⟩,⟨(R u4 Z1833 4),Z6534,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2748 117),Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22609 ok22609)
