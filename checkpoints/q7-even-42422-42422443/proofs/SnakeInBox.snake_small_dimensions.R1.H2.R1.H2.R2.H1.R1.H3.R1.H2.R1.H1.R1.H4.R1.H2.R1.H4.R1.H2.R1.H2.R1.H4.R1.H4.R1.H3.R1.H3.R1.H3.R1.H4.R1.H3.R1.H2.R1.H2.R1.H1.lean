import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s38329 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260681) (lf 1044959920468590648) (lf 90117)) (node (lf 55528894341157) (lf 918828887084204037) (lf 6936768486617095995412) (lf 55528894341157)) (node (lf 1515681) (lf 1116994970222805020) (lf 8560280145480326545468) (lf 1515681)) (node (lf 122610177982670) (lf 9298140896832749518900) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 1138699) (lf 3424565) (lf 5903651734897633214476) (lf 1138699)) (node (lf 26941055082509) (lf 963869285364187188) (lf 8191147084731138834454) (lf 26941055082509)) (node (lf 13758980291) (lf 1144013269854748702) (lf 13758980291) (lf 13758980291)) (node (lf 1908841) (lf 9150548933142830039098) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 3408231) (lf 8117540246923703418892) (lf 12013707411)) (node (lf 3959873587) (lf 1135019264605519877) (lf 6936714450018637217824) (lf 3959873587)) (node (lf 6107619411) (lf 7600869300864496861228) (lf 6107619411) (lf 6107619411)) (node (lf 8523735119) (lf 9298185953719744233562) (lf 8523735119) (lf 8523735119))) (node (node (lf 102264984453258) (lf 112159112134684) (lf 7969786151448175050766) (lf 102264984453258)) (node (lf 12416639157) (lf 95660598870044) (lf 6789194543922755797030) (lf 12416639157)) (node (lf 136903762043033) (lf 8043618181331607306286) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783927) (lf 1130506870629826582) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1335435) (lf 3293461) (lf 1044959920737026108) (lf 1335435)) (node (lf 56628540203047) (lf 1035922479140667399) (lf 8560172037099036901396) (lf 56628540203047)) (node (lf 97926681079912863791333380) (lf 1026938369496236060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 761937) (lf 8412553067204515938358) (lf 761937) (lf 761937))) (node (node (lf 42334217805837) (lf 3473723) (lf 720652911562194956) (lf 42334217805837)) (node (lf 130304007577741) (lf 1144013270459334708) (lf 891795194960723990) (lf 130304007577741)) (node (lf 51132458639373) (lf 1144016568389681182) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712016073) (lf 9372062984415078187066) (lf 16712016073) (lf 16712016073))) (node (node (lf 810731505810817156) (lf 3482023) (lf 6789077437138304417806) (lf 810731505810817156)) (node (lf 33538661720085) (lf 1144027563976278094) (lf 8191147090228696973344) (lf 33538661720085)) (node (lf 14161584277) (lf 7600896322462261133356) (lf 14161584277) (lf 14161584277)) (node (lf 130857723297968) (lf 138001326563388) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 18143888187405) (lf 138547391594524) (lf 882783597659455502) (lf 18143888187405)) (node (lf 11585104750433446281258) (lf 837764092583575580) (lf 891803991053746214) (lf 11585104750433446281258)) (node (lf 122610245001371) (lf 8412679163596036030510) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905708339416) (lf 1022438072027676698) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 122887) (lf 3490079) (lf 6789041407241773760524) (lf 122887)) (node (lf 3288670245) (lf 837765192095219717) (lf 7305604289999667413014) (lf 3288670245)) (node (lf 118211393151171) (lf 1135043453861691420) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876069) (lf 8486466144289054965814) (lf 1876069) (lf 1876069))) (node (node (lf 81605370651179753903570950) (lf 3440973) (lf 7969741114352389636108) (lf 81605370651179753903570950)) (node (lf 11142328842871013457934) (lf 1144014369970962486) (lf 720660608143589402) (lf 11142328842871013457934)) (node (lf 8707854107422429315212) (lf 1135024762163740702) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941675) (lf 9371972922318135263308) (lf 1941675) (lf 1941675))) (node (node (lf 1677910037) (lf 3539325) (lf 693632413309550606) (lf 1677910037)) (node (lf 846776247694688404) (lf 1135026961187028997) (lf 8191237162221244547104) (lf 846776247694688404)) (node (lf 103367511432038939215052822) (lf 8412643133699505373228) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056439) (lf 1022438071088152588) (lf 2056439) (lf 2056439))) (node (node (lf 52229017165851) (lf 102263507337246) (lf 8117243013746342936596) (lf 52229017165851)) (node (lf 33539064438813) (lf 981880382318559260) (lf 7969885249331675054128) (lf 33539064438813)) (node (lf 68725718491165) (lf 6863008549512073887796) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389566525) (lf 1022438072430329888) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1106053) (lf 3440941) (lf 666609716033650700) (lf 1106053)) (node (lf 1400875) (lf 1135002771930857477) (lf 8560009908611962896406) (lf 1400875)) (node (lf 7047028805) (lf 837765192095219742) (lf 7047028805) (lf 7047028805)) (node (lf 57731273252903) (lf 7896125300132025040954) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288604689) (lf 3359067) (lf 7231970430594467725324) (lf 3288604689)) (node (lf 1369121227842846736) (lf 1135009369000722437) (lf 7969822186842263846938) (lf 1369121227842846736)) (node (lf 122609439694991) (lf 1144052852273938462) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389500973) (lf 9298185947122674466894) (lf 8389500973) (lf 8389500973))) (node (node (lf 14563877013) (lf 94560953008133) (lf 6493992582353198022670) (lf 14563877013)) (node (lf 12282388647) (lf 1117019159478976517) (lf 7305658340891777351716) (lf 12282388647)) (node (lf 135804653068439) (lf 6862999539014284247086) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023543) (lf 1022405086275698708) (lf 2023543) (lf 2023543))) (node (node (lf 2214846489) (lf 138547525812254) (lf 6936696429023057936404) (lf 2214846489)) (node (lf 139100905971885) (lf 837769590141796380) (lf 999900278654894136) (lf 139100905971885)) (node (lf 8523603999) (lf 7600977391653600460852) (lf 8523603999) (lf 8523603999)) (node (lf 8523849849) (lf 846767996055027750) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 155659) (lf 3244301) (lf 1130512370738184252) (lf 155659)) (node (lf 125906229436579) (lf 927836086473162759) (lf 6936804515414115024916) (lf 125906229436579)) (node (lf 12416589985) (lf 981896874993221660) (lf 999906875724660804) (lf 12416589985)) (node (lf 1144036915530088654) (lf 9298185932829023305780) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 9597722763) (lf 3424567) (lf 6789095450437302304780) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 1026919677798285317) (lf 7969822184643240591382) (lf 90673421238059478307651620)) (node (lf 14698537163) (lf 1026920777309929502) (lf 14698537163) (lf 14698537163)) (node (lf 108807751456828358694338600) (lf 8486484160886587736122) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14161207443) (lf 3539303) (lf 8560280119092047478796) (lf 14161207443)) (node (lf 12148170899) (lf 1144026464464650316) (lf 8117306070738196004896) (lf 12148170899)) (node (lf 1794259) (lf 9150395803058917769260) (lf 1794259) (lf 1794259)) (node (lf 2089199) (lf 9371981937213971415130) (lf 2089199) (lf 2089199))) (node (node (lf 981886983751221386) (lf 117656804573212) (lf 6936804512115580141582) (lf 981886983751221386)) (node (lf 16711622839) (lf 112155286552604) (lf 8560081975002093977638) (lf 16711622839)) (node (lf 1794139) (lf 9297996778346138517550) (lf 1794139) (lf 1794139)) (node (lf 9372063017957162926262) (lf 1130525562327777302) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1597603) (lf 3227927) (lf 124809334456400) (lf 1597603)) (node (lf 127005875298467) (lf 1135001672419213317) (lf 972858889278717972) (lf 127005875298467)) (node (lf 15369576645) (lf 1144031961552699420) (lf 15369576645) (lf 15369576645)) (node (lf 5973352481) (lf 9371783759039157452854) (lf 5973352481) (lf 5973352481))) (node (node (lf 95117487743115) (lf 3547567) (lf 8560009903114404757516) (lf 95117487743115)) (node (lf 130304812884109) (lf 927841587856785462) (lf 999881586957221910) (lf 130304812884109)) (node (lf 100344827939107644646129676) (lf 1035940071326973982) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893003) (lf 9150512914241415659596) (lf 893003) (lf 893003))) (node (node (lf 47832447049751) (lf 3506547) (lf 675618014800035854) (lf 47832447049751)) (node (lf 93091568025198314593222676) (lf 1135024762163740677) (lf 7969822190140798730272) (lf 93091568025198314593222676)) (node (lf 14832672917) (lf 8486340038001930223660) (lf 14832672917) (lf 14832672917)) (node (lf 974965) (lf 693631315072991244) (lf 974965) (lf 974965))) (node (node (lf 51129505521677) (lf 139646903238684) (lf 8191246159524894654478) (lf 51129505521677)) (node (lf 11585104749883086422042) (lf 981879282806915100) (lf 6936804530807277813808) (lf 11585104749883086422042)) (node (lf 9224362949183415074970) (lf 9150566940944269787182) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 136904768684216) (lf 1044959918455324698) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1171591) (lf 3195173) (lf 7969633027961332547596) (lf 1171591)) (node (lf 7046832169) (lf 927837189810274350) (lf 8191048005539336503318) (lf 7046832169)) (node (lf 7896134315035445444742) (lf 810742494416699422) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280612) (lf 9150566945342316298294) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 927820697673220230) (lf 3359055) (lf 7231916387398939181068) (lf 927820697673220230)) (node (lf 97318524510351) (lf 927843786880041018) (lf 8560009910810986151962) (lf 97318524510351)) (node (lf 52232238784583) (lf 1117012562409111582) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958059) (lf 9372081008709192351820) (lf 1958059) (lf 1958059))) (node (node (lf 2214797333) (lf 3441023) (lf 6125039686479826386958) (lf 2214797333)) (node (lf 11437512781245968695334) (lf 1144034161180262490) (lf 8117459193125526880288) (lf 11437512781245968695334)) (node (lf 119311441748119) (lf 8412679162496524402732) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 1130485979371716622) (lf 2056403) (lf 2056403))) (node (node (lf 17044242358287) (lf 113258757996574) (lf 6493947549655459119124) (lf 17044242358287)) (node (lf 68723570810925) (lf 1135002771930857500) (lf 8191345257408394657840) (lf 68723570810925)) (node (lf 16980353229) (lf 8486322028001467220020) (lf 16980353229) (lf 16980353229)) (node (lf 139104127525053) (lf 1022408385884373028) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1646727) (lf 3408175) (lf 8559955859918876213260) (lf 1646727)) (node (lf 11745468587) (lf 1144009971790233646) (lf 6936714444521079078934) (lf 11745468587)) (node (lf 13490512069) (lf 981880382318559262) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563297027211302) (lf 9150503897146556252218) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805715087) (lf 3490139) (lf 8117414146134136815628) (lf 10805715087)) (node (lf 11879702701) (lf 1144016568860000314) (lf 8117414153830718210074) (lf 11879702701)) (node (lf 1071978770998051014) (lf 7527055302971760164908) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1941709) (lf 9298276019115222040654) (lf 1941709) (lf 1941709))) (node (node (lf 7969822190145161576596) (lf 95666437472284) (lf 8117306060842591354894) (lf 7969822190145161576596)) (node (lf 16577388711) (lf 1135033558995271782) (lf 7305703376888051138596) (lf 16577388711)) (node (lf 9076798002144061571222) (lf 9297969756748374245422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800679) (lf 846758100450377748) (lf 8523800679) (lf 8523800679))) (node (node (lf 2885984291) (lf 139647037456414) (lf 8191075026037589147668) (lf 2885984291)) (node (lf 2089147) (lf 981884780365135900) (lf 882808886426894396) (lf 2089147)) (node (lf 69825364451407) (lf 9150503893848021368884) (lf 69825364451407) (lf 69825364451407)) (node (lf 211114689265784) (lf 1022435873809694758) (lf 211114689265784) (lf 211114689265784))))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 972880880249536572) (lf 1138821)) (node (lf 6641602578041397330052) (lf 981879285692973100) (lf 8191183112428646236180) (lf 6641602578041397330052)) (node (lf 13356277955) (lf 1135019264605519900) (lf 8191345269503022563398) (lf 13356277955)) (node (lf 778329) (lf 9371981916323250487348) (lf 778329) (lf 778329))) (node (node (lf 10403045515) (lf 3178809) (lf 8117261023746805940236) (lf 10403045515)) (node (lf 97318390292645) (lf 1116991672560844852) (lf 846759198686937110) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 918836583665713182) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835916005) (lf 8486529196882861523002) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1220629) (lf 3342697) (lf 6124985643284297842702) (lf 1220629)) (node (lf 12550824099) (lf 981897977524863054) (lf 8117315077937450762272) (lf 12550824099)) (node (lf 14430134467) (lf 7600878308063751618604) (lf 14430134467) (lf 14430134467)) (node (lf 16040911055) (lf 9298194966416557129828) (lf 16040911055) (lf 16040911055))) (node (node (lf 33537319477275) (lf 125351036682245) (lf 8117396132835138928654) (lf 33537319477275)) (node (lf 12416622745) (lf 125351036698652) (lf 8560118003799113007142) (lf 12416622745)) (node (lf 104576584816600607743361050) (lf 8043699246124900122670) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121131065) (lf 1022408385213284378) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 172037) (lf 3375389) (lf 1022439175968505948) (lf 172037)) (node (lf 8486322021408760414342) (lf 1144008872278605868) (lf 8191345242015231868948) (lf 8486322021408760414342)) (node (lf 56630151028807) (lf 1144034160575987740) (lf 56630151028807) (lf 56630151028807)) (node (lf 827491) (lf 8412634131997808754742) (lf 827491) (lf 827491))) (node (node (lf 774698310208405636) (lf 3293509) (lf 6936714439023520940044) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 1035927978779656246) (lf 8560289131788860375062) (lf 8707709976289488486540)) (node (lf 130306960629957) (lf 963883575726948382) (lf 130306960629957) (lf 130306960629957)) (node (lf 811083) (lf 9298122895628379537484) (lf 811083) (lf 811083))) (node (node (lf 84023517546408279848181766) (lf 3187075) (lf 5903651735997144842254) (lf 84023517546408279848181766)) (node (lf 103915996995733) (lf 1144031962022789206) (lf 7969840204539308245024) (lf 103915996995733)) (node (lf 120960373522580) (lf 7600977387255553949740) (lf 120960373522580) (lf 120960373522580)) (node (lf 974947) (lf 1130491476795719692) (lf 974947) (lf 974947))) (node (node (lf 51131384569877) (lf 94566925828126) (lf 8191327224318187470862) (lf 51131384569877)) (node (lf 103916399648923) (lf 1135001672419213340) (lf 8560118009296671146032) (lf 103916399648923)) (node (lf 8389369947) (lf 9298185929530488422446) (lf 8389369947) (lf 8389369947)) (node (lf 1007707) (lf 1022418281220735008) (lf 1007707) (lf 1007707)))) (node (node (node (lf 204807) (lf 3326245) (lf 5903624713299868942348) (lf 204807)) (node (lf 12416524455) (lf 981880385338818606) (lf 6789122477532624715798) (lf 12416524455)) (node (lf 8486466157489704943750) (lf 963864884028997662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132901) (lf 9371972910223507357750) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1187857) (lf 3490127) (lf 8117360102938608271372) (lf 1187857)) (node (lf 131403519221903) (lf 981886982274367546) (lf 7969741122048971030554) (lf 131403519221903)) (node (lf 43435743043599) (lf 1117018059967332382) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056363) (lf 9298122896727891165262) (lf 2056363) (lf 2056363))) (node (node (lf 5972959257) (lf 3342721) (lf 7231844330904412749838) (lf 5972959257)) (node (lf 12416639155) (lf 1117018060839911524) (lf 999887084515360800) (lf 12416639155)) (node (lf 135804250415303) (lf 9150566939844758159404) (lf 135804250415303) (lf 135804250415303)) (node (lf 1728691) (lf 1022408384407977998) (lf 1728691) (lf 1728691))) (node (node (lf 10551960966121102983190) (lf 125353251864606) (lf 693635711844433940) (lf 10551960966121102983190)) (node (lf 12685107373) (lf 918833285130780700) (lf 7969840217733447778360) (lf 12685107373)) (node (lf 6376087631) (lf 7527109350565335220276) (lf 6376087631) (lf 6376087631)) (node (lf 1139548160517701820) (lf 846766896543399972) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1646725) (lf 3522863) (lf 6124994649384040972300) (lf 1646725)) (node (lf 12550791339) (lf 819754097288069172) (lf 7305658333195195957270) (lf 12550791339)) (node (lf 15638012101) (lf 1135002771930857502) (lf 15638012101) (lf 15638012101)) (node (lf 128108608413863) (lf 8412643141396086767674) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879587985) (lf 3514795) (lf 8191237151226128269324) (lf 11879587985)) (node (lf 11879702673) (lf 981896877879017548) (lf 972862187813601306) (lf 11879702673)) (node (lf 1071978770998018190) (lf 8412499018511429255212) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 15906676909) (lf 9150566962934502342742) (lf 15906676909) (lf 15906676909))) (node (node (lf 32437539397643) (lf 98965106622492) (lf 7305658328797149446158) (lf 32437539397643)) (node (lf 1515577) (lf 1135043454465704056) (lf 6936804524210208047140) (lf 1515577)) (node (lf 1777753) (lf 7600878309163263246382) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 1022401787874983958) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476983971) (lf 810742494416699397) (lf 6789140490831622602772) (lf 11476983971)) (node (lf 17114292407) (lf 1135007169977434140) (lf 7969885255928744820796) (lf 17114292407)) (node (lf 52232641437727) (lf 9150512901047276126260) (lf 52232641437727) (lf 52232641437727)) (node (lf 3416479) (lf 846773493613166640) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 1022438074309378108) (lf 1138823)) (node (lf 8412526040113757855876) (lf 1026915281966759980) (lf 8191201126827155750932) (lf 8412526040113757855876)) (node (lf 8338874188302428700867) (lf 1117005965339246620) (lf 8191345279398627213400) (lf 8338874188302428700867)) (node (lf 778273) (lf 7527109351664846848054) (lf 778273) (lf 778273))) (node (node (lf 13624369291) (lf 3309881) (lf 6493974566855176880140) (lf 13624369291)) (node (lf 103915460059277) (lf 1135006071204577332) (lf 8560136009401529499670) (lf 103915460059277)) (node (lf 51132458688525) (lf 1026922976333217822) (lf 51132458688525) (lf 51132458688525)) (node (lf 136904835915945) (lf 9150620990736868098106) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10182836929063844724740) (lf 3457387) (lf 5682272792713718054926) (lf 10182836929063844724740)) (node (lf 31339638579221) (lf 1117005966346223694) (lf 6936768493214165762080) (lf 31339638579221)) (node (lf 14832836819) (lf 9150404810258172526636) (lf 14832836819) (lf 14832836819)) (node (lf 16040927409) (lf 9298276032309361573990) (lf 16040927409) (lf 16040927409))) (node (node (lf 51129237069845) (lf 126452897726492) (lf 8117414147233648443406) (lf 51129237069845)) (node (lf 16711622825) (lf 139646432690204) (lf 7969840207837843128358) (lf 16711622825)) (node (lf 122610379350171) (lf 8412643134799017001006) (lf 122610379350171) (lf 122610379350171)) (node (lf 113643491687329514818043960) (lf 1022420479841370138) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1220741) (lf 3522845) (lf 5903597691702104670220) (lf 1220741)) (node (lf 2751782949) (lf 810743599364210734) (lf 6493947550754970746902) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 1144039658134208540) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876195) (lf 9150512902146787754038) (lf 1876195) (lf 1876195))) (node (node (lf 1171471) (lf 3293511) (lf 8117306059743079727116) (lf 1171471)) (node (lf 26941189349391) (lf 1135007169977434117) (lf 6789122479731647971354) (lf 26941189349391)) (node (lf 1062970472097464516) (lf 1135020364117164062) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1958125) (lf 9150566957436944203852) (lf 1958125) (lf 1958125))) (node (node (lf 7896026202252887867526) (lf 3416479) (lf 6789095451536813932558) (lf 7896026202252887867526)) (node (lf 103915996881045) (lf 1035947767908483077) (lf 7305793446681575456800) (lf 103915996881045)) (node (lf 47834326425623) (lf 9150503889449974857772) (lf 47834326425623) (lf 47834326425623)) (node (lf 811091) (lf 1022418279878557708) (lf 811091) (lf 811091))) (node (node (lf 85837127663780156267462668) (lf 98964972404766) (lf 6051207677487115059220) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 837765192095219740) (lf 8191201142220318539824) (lf 1548349)) (node (lf 68725718605853) (lf 9371981913024715604014) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056411) (lf 1022424878290599968) (lf 2056411) (lf 2056411)))) (node (node (node (lf 598033) (lf 3260711) (lf 6789068428839538032652) (lf 598033)) (node (lf 15637749925) (lf 1035923580733145134) (lf 720658409120333846) (lf 15637749925)) (node (lf 5973286983) (lf 1116987273641295902) (lf 5973286983) (lf 5973286983)) (node (lf 8707908163813707907236) (lf 9298276005921082507318) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5435957263) (lf 3473751) (lf 828739302619283468) (lf 5435957263)) (node (lf 1450033) (lf 1026922978682372154) (lf 7969786158045244817434) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 1135033558256893982) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501029) (lf 9298140911126400680014) (lf 8389501029) (lf 8389501029))) (node (node (lf 12416393367) (lf 138547525812229) (lf 8117288046444081840142) (lf 12416393367)) (node (lf 16577405111) (lf 1135032459483644004) (lf 8560280130087163756576) (lf 16577405111)) (node (lf 122609976631447) (lf 9371981911925203976236) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121131061) (lf 1130506870092955662) (lf 8121131061) (lf 8121131061))) (node (node (lf 1318945) (lf 136348502523934) (lf 6051252713483388846100) (lf 1318945)) (node (lf 139100906021037) (lf 1035926877187244060) (lf 891813886658396216) (lf 139100906021037)) (node (lf 8523604055) (lf 8412553066105004310580) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529118) (lf 137999715794980) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1384601) (lf 3260721) (lf 675616915288408076) (lf 1384601)) (node (lf 6862972516324592599178) (lf 918833285130780677) (lf 6936768487716607623190) (lf 6862972516324592599178)) (node (lf 6107537483) (lf 918833285130780702) (lf 6107537483) (lf 6107537483)) (node (lf 9076870068535266394278) (lf 9371873833230728282170) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812111379) (lf 3457381) (lf 8191246158425383026700) (lf 1812111379)) (node (lf 1450129) (lf 1026932871938015239) (lf 8191345245313766752282) (lf 1450129)) (node (lf 5436465225) (lf 9371729710346070769708) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 9298276023513268551766) (lf 1957999) (lf 1957999))) (node (node (lf 85232590831888008332066826) (lf 102258473926661) (lf 6936768483318561112078) (lf 85232590831888008332066826)) (node (lf 11511025036863824265240) (lf 1144052852273938437) (lf 846766895268331556) (lf 11511025036863824265240)) (node (lf 12691900403601495359512) (lf 9297978763947629002798) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130775) (lf 1022408384944848918) (lf 16712130775) (lf 16712130775))) (node (node (lf 1351717) (lf 819749699241558060) (lf 8117306064141126238228) (lf 1351717)) (node (lf 1548473) (lf 963872580610506780) (lf 999902477678149692) (lf 1548473)) (node (lf 140202699612375) (lf 9371909858729212428340) (lf 140202699612375) (lf 140202699612375)) (node (lf 3383707) (lf 846777891659677752) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 882808887701962812) (lf 155653)) (node (lf 88253503491431971867082756) (lf 918828890909671468) (lf 792714903646765076) (lf 88253503491431971867082756)) (node (lf 1450145) (lf 1135009369000722460) (lf 891820483728162884) (lf 1450145)) (node (lf 139652943790294) (lf 9371927873127721943092) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 1006739467) (lf 3473717) (lf 6051225687487578062860) (lf 1006739467)) (node (lf 33538393350157) (lf 981883680853491717) (lf 8560081966206000955414) (lf 33538393350157)) (node (lf 14698520779) (lf 837769590141796382) (lf 14698520779) (lf 14698520779)) (node (lf 66527500755045) (lf 9298122885732774887482) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161191059) (lf 3424615) (lf 8191327223218675843084) (lf 14161191059)) (node (lf 12282405043) (lf 1135019265209892940) (lf 7231862355198526914592) (lf 12282405043)) (node (lf 6107586627) (lf 7896017206044386557996) (lf 6107586627) (lf 6107586627)) (node (lf 8523735087) (lf 9371972930014716657754) (lf 8523735087) (lf 8523735087))) (node (node (lf 119857170497674) (lf 113258623778844) (lf 8117360104038119899150) (lf 119857170497674)) (node (lf 136901614297269) (lf 98959536406556) (lf 6936768496512700645414) (lf 136901614297269)) (node (lf 16711885001) (lf 8412553062806469427246) (lf 16711885001) (lf 16711885001)) (node (lf 16577781975) (lf 124804636737558) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597579) (lf 3326229) (lf 124807723745348) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1035922481355735084) (lf 891794095449096212) (lf 88858040197222780681601030)) (node (lf 11953940559313576148996) (lf 1035945568885194780) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6241787937) (lf 8486340043499488362550) (lf 6241787937) (lf 6241787937))) (node (node (lf 81000833945388945089052676) (lf 3506491) (lf 7969714092754625363980) (lf 81000833945388945089052676)) (node (lf 103915460010125) (lf 837769595174993974) (lf 8117459187627968741398) (lf 103915460010125)) (node (lf 100344827939109294114947140) (lf 927853678659469342) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16712016041) (lf 9372080998813587701818) (lf 16712016041) (lf 16712016041))) (node (node (lf 1237015) (lf 3359091) (lf 6936651389728249266190) (lf 1237015)) (node (lf 93089501971846011145191444) (lf 1144027564110495822) (lf 8560081971703559094304) (lf 93089501971846011145191444)) (node (lf 14832836805) (lf 7896044227642150830124) (lf 14832836805) (lf 14832836805)) (node (lf 15973843120) (lf 1022395190134030348) (lf 15973843120) (lf 15973843120))) (node (node (lf 33537319477269) (lf 138546786828295) (lf 8191237152325639897102) (lf 33537319477269)) (node (lf 11585104750433446281242) (lf 918828887084204060) (lf 999890383050244134) (lf 11585104750433446281242)) (node (lf 9224371956933029675210) (lf 9150548926545760272430) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905708339384) (lf 1130524463084568602) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 188423) (lf 3522847) (lf 6936615359831718608908) (lf 188423)) (node (lf 3825541157) (lf 837765197128482862) (lf 693636811356061718) (lf 3825541157)) (node (lf 127007486173379) (lf 1144050653250650140) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731139018789) (lf 9150548930943806783542) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81605370723237347941498886) (lf 3457357) (lf 8117315066942334484492) (lf 81605370723237347941498886)) (node (lf 11142328842871013425166) (lf 918836583665713157) (lf 7969714100451206758426) (lf 11142328842871013425166)) (node (lf 1062970472097415308) (lf 1144031961552699422) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1958115) (lf 9298194953222417596492) (lf 1958115) (lf 1958115))) (node (node (lf 2214797335) (lf 3359103) (lf 8117261024846317568014) (lf 2214797335)) (node (lf 846777897163456660) (lf 1135026961791287386) (lf 8560172043696106668064) (lf 846777897163456660)) (node (lf 103367511432038389123694614) (lf 8486430109994477797420) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023651) (lf 1130524462145044492) (lf 2023651) (lf 2023651))) (node (node (lf 18144022421519) (lf 102263641554974) (lf 8191029990041315360788) (lf 18144022421519)) (node (lf 68723570860077) (lf 1026916379263352860) (lf 8117459201921619902512) (lf 68723570860077)) (node (lf 14832853197) (lf 7527091336166825705524) (lf 14832853197) (lf 14832853197)) (node (lf 8389500989) (lf 1130524463487221792) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1187975) (lf 3457325) (lf 7969660049559096819724) (lf 1187975)) (node (lf 3154485291) (lf 1135002772535476270) (lf 6125057705276382412822) (lf 3154485291)) (node (lf 5973352521) (lf 918829986595848222) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798918) (lf 8043699252721969889338) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436088337) (lf 3391835) (lf 7305757406889440149516) (lf 5436088337)) (node (lf 1369121227708629008) (lf 1135009369605242938) (lf 8117396139432208695322) (lf 1369121227708629008)) (node (lf 122609439662223) (lf 6641611587432091074604) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315497005) (lf 9150621001731984375886) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416458905) (lf 94566925828124) (lf 6936714440123032567822) (lf 12416458905)) (node (lf 12282388631) (lf 1117019160485757030) (lf 6789194542823244169252) (lf 12282388631)) (node (lf 135804116066455) (lf 8043591159733843034158) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 1022407285298987028) (lf 8523817079) (lf 8523817079))) (node (node (lf 10625473221738958618640) (lf 139646432690181) (lf 720657309608706068) (lf 10625473221738958618640)) (node (lf 1135011022429913260) (lf 918834384642424860) (lf 8191327247407931654200) (lf 1135011022429913260)) (node (lf 52232909938767) (lf 7896125296833490157620) (lf 52232909938767) (lf 52232909938767)) (node (lf 1040509) (lf 1022420480646676518) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 286731) (lf 3260685) (lf 103360737443900) (lf 286731)) (node (lf 99517413531813) (lf 963864887183458348) (lf 828743700665794580) (lf 99517413531813)) (node (lf 103366442483872) (lf 1026932871938015260) (lf 8191345268403510935620) (lf 103366442483872)) (node (lf 6376104017) (lf 9371972909123995729972) (lf 6376104017) (lf 6376104017))) (node (node (lf 10403029131) (lf 3473719) (lf 6936669403027247153164) (lf 10403029131)) (node (lf 90673421238059478307651596) (lf 1026919680013271092) (lf 8117396137233185439766) (lf 90673421238059478307651596)) (node (lf 13893197963) (lf 1116992771199516702) (lf 13893197963) (lf 13893197963)) (node (lf 13282196222757367775272) (lf 9150566947541339553850) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 12013756563) (lf 3178857) (lf 5534689832924518449166) (lf 12013756563)) (node (lf 12550856883) (lf 1144026464598868044) (lf 8191093047033168429088) (lf 12550856883)) (node (lf 1728707) (lf 9297969755648862617644) (lf 1728707) (lf 1728707)) (node (lf 1958095) (lf 9298276025712291807322) (lf 1958095) (lf 1958095))) (node (node (lf 981886983751221386) (lf 119852807454725) (lf 7305739393590442262542) (lf 981886983751221386)) (node (lf 136901614297257) (lf 113254932398108) (lf 6936804525309719674918) (lf 136901614297257)) (node (lf 104576584825608357357961290) (lf 9371783754641110941742) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2039929) (lf 1022405086678351898) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7158066364012550996100) (lf 3277079) (lf 124809468690512) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 1135001673023848492) (lf 990873288056635412) (lf 127005875364007)) (node (lf 15369609413) (lf 1026940568519524380) (lf 15369609413) (lf 15369609413)) (node (lf 729121) (lf 7600977392753112088630) (lf 729121) (lf 729121))) (node (node (lf 112709673787531) (lf 3178821) (lf 6125057699778824273932) (lf 112709673787531)) (node (lf 6936768500368374268044) (lf 1026920779524898870) (lf 8117540252421261557782) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 1117004865827602462) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 892971) (lf 8043744298613848326220) (lf 892971) (lf 892971))) (node (node (lf 84022336846697872777953286) (lf 3252619) (lf 7969669057857863204878) (lf 84022336846697872777953286)) (node (lf 103916265447603) (lf 1135024762768031830) (lf 8117396142730743578656) (lf 103916265447603)) (node (lf 120960776290500) (lf 9150422824656682041388) (lf 120960776290500) (lf 120960776290500)) (node (lf 958563) (lf 1022401787203895308) (lf 958563) (lf 958563))) (node (node (lf 51131384602653) (lf 139646432673799) (lf 8560181040999756775438) (lf 51131384602653)) (node (lf 12685107379) (lf 1026915279751708700) (lf 7305739412282139934768) (lf 12685107379)) (node (lf 9224371956382669815962) (lf 9298140893534214635566) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 1022407286104293408) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1237127) (lf 3227941) (lf 8117206980551277395980) (lf 1237127)) (node (lf 7046897705) (lf 963865986695086126) (lf 6051252714582900473878) (lf 7046897705)) (node (lf 8486430125394151096454) (lf 837764092583575582) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598382910851810972958756) (lf 9298140897932261146678) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 7600842263877932630150) (lf 3408207) (lf 7305703363693911605260) (lf 7600842263877932630150)) (node (lf 11879702695) (lf 963872580610506757) (lf 6789140494130157486106) (lf 11879702695)) (node (lf 61028331806791) (lf 1135026961187029022) (lf 61028331806791) (lf 61028331806791)) (node (lf 1859787) (lf 8043744299713359953998) (lf 1859787) (lf 1859787))) (node (node (lf 3825410069) (lf 3473791) (lf 6493974567954688507918) (lf 3825410069)) (node (lf 11437512781245968695318) (lf 1035953265466703877) (lf 8560181050895361425440) (lf 11437512781245968695318)) (node (lf 122610110881991) (lf 9298122878036193493036) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 1130488178395004942) (lf 2056371) (lf 2056371))) (node (node (lf 52228882915351) (lf 117656804573214) (lf 6789095454835348815892) (lf 52228882915351)) (node (lf 68723570810909) (lf 1144009971319816220) (lf 7231970454783723536440) (lf 68723570810909)) (node (lf 138553297944780) (lf 9150404814656219037748) (lf 138553297944780) (lf 138553297944780)) (node (lf 139105000063196) (lf 747687706351681572) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1187973) (lf 3440943) (lf 5682272791614206427148) (lf 1187973)) (node (lf 11611234467) (lf 1144009971924451374) (lf 8191093041535610290198) (lf 11611234467)) (node (lf 14564270279) (lf 1026916379263352862) (lf 14564270279) (lf 14564270279)) (node (lf 131407277777063) (lf 9298077849736501100602) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879456911) (lf 3539291) (lf 8191201122429109239820) (lf 11879456911)) (node (lf 11879702697) (lf 1144016568994218042) (lf 8191201130125690634266) (lf 11879702697)) (node (lf 999912930287337614) (lf 7600842279266732589100) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1941677) (lf 9372062995410194464846) (lf 1941677) (lf 1941677))) (node (node (lf 1269787) (lf 98959536390149) (lf 6494001589552452780046) (lf 1269787)) (node (lf 16577388695) (lf 1144040757645852677) (lf 792723699739787300) (lf 16577388695)) (node (lf 9076770979996205891734) (lf 9371756733043346669614) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 1022420479438716948) (lf 8523800663) (lf 8523800663))) (node (node (lf 11208532131) (lf 783720896249823237) (lf 8560009907512451268628) (lf 11208532131)) (node (lf 1499311) (lf 1026920777309929500) (lf 7969876248729490063420) (lf 1499311)) (node (lf 52232909873183) (lf 9371864822732938641460) (lf 52232909873183) (lf 52232909873183)) (node (lf 3162371) (lf 1022438072832983078) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3244303) (lf 1022435875286089788) (lf 1204357)) (node (lf 8412490009117514285188) (lf 981879282806915079) (lf 846758099175309332) (lf 8412490009117514285188)) (node (lf 13624713411) (lf 1144026463994478620) (lf 990910671452045392) (lf 13624713411)) (node (lf 6376071201) (lf 9298276004821570879540) (lf 6376071201) (lf 6376071201))) (node (node (lf 11476787339) (lf 3211577) (lf 8191048000041778364428) (lf 11476787339)) (node (lf 97318390292621) (lf 1116991672695062580) (lf 7969840199041750106134) (lf 97318390292621)) (node (lf 1679437) (lf 927843783054671902) (lf 1679437) (lf 1679437)) (node (lf 16712016103) (lf 9150611983537613340730) (lf 16712016103) (lf 16712016103))) (node (node (lf 29139004465171) (lf 3359083) (lf 6936642382528994508814) (lf 29139004465171)) (node (lf 12550824083) (lf 1026933973664432206) (lf 8191102054232423186464) (lf 12550824083)) (node (lf 14430134419) (lf 7896026213243641315372) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 9371981942711529554020) (lf 16040911023) (lf 16040911023))) (node (node (lf 51129505521691) (lf 125353251864604) (lf 8191183109130111352846) (lf 51129505521691)) (node (lf 16711622837) (lf 126450682544156) (lf 7231970444888118886438) (lf 16711622837)) (node (lf 104576584825607806998102042) (lf 8412634127599762243630) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121032761) (lf 1022413882771505178) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 303109) (lf 3440925) (lf 1130525567025397852) (lf 303109)) (node (lf 8486322024707362447494) (lf 1144008871808172039) (lf 8560280123490093989908) (lf 8486322024707362447494)) (node (lf 56630687948871) (lf 1035953265466703900) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 9298077847537477845046) (lf 843875) (lf 843875))) (node (node (lf 918813498284261508) (lf 3342661) (lf 7231862344203410636812) (lf 918813498284261508)) (node (lf 8707709974640019669132) (lf 1035927978913873974) (lf 6051252716781923729434) (lf 8707709974640019669132)) (node (lf 121509793800333) (lf 981897974504865822) (lf 121509793800333) (lf 121509793800333)) (node (lf 811051) (lf 9371909871923351961676) (lf 811051) (lf 811051))) (node (node (lf 118209782145171) (lf 3219847) (lf 6051225688587089690638) (lf 118209782145171)) (node (lf 99517816152213) (lf 1144031962157006934) (lf 8117414157129253093408) (lf 99517816152213)) (node (lf 120960776175764) (lf 7896125292435443646508) (lf 120960776175764) (lf 120960776175764)) (node (lf 974931) (lf 1022407284762116108) (lf 974931) (lf 974931))) (node (node (lf 51131384569869) (lf 94567060045854) (lf 8191345238716696985614) (lf 51131384569869)) (node (lf 12550824091) (lf 1144008871808172060) (lf 7305757426680649449520) (lf 12550824091)) (node (lf 6241869853) (lf 9371972905825460846638) (lf 6241869853) (lf 6241869853)) (node (lf 1007675) (lf 846764697520144416) (lf 1007675) (lf 1007675)))) (node (node (node (lf 204805) (lf 3162407) (lf 6051198665889813790732) (lf 204805)) (node (lf 15637749927) (lf 1026916381478387758) (lf 6936696430122569564182) (lf 15637749927)) (node (lf 1646665) (lf 981879282806915102) (lf 1646665) (lf 1646665)) (node (lf 128108474179749) (lf 9150620988537844842550) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1140973581) (lf 3244369) (lf 8191147079233580695564) (lf 1140973581)) (node (lf 11745419407) (lf 981886982408585274) (lf 8191102050933888303130) (lf 11745419407)) (node (lf 52232104501263) (lf 1135032458745249822) (lf 52232104501263) (lf 52232104501263)) (node (lf 1663147) (lf 9371909873022863589454) (lf 1663147) (lf 1663147))) (node (node (lf 5973155865) (lf 9059926021) (lf 7305631307199385174030) (lf 5973155865)) (node (lf 101717107957911) (lf 1117018060974129252) (lf 8117540257918819696672) (lf 101717107957911)) (node (lf 119311441649815) (lf 8486529189186280128556) (lf 119311441649815) (lf 119311441649815)) (node (lf 1126035161941164210) (lf 1022418280012775438) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10551960966121102983182) (lf 125353386082334) (lf 7969687075554907602964) (lf 10551960966121102983182)) (node (lf 16980091067) (lf 927840484519739420) (lf 8117414170323392626744) (lf 16980091067)) (node (lf 8523604059) (lf 7600896326860307644468) (lf 8523604059) (lf 8523604059)) (node (lf 1139548160517701820) (lf 1022420480512458788) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1253521) (lf 3178801) (lf 6493929530858903093260) (lf 1253521)) (node (lf 11745452171) (lf 837768490630152197) (lf 747680006884605974) (lf 11745452171)) (node (lf 15638143177) (lf 1144009971319816222) (lf 15638143177) (lf 15638143177)) (node (lf 131407143297191) (lf 8486430117691059191866) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 792721505079378060) (lf 3375461) (lf 891789697402585100) (lf 792721505079378060)) (node (lf 1450157) (lf 981896874993221639) (lf 990876586591518746) (lf 1450157)) (node (lf 8781650092016033906830) (lf 8486285994806401679404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980484301) (lf 9298140915524447191126) (lf 16980484301) (lf 16980484301))) (node (node (lf 50029725442059) (lf 100059182235653) (lf 747675608838094862) (lf 50029725442059)) (node (lf 31339772813353) (lf 1135043454599921784) (lf 828752496758816804) (lf 31339772813353)) (node (lf 8120901719) (lf 8043600166933097791534) (lf 8120901719) (lf 8120901719)) (node (lf 7986667575) (lf 1130488178931875862) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013854883) (lf 810742499852582956) (lf 6936714443421567451156) (lf 12013854883)) (node (lf 17114292399) (lf 1144014369366392860) (lf 8191246184813662093372) (lf 17114292399)) (node (lf 69825364418591) (lf 9298086853637220974644) (lf 69825364418591) (lf 69825364418591)) (node (lf 3482023) (lf 1022420481317765168) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1130524465366270012) (lf 1204359)) (node (lf 1368103) (lf 1026915279751708679) (lf 8560136008302017871892) (lf 1368103)) (node (lf 1613893) (lf 1135020364117164060) (lf 8560289170271767347292) (lf 1613893)) (node (lf 6241853521) (lf 7600896327959819272246) (lf 6241853521) (lf 6241853521))) (node (node (lf 7453250302387237781643) (lf 3359035) (lf 6789122472035066576908) (lf 7453250302387237781643)) (node (lf 103915728511141) (lf 1144013269854748677) (lf 7305793441184017317910) (lf 103915728511141)) (node (lf 51132727140421) (lf 1035930175722176542) (lf 51132727140421) (lf 51132727140421)) (node (lf 16712016101) (lf 9298194943326812946490) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268876947) (lf 3506539) (lf 5903633721598635327502) (lf 10268876947)) (node (lf 33538930286629) (lf 1135020364117164037) (lf 792721500716531744) (lf 33538930286629)) (node (lf 14564352197) (lf 9297978762848117375020) (lf 14564352197) (lf 14564352197)) (node (lf 15906709681) (lf 9372063008604333998182) (lf 15906709681) (lf 15906709681))) (node (node (lf 33537051025421) (lf 136348368306204) (lf 8191201123528620867598) (lf 33537051025421)) (node (lf 16711622809) (lf 783720896249823260) (lf 8117414160427787976742) (lf 16711622809)) (node (lf 121510733439131) (lf 9298086850338686091310) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775456473) (lf 1130506870898262042) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1351813) (lf 3408159) (lf 6051171644292049518604) (lf 1351813)) (node (lf 3288670247) (lf 819750793317302277) (lf 6789095455934860443670) (lf 3288670247)) (node (lf 98531217821735768159698950) (lf 1117019159478976540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892579) (lf 9298086854736732602422) (lf 1892579) (lf 1892579))) (node (node (lf 25840603766799) (lf 3342663) (lf 8191093036038052151308) (lf 25840603766799)) (node (lf 26941189316623) (lf 1135007170581987382) (lf 6936696432321592819738) (lf 26941189316623)) (node (lf 990904631520952460) (lf 1144027563506122782) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1941731) (lf 9298140910026889052236) (lf 1941731) (lf 1941731))) (node (node (lf 963870386017198214) (lf 3441021) (lf 6936669404126758780942) (lf 963870386017198214)) (node (lf 846777897163571364) (lf 1035947770123173978) (lf 882793493264105504) (lf 846777897163571364)) (node (lf 52232641372183) (lf 9371864818334892130348) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 846753702403866636) (lf 811059) (lf 811059))) (node (node (lf 85837127663781805736230924) (lf 98965106622494) (lf 6789077440436839301140) (lf 85837127663781805736230924)) (node (lf 33539064504365) (lf 918829986595848220) (lf 7305793455477668479024) (lf 33539064504365)) (node (lf 8389369933) (lf 9298276001523035996206) (lf 8389369933) (lf 8389369933)) (node (lf 2056379) (lf 124805307826208) (lf 2056379) (lf 2056379)))) (node (node (node (lf 335897) (lf 3309863) (lf 6936642381429482881036) (lf 335897)) (node (lf 12416589993) (lf 1035923580867362862) (lf 7969714098252183502870) (lf 12416589993)) (node (lf 7047028807) (lf 1135001672419213342) (lf 7047028807) (lf 7047028807)) (node (lf 1044961022799544484) (lf 9372062982216054931510) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 2214731789) (lf 3490135) (lf 7969822179145682452492) (lf 2214731789)) (node (lf 26941189365777) (lf 1035930177802911802) (lf 8117360110635189665818) (lf 26941189365777)) (node (lf 100949364644899552838074382) (lf 1144040757645852702) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693645) (lf 9371927887421373104206) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563877015) (lf 138547391594503) (lf 8191075022739054264334) (lf 14563877015)) (node (lf 101717107859607) (lf 1144039658134208517) (lf 6494001601647080685604) (lf 101717107859607)) (node (lf 118211661586583) (lf 9298276000423524368428) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566565) (lf 137998239399950) (lf 8389566565) (lf 8389566565))) (node (node (lf 18144022470681) (lf 138546786844677) (lf 6125039689778361270292) (lf 18144022470681)) (node (lf 12685058221) (lf 1116991671687872540) (lf 7969885253729721565240) (lf 12685058221)) (node (lf 6376054815) (lf 9150422829054728552500) (lf 6376054815) (lf 6376054815)) (node (lf 17114783967) (lf 1022439172210409508) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1646745) (lf 3309873) (lf 7969669056758351577100) (lf 1646745)) (node (lf 1417261) (lf 918833288956182580) (lf 7305703369191469744150) (lf 1417261)) (node (lf 6107553867) (lf 963869282075574302) (lf 6107553867) (lf 6107553867)) (node (lf 8781695141208057757862) (lf 8043744288718243676218) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812127763) (lf 3506533) (lf 972854491232206860) (lf 1812127763)) (node (lf 1466419) (lf 1035940071326973957) (lf 6125057710773940551712) (lf 1466419)) (node (lf 5436448841) (lf 6715425585324827770924) (lf 5436448841) (lf 5436448841)) (node (lf 8523735143) (lf 9372062999808240975958) (lf 8523735143) (lf 8523735143))) (node (node (lf 85232590957989897410068490) (lf 102263507337244) (lf 7231916388498450808846) (lf 85232590957989897410068490)) (node (lf 11511308765289750364200) (lf 1144052852743716988) (lf 8117414159328276348964) (lf 11511308765289750364200)) (node (lf 14564384969) (lf 7527109347266800336942) (lf 14564384969) (lf 14564384969)) (node (lf 16712130743) (lf 828744801452490774) (lf 16712130743) (lf 16712130743))) (node (node (lf 29140078338083) (lf 837764092583575557) (lf 6789149498030877360148) (lf 29140078338083)) (node (lf 1548465) (lf 981886979388424220) (lf 8117540273311982485564) (lf 1548465)) (node (lf 140202699612367) (lf 8412697181293080428596) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178761) (lf 1022420481854636088) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90119) (lf 3326217) (lf 891816086956720188) (lf 90119)) (node (lf 88255274414891845003001860) (lf 918828887084204039) (lf 8117360107336654782484) (lf 88255274414891845003001860)) (node (lf 12685090993) (lf 1144016568389681180) (lf 7969885260326791331908) (lf 12685090993)) (node (lf 139652943790286) (lf 8486529193584326639668) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 1812045835) (lf 3522869) (lf 6125012663782550487052) (lf 1812045835)) (node (lf 33538124849165) (lf 981883683739484212) (lf 6936804516513626652694) (lf 33538124849165)) (node (lf 13758980235) (lf 918834384642424862) (lf 13758980235) (lf 13758980235)) (node (lf 57731273498697) (lf 9371909862027747311674) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403111059) (lf 3457383) (lf 8560262104693537964044) (lf 10403111059)) (node (lf 12550840499) (lf 1135019265344110668) (lf 738678305187987488) (lf 12550840499)) (node (lf 6107586579) (lf 8043591158634331406380) (lf 6107586579) (lf 6107586579)) (node (lf 7449731119) (lf 9150621008329054142554) (lf 7449731119) (lf 7449731119))) (node (node (lf 119859250946194) (lf 113258757996572) (lf 8191147080333092323342) (lf 119859250946194)) (node (lf 12416639145) (lf 100059182252060) (lf 7305703377987562766374) (lf 12416639145)) (node (lf 16711884953) (lf 8486340039101441851438) (lf 16711884953) (lf 16711884953)) (node (lf 16577781943) (lf 137998776270870) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335443) (lf 3162391) (lf 124809065988176) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1116987274514333740) (lf 8117459186528457113620) (lf 88859811084653856798556166)) (node (lf 13758931139) (lf 1117010363385823260) (lf 13758931139) (lf 13758931139)) (node (lf 761889) (lf 9150422830154240180278) (lf 761889) (lf 761889))) (node (node (lf 81000834017446539126980612) (lf 3522875) (lf 8117288045344570212364) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 837769595309211702) (lf 8191246163922941165590) (lf 130304812884133)) (node (lf 100344237589254090412032012) (lf 963882476215304222) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150634525732254580904) (lf 7896134317226884448332) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 30238650343447) (lf 3391859) (lf 7231799294908138962958) (lf 30238650343447)) (node (lf 93091568025198314593337380) (lf 981902372551442437) (lf 6936804522011184791584) (lf 93091568025198314593337380)) (node (lf 14832836757) (lf 8043618180232095678508) (lf 14832836757) (lf 14832836757)) (node (lf 15973810352) (lf 1022398488668962828) (lf 15973810352) (lf 15973810352))) (node (node (lf 51129505521685) (lf 138547525812252) (lf 8560172033800502018062) (lf 51129505521685)) (node (lf 11585104750433446215706) (lf 927836086473162780) (lf 8191327237512327004198) (lf 11585104750433446215706)) (node (lf 9224371956933029675162) (lf 9298122879135705120814) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905708208312) (lf 1022439171539320858) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 319495) (lf 3211553) (lf 7305550241306580729868) (lf 319495)) (node (lf 7046766629) (lf 837765197262700590) (lf 7969687076654419230742) (lf 7046766629)) (node (lf 127008023044291) (lf 1144052852273938460) (lf 127008023044291) (lf 127008023044291)) (node (lf 64328208785445) (lf 9298122883533751631926) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 113811198713999) (lf 3490125) (lf 6789194529629104635916) (lf 113811198713999)) (node (lf 11142328842320922066958) (lf 918836587491065914) (lf 8117288053041151606810) (lf 11142328842320922066958)) (node (lf 1695823) (lf 1026940568519524382) (lf 1695823) (lf 1695823)) (node (lf 2056431) (lf 9298276018015710412876) (lf 2056431) (lf 2056431))) (node (node (lf 3825410071) (lf 3383707) (lf 8191048001141289992206) (lf 3825410071)) (node (lf 1499191) (lf 1135026961925505114) (lf 891800692518862880) (lf 1499191)) (node (lf 122610110882003) (lf 9298086849239174463532) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023635) (lf 1130525561656688652) (lf 2023635) (lf 2023635))) (node (node (lf 52229017165847) (lf 112155286552581) (lf 5903651739295679725588) (lf 52229017165847)) (node (lf 68723570860061) (lf 1035923578652311580) (lf 8560181059691454447664) (lf 68723570860061)) (node (lf 16980353243) (lf 7896026217641687826484) (lf 16980353243) (lf 16980353243)) (node (lf 8389369917) (lf 1022439171941974048) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1253511) (lf 3506477) (lf 8117234002149041668108) (lf 1253511)) (node (lf 3959791659) (lf 1135002771930857479) (lf 6493992586751244533782) (lf 3959791659)) (node (lf 7047094345) (lf 927837185984806942) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798886) (lf 8412634134196832010298) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436219409) (lf 3440987) (lf 846753701128798220) (lf 5436219409)) (node (lf 11879702701) (lf 1135009369739460666) (lf 846761397710192666) (lf 11879702701)) (node (lf 131405532684431) (lf 6715398563727063498796) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941733) (lf 9298194954321929224270) (lf 1941733) (lf 1941733))) (node (node (lf 14563942553) (lf 94560953008135) (lf 7305649321597894688782) (lf 14563942553)) (node (lf 100617327796375) (lf 1135033558256893957) (lf 6936768495413189017636) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 8486313017503677579310) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 1022408384810631188) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805772432) (lf 139646903238686) (lf 7969714097152671875092) (lf 10805772432)) (node (lf 1532087) (lf 927841584031383580) (lf 8191345261806441168952) (lf 1532087)) (node (lf 69825364451415) (lf 8043699249423435006004) (lf 69825364451415) (lf 69825364451415)) (node (lf 1040505) (lf 1130506871703568422) (lf 1040505) (lf 1040505))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 124807186874428) (lf 286739)) (node (lf 125905692598437) (lf 963864887317676076) (lf 7969822183543728963604) (lf 125905692598437)) (node (lf 4765294659) (lf 1035940071326973980) (lf 990900775847329862) (lf 4765294659)) (node (lf 778333) (lf 9150620987438333214772) (lf 778333) (lf 778333))) (node (node (lf 11476770955) (lf 3506487) (lf 693631313797922828) (lf 11476770955)) (node (lf 90673421238057828838834188) (lf 1035926877187244037) (lf 8191183113528157863958) (lf 90673421238057828838834188)) (node (lf 14698504387) (lf 1135007169977434142) (lf 14698504387) (lf 14698504387)) (node (lf 13282196222757233557544) (lf 9298140900131284402234) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 14161240211) (lf 3211625) (lf 5682263785514463297550) (lf 14161240211)) (node (lf 12282388643) (lf 963883579015348302) (lf 6789149504627947126816) (lf 12282388643)) (node (lf 1728659) (lf 9371756731943835041836) (lf 1728659) (lf 1728659)) (node (lf 1958063) (lf 9372063002007264231514) (lf 1958063) (lf 1958063))) (node (node (lf 18143888236565) (lf 119855693643804) (lf 828740402130911246) (lf 18143888236565)) (node (lf 136901614297241) (lf 117653515780124) (lf 7305739406784581795878) (lf 136901614297241)) (node (lf 104576584825608357357961242) (lf 7600977388355065577518) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147449) (lf 1130491477735243802) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 1089541) (lf 3162395) (lf 138003608223824) (lf 1089541)) (node (lf 6715398561535624495238) (lf 1135001673158066220) (lf 999880487445594132) (lf 6715398561535624495238)) (node (lf 8412634141899923931268) (lf 1117012562409111580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 663585) (lf 7896125297933001785398) (lf 663585) (lf 663585))) (node (node (lf 112711552835723) (lf 3195205) (lf 6493992581253686394892) (lf 112711552835723)) (node (lf 8707709976289488486564) (lf 1026920779659116598) (lf 8191327228716233981974) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 1135019264605519902) (lf 112713566560397) (lf 112713566560397)) (node (lf 909387) (lf 8412679180088710447180) (lf 909387) (lf 909387))) (node (node (lf 84023517438318590189256710) (lf 3424633) (lf 8117243010447808053262) (lf 84023517438318590189256710)) (node (lf 101716973740197) (lf 1135024762163740679) (lf 8191183119025716002848) (lf 101716973740197)) (node (lf 120960776290452) (lf 9297996777246626889772) (lf 120960776290452) (lf 120960776290452)) (node (lf 958547) (lf 1130488178260787212) (lf 958547) (lf 958547))) (node (node (lf 33537050976269) (lf 139647037456412) (lf 990869989521752078) (lf 33537050976269)) (node (lf 12685107371) (lf 1035922479140667420) (lf 828759093828583472) (lf 12685107371)) (node (lf 1810525) (lf 9371927869829187059758) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 1022408385615937568) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1368199) (lf 3260709) (lf 8190993956846249820172) (lf 1368199)) (node (lf 11342766245) (lf 963865986829303854) (lf 6125039690877872898070) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 918828887084204062) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 9150611981338590085174) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 927837190414786694) (lf 3440975) (lf 792710505600253964) (lf 927837190414786694)) (node (lf 97318524477583) (lf 963872583899070522) (lf 6936714446720102334490) (lf 97318524477583)) (node (lf 44535523106831) (lf 1144034160575987742) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859755) (lf 8412679181188222074958) (lf 1859755) (lf 1859755))) (node (node (lf 5972893717) (lf 3506559) (lf 6789122473134578204686) (lf 5972893717)) (node (lf 11437512781245968597014) (lf 1035953267547095140) (lf 972865486348484640) (lf 11437512781245968597014)) (node (lf 135804653084887) (lf 8412697176895033917484) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 1130491476929937422) (lf 1859795) (lf 1859795))) (node (node (lf 52228882915343) (lf 119855693643806) (lf 6936669407425293664276) (lf 52228882915343)) (node (lf 68723570745373) (lf 819754091852234780) (lf 7305757431078695960632) (lf 68723570745373)) (node (lf 1826911) (lf 9297978767246163886132) (lf 1826911) (lf 1826911)) (node (lf 139105000063164) (lf 1022413883442593828) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1253509) (lf 3457327) (lf 5903633720499123699724) (lf 1253509)) (node (lf 12550774955) (lf 819754091852234757) (lf 6936723451720333836310) (lf 12550774955)) (node (lf 15638012103) (lf 1035923578652311582) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288199) (lf 9371864826031473524794) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 10805715085) (lf 3318163) (lf 8560136003903971360780) (lf 10805715085)) (node (lf 11879702673) (lf 927853682350473292) (lf 8117450182627737239578) (lf 11879702673)) (node (lf 1071970524325265550) (lf 7895990184446622285868) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980484325) (lf 9372081009808703979598) (lf 16980484325) (lf 16980484325))) (node (node (lf 32437673631771) (lf 98964972404764) (lf 6789149494732342476814) (lf 32437673631771)) (node (lf 135801968320663) (lf 1144040758115811430) (lf 8117360116132747804708) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 6863008546213539004462) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800631) (lf 1130506870495608852) (lf 8523800631) (lf 8523800631))) (node (node (lf 11476967587) (lf 783720902088310828) (lf 6125057704176870785044) (lf 11476967587)) (node (lf 2089143) (lf 1035927976698888220) (lf 8191237177614407335996) (lf 2089143)) (node (lf 69825364451359) (lf 7896134304032744914996) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195139) (lf 1044959919260631078) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3260687) (lf 1130522266342981692) (lf 1335429)) (node (lf 8412526037914533249156) (lf 981879285827190828) (lf 7969840197942238478356) (lf 8412526037914533249156)) (node (lf 13624729795) (lf 963883575726948380) (lf 999917870841004112) (lf 13624729795)) (node (lf 778321) (lf 9372062981116543303732) (lf 778321) (lf 778321))) (node (node (lf 13624270987) (lf 3227961) (lf 6051252709085342334988) (lf 13624270987)) (node (lf 103915460059301) (lf 1135006070465789957) (lf 8117414151631694954518) (lf 103915460059301)) (node (lf 51132458688581) (lf 963872580610506782) (lf 51132458688581) (lf 51132458688581)) (node (lf 15638257865) (lf 9298185936127558189114) (lf 15638257865) (lf 15638257865))) (node (node (lf 83417800140907063963435012) (lf 3391851) (lf 7305577264003856629774) (lf 83417800140907063963435012)) (node (lf 6863008549520194945170) (lf 1035941170838618117) (lf 8560036935707285307424) (lf 6863008549520194945170)) (node (lf 14698569923) (lf 8043600165833586163756) (lf 14698569923) (lf 14698569923)) (node (lf 17114718415) (lf 9372063007504822370404) (lf 17114718415) (lf 17114718415))) (node (node (lf 15944730714125) (lf 125353386082332) (lf 7305757407988951777294) (lf 15944730714125)) (node (lf 136901614280873) (lf 136347495153692) (lf 7305757421183091310630) (lf 136901614280873)) (node (lf 122610379350227) (lf 8486421103894734667822) (lf 122610379350227) (lf 122610379350227)) (node (lf 8120901689) (lf 1022418280818081818) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 565253) (lf 3473693) (lf 5534662810227242549260) (lf 565253)) (node (lf 8486322024707295297670) (lf 1144008872412823596) (lf 5903651740395191353366) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 1117018059967332380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811075) (lf 9371864823832450269238) (lf 811075) (lf 811075))) (node (node (lf 918828891447050372) (lf 3162439) (lf 7305649320498383061004) (lf 918828891447050372)) (node (lf 8707709976289488437388) (lf 1116992772072472630) (lf 6125039693076896153626) (lf 8707709976289488437388)) (node (lf 130305886822541) (lf 1026933971449659422) (lf 130305886822541) (lf 130305886822541)) (node (lf 614443) (lf 8412697194487219961932) (lf 614443) (lf 614443))) (node (node (lf 819738705199775878) (lf 3375485) (lf 6125012664882062114830) (lf 819738705199775878)) (node (lf 103916265447573) (lf 1026940568519524357) (lf 8191201133424225517600) (lf 103916265447573)) (node (lf 1761367) (lf 8412634126500250615852) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 1130493675819008012) (lf 974899) (lf 974899))) (node (node (lf 85837127663781805736280084) (lf 95666571690014) (lf 5682272796012252938260) (lf 85837127663781805736280084)) (node (lf 12550758555) (lf 810743593928343580) (lf 846773492338098224) (lf 12550758555)) (node (lf 68725718605901) (lf 9150620984139798331438) (lf 68725718605901) (lf 68725718605901)) (node (lf 2072827) (lf 1022420480244023328) (lf 2072827) (lf 2072827)))) (node (node (node (lf 335877) (lf 3211559) (lf 6124985642184786214924) (lf 335877)) (node (lf 11879653541) (lf 1026916381612605486) (lf 7231844335302459260950) (lf 11879653541)) (node (lf 4899528773) (lf 1026915279751708702) (lf 4899528773) (lf 4899528773)) (node (lf 1062977070778040516) (lf 9298194941127789690934) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 2214731791) (lf 3408215) (lf 6936804511016068513804) (lf 2214731791)) (node (lf 16040452239) (lf 1026922976333217797) (lf 6936768489915630878746) (lf 16040452239)) (node (lf 100949364644900102929465414) (lf 1144039658134208542) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023323630321834) (lf 8412697195586731589710) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10268893333) (lf 8925708295) (lf 720654011073822734) (lf 10268893333)) (node (lf 12416639143) (lf 1135032458745249797) (lf 8191327234213792120864) (lf 12416639143)) (node (lf 135804250415255) (lf 9298185928430976794668) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389599349) (lf 846754801915494414) (lf 8389599349) (lf 8389599349))) (node (node (lf 10551960966121102950414) (lf 126450682544133) (lf 8117261028144852451348) (lf 10551960966121102950414)) (node (lf 103916399665325) (lf 963869282075574300) (lf 8191201146618365050936) (lf 103916399665325)) (node (lf 6376087583) (lf 7896044232040197341236) (lf 6376087583) (lf 6376087583)) (node (lf 2089087) (lf 1130506871569350692) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384593) (lf 3211569) (lf 6936651388628737638412) (lf 1384593)) (node (lf 12550758563) (lf 837768495663366196) (lf 8191102048734865047574) (lf 12550758563)) (node (lf 1663051) (lf 819754091852234782) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 9150512904345811009594) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1204243) (lf 3391845) (lf 7969885229540465754124) (lf 1204243)) (node (lf 11879686289) (lf 1026932871938015237) (lf 999883785980477466) (lf 11879686289)) (node (lf 44535523156041) (lf 9150368781461153497132) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484269) (lf 9371927891819419615318) (lf 16980484269) (lf 16980484269))) (node (node (lf 50031738724379) (lf 100064484048924) (lf 8191102044336818536462) (lf 50031738724379)) (node (lf 31339772813337) (lf 1144050653720461432) (lf 8117396144929766834212) (lf 31339772813337)) (node (lf 8120901705) (lf 8486322024702932336686) (lf 8120901705) (lf 8120901705)) (node (lf 17114800375) (lf 1022405086409916438) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013887651) (lf 810742499986800684) (lf 7231862348601457147924) (lf 12013887651)) (node (lf 17114259631) (lf 918836583665713180) (lf 972880879511273532) (lf 17114259631)) (node (lf 69825364353055) (lf 9150548929844295155764) (lf 69825364353055) (lf 69825364353055)) (node (lf 3514795) (lf 1022425978875985968) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3227925) (lf 999902478013808700) (lf 1335431)) (node (lf 30239724216359) (lf 1035922479140667397) (lf 7305793440084505690132) (lf 30239724216359)) (node (lf 55530505183301) (lf 1144027563506122780) (lf 55530505183301) (lf 55530505183301)) (node (lf 761945) (lf 7896044233139708969014) (lf 761945) (lf 761945))) (node (node (lf 1155085) (lf 3391803) (lf 6936696424625011425292) (lf 1155085)) (node (lf 97318390243469) (lf 1144013270325116980) (lf 882787995705966614) (lf 97318390243469)) (node (lf 44535388872717) (lf 1116994970222805022) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241481) (lf 9371981919621785370682) (lf 15638241481) (lf 15638241481))) (node (node (lf 12147925139) (lf 3539307) (lf 6124994650483552600078) (lf 12147925139)) (node (lf 33538930286613) (lf 1135020364721520718) (lf 7969786161343779700768) (lf 33538930286613)) (node (lf 14564352149) (lf 9371765739143089799212) (lf 14564352149) (lf 14564352149)) (node (lf 15973843176) (lf 9372081023002843512934) (lf 15973843176) (lf 15973843176))) (node (node (lf 51129237069837) (lf 136348502523932) (lf 8560136005003482988558) (lf 51129237069837)) (node (lf 9150418326558640242840) (lf 810742494416699420) (lf 8191201136722760400934) (lf 9150418326558640242840)) (node (lf 121510733373595) (lf 9371873826633658515502) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456441) (lf 137999044706330) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1613957) (lf 3440927) (lf 6124958620587021942796) (lf 1613957)) (node (lf 3825541159) (lf 819750798618968110) (lf 6936669408524805292054) (lf 3825541159)) (node (lf 118211393167559) (lf 1135033558256893980) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859779) (lf 9371873831031705026614) (lf 1859779) (lf 1859779))) (node (node (lf 43433863667727) (lf 3375437) (lf 6936723446222775697420) (lf 43433863667727)) (node (lf 11142049619144025096206) (lf 1135007170716205110) (lf 7231844337501482516506) (lf 11142049619144025096206)) (node (lf 1062962225558880396) (lf 981902372551442462) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056429) (lf 9371927886321861476428) (lf 2056429) (lf 2056429))) (node (node (lf 963870385950048390) (lf 3473789) (lf 7231817309306648477710) (lf 963870385950048390)) (node (lf 846777897163571348) (lf 1117012563281772634) (lf 7969876233336327274528) (lf 846777897163571348)) (node (lf 103367511432038939215151174) (lf 7896134299634698403884) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 679987) (lf 1022420478901846028) (lf 679987) (lf 679987))) (node (node (lf 18144022454295) (lf 100064618266654) (lf 6936651393026784149524) (lf 18144022454295)) (node (lf 33539064504349) (lf 927837185984806940) (lf 8560172052492199690288) (lf 33539064504349)) (node (lf 6241755165) (lf 9372062977818008420398) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 137999447359520) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598041) (lf 3326247) (lf 7231790286609372577804) (lf 598041)) (node (lf 15637815465) (lf 1116988374025961518) (lf 8117288050842128351254) (lf 15637815465)) (node (lf 5436416069) (lf 1144008871808172062) (lf 5436416069) (lf 5436416069)) (node (lf 1062975421309026468) (lf 9372080996614564446262) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 3288473613) (lf 3539287) (lf 8117396131735627300876) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 1116994971095728186) (lf 8191147086930162090010) (lf 11215841098488869093392)) (node (lf 122609439695047) (lf 1135043453861691422) (lf 122609439695047) (lf 122609439695047)) (node (lf 7315693613) (lf 8486529207877977800782) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805780629) (lf 8925724700) (lf 8560009904213916385294) (lf 10805780629)) (node (lf 135802102669479) (lf 1144039658604183652) (lf 6789149506826970382372) (lf 135802102669479)) (node (lf 135804653068487) (lf 9372062976718496792620) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566517) (lf 1130525561790906382) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022470673) (lf 138547391594526) (lf 6493974571253223391252) (lf 18144022470673)) (node (lf 16980091061) (lf 1135006070465789980) (lf 8117459206319666413624) (lf 16980091061)) (node (lf 8523604047) (lf 9297996781644673400884) (lf 8523604047) (lf 8523604047)) (node (lf 17114718431) (lf 1022413883576811558) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1646761) (lf 3326257) (lf 8117243009348296425484) (lf 1646761)) (node (lf 26941055131685) (lf 927840488210939956) (lf 792716003158392854) (lf 26941055131685)) (node (lf 6107521035) (lf 1116991671687872542) (lf 6107521035) (lf 6107521035)) (node (lf 9076843046387410583718) (lf 8412679170193105797178) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10134659219) (lf 3539301) (lf 990868890010124300) (lf 10134659219)) (node (lf 3691421747) (lf 1035940073407561804) (lf 6493992592248802672672) (lf 3691421747)) (node (lf 12396576851988690042896) (lf 6862999537914772619308) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7449927759) (lf 9372081014206750490710) (lf 7449927759) (lf 7449927759))) (node (node (lf 120409073868947) (lf 102263641554972) (lf 7305703364793423233038) (lf 120409073868947)) (node (lf 11511308765289750265880) (lf 1144052852877934716) (lf 8191201135623248773156) (lf 11511308765289750265880)) (node (lf 16711885015) (lf 7600896323561772761134) (lf 16711885015) (lf 16711885015)) (node (lf 17114783975) (lf 846759199962005526) (lf 17114783975) (lf 17114783975))) (node (node (lf 55528357437477) (lf 837764097616855084) (lf 7231871355800711905300) (lf 55528357437477)) (node (lf 1548449) (lf 1026922976333217820) (lf 8191327249606954909756) (lf 1548449)) (node (lf 140202699579599) (lf 8486484157588052852788) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211529) (lf 1130506872911527992) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 286727) (lf 3195149) (lf 1022425979681292348) (lf 286727)) (node (lf 99517413499043) (lf 927836090164428844) (lf 8191147083631627206676) (lf 99517413499043)) (node (lf 12685090977) (lf 963882476215304220) (lf 8191246189211708604484) (lf 12685090977)) (node (lf 139652943757518) (lf 9150611980239078457396) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 1812062219) (lf 3408183) (lf 6493947545257412608012) (lf 1812062219)) (node (lf 90671650296583557193433100) (lf 981883683873701940) (lf 828744800177422358) (lf 90671650296583557193433100)) (node (lf 13893198019) (lf 981884780365135902) (lf 13893198019) (lf 13893198019)) (node (lf 13282128667113555558440) (lf 8412697184591615311930) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12013723795) (lf 3506535) (lf 8191345237617185357836) (lf 12013723795)) (node (lf 12148170915) (lf 1144026463994478597) (lf 7969732118148251156512) (lf 12148170915)) (node (lf 1761491) (lf 8486313016404165951532) (lf 1761491) (lf 1761491)) (node (lf 1958119) (lf 9298194960918998990938) (lf 1958119) (lf 1958119))) (node (node (lf 119859250946186) (lf 117656670355484) (lf 8560081961807954444302) (lf 119859250946186)) (node (lf 12416639129) (lf 102258473943068) (lf 792724799251415078) (lf 12416639129)) (node (lf 1117012018962432152) (lf 9150422825756193669166) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16577650871) (lf 1022439171270885398) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597587) (lf 3211543) (lf 138003205521488) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1116987274648551468) (lf 8191246162823429537812) (lf 88859811120682653817520134)) (node (lf 13758963909) (lf 1135024762163740700) (lf 13758963909) (lf 13758963909)) (node (lf 729169) (lf 9297996782744185028662) (lf 729169) (lf 729169))) (node (node (lf 81000834017453136196747268) (lf 3350935) (lf 8191075021639542636556) (lf 81000834017453136196747268)) (node (lf 130303739076749) (lf 918834388467810358) (lf 972859988790345750) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 1026932871938015262) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893027) (lf 8486430127586663841868) (lf 893027) (lf 893027))) (node (node (lf 47830836387863) (lf 3424627) (lf 7305586271203111387150) (lf 47830836387863)) (node (lf 93091568025196665124454420) (lf 1117010364392734806) (lf 828750297735561248) (lf 93091568025196665124454420)) (node (lf 14564237461) (lf 8412553061706957799468) (lf 14564237461) (lf 14564237461)) (node (lf 15839592624) (lf 1022399588180606988) (lf 15839592624) (lf 15839592624))) (node (node (lf 33537319477261) (lf 139646432673797) (lf 891790796914212878) (lf 33537319477261)) (node (lf 94905178115550791936065562) (lf 963864884028997660) (lf 8191345251910836518950) (lf 94905178115550791936065562)) (node (lf 9224371956933029609626) (lf 8412697177994545545262) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531562716496056) (lf 1130525562596212762) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 581639) (lf 3178789) (lf 639588118269378572) (lf 581639)) (node (lf 3825606697) (lf 918829990421299246) (lf 8117261029244364079126) (lf 3825606697)) (node (lf 127008023109831) (lf 783720896249823262) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280644) (lf 8412697182392592056374) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 783705509597364358) (lf 3539277) (lf 6936768482219049484300) (lf 783705509597364358)) (node (lf 97318524510375) (lf 918836587625283642) (lf 8191075029336124031002) (lf 97318524510375)) (node (lf 44535523139655) (lf 1035947767908483102) (lf 44535523139655) (lf 44535523139655)) (node (lf 1958091) (lf 9372062994310682837068) (lf 1958091) (lf 1958091))) (node (node (lf 5972893719) (lf 3408255) (lf 6051252710184853962766) (lf 5972893719)) (node (lf 31339772698647) (lf 1144034161046044762) (lf 7969885240535582031904) (lf 31339772698647)) (node (lf 119311441748167) (lf 8043744281021662281772) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023603) (lf 1022399588314824718) (lf 2023603) (lf 2023603))) (node (node (lf 52229017165839) (lf 113258623778846) (lf 6125012668180596998164) (lf 52229017165839)) (node (lf 33538661785629) (lf 1116988373152940060) (lf 972874282441506864) (lf 33538661785629)) (node (lf 139103053766861) (lf 8043600170231632674868) (lf 139103053766861) (lf 139103053766861)) (node (lf 114852565098911132447113276) (lf 1130525562998865952) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1384583) (lf 3522861) (lf 8191020978444014092300) (lf 1384583)) (node (lf 3959808043) (lf 1135002772669693998) (lf 6789140491931134230550) (lf 3959808043)) (node (lf 7047159881) (lf 963865983540641822) (lf 7047159881) (lf 7047159881)) (node (lf 108202919607636519910162470) (lf 8486421110491804434490) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 9731956877) (lf 3473755) (lf 7969840193544191967244) (lf 9731956877)) (node (lf 97318524526737) (lf 1144016568389681157) (lf 7969840201240773361690) (lf 97318524526737)) (node (lf 131406606491791) (lf 6862972516317008347180) (lf 131406606491791) (lf 131406606491791)) (node (lf 2072813) (lf 9371981930616901648462) (lf 2072813) (lf 2072813))) (node (node (lf 14564139161) (lf 94567060045852) (lf 738668409583337486) (lf 14564139161)) (node (lf 12282290327) (lf 1135033558861054054) (lf 7231916400593078714404) (lf 12282290327)) (node (lf 8191327264458147414166) (lf 9150395804158429397038) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 1022418280415428628) (lf 8121147447) (lf 8121147447))) (node (node (lf 2617548835) (lf 139646432690183) (lf 8117288049742616723476) (lf 2617548835)) (node (lf 1532079) (lf 963870381587218460) (lf 7305793462074738245692) (lf 1532079)) (node (lf 52232909938719) (lf 8486421107193269551156) (lf 52232909938719) (lf 52232909938719)) (node (lf 1024121) (lf 1022425978204897318) (lf 1024121) (lf 1024121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162383) (lf 138001326407740) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 981879282806915077) (lf 8117396136133673811988) (lf 125906229502117)) (node (lf 5570601027) (lf 1117004865827602460) (lf 8191327255104513048646) (lf 5570601027)) (node (lf 6376071249) (lf 9298194940028278063156) (lf 6376071249) (lf 6376071249))) (node (node (lf 13624254603) (lf 3522871) (lf 7969687071156861091852) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 1035926879268028468) (lf 7305757412386998288406) (lf 90673421238059478307602444)) (node (lf 14698504331) (lf 1144014369366392862) (lf 14698504331) (lf 14698504331)) (node (lf 15638257893) (lf 9371927876426256826426) (lf 15638257893) (lf 15638257893))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 5903624714399380570126) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 981897974504865797) (lf 7969741125347505913888) (lf 12282388627)) (node (lf 14698602707) (lf 6863008545114027376684) (lf 14698602707) (lf 14698602707)) (node (lf 17114718439) (lf 9372081016405773746266) (lf 17114718439) (lf 17114718439))) (node (node (lf 18143888236557) (lf 119855827861532) (lf 7969822180245194080270) (lf 18143888236557)) (node (lf 12416622761) (lf 119852807471132) (lf 828753596270444582) (lf 12416622761)) (node (lf 104576584825608357357895706) (lf 7896125293534955274286) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121131113) (lf 1022407285701640218) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 106501) (lf 3277083) (lf 1130525566756962392) (lf 106501)) (node (lf 8486285992611741450374) (lf 1144008871808172037) (lf 8191327227616722354196) (lf 8486285992611741450374)) (node (lf 1630279) (lf 1135026961187029020) (lf 1630279) (lf 1630279)) (node (lf 12986931216839938277408) (lf 8043699250522946633782) (lf 12986931216839938277408) (lf 12986931216839938277408))) (node (node (lf 112711552868493) (lf 3227973) (lf 6789140486433576091660) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 1035927976698888197) (lf 8191345243114743496726) (lf 8707655931444491223180)) (node (lf 121509793849485) (lf 1144026463994478622) (lf 121509793849485) (lf 121509793849485)) (node (lf 909355) (lf 9150548943038434689100) (lf 909355) (lf 909355))) (node (node (lf 84023517546404981246148614) (lf 3449251) (lf 8191029986742780477454) (lf 84023517546404981246148614)) (node (lf 101716973740181) (lf 1135024762902249558) (lf 846764696245076000) (lf 101716973740181)) (node (lf 118761350267028) (lf 9371783753541599313964) (lf 118761350267028) (lf 118761350267028)) (node (lf 958515) (lf 1022405085738827788) (lf 958515) (lf 958515))) (node (node (lf 51129237020685) (lf 94560953024517) (lf 8117540248023215046670) (lf 51129237020685)) (node (lf 12685107355) (lf 1116987273641295900) (lf 8117396151526836600880) (lf 12685107355)) (node (lf 6241869901) (lf 8486529190285791756334) (lf 6241869901) (lf 6241869901)) (node (lf 1040507) (lf 1022413883174158368) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1630343) (lf 3309861) (lf 5682263784414951669772) (lf 1630343)) (node (lf 11879653543) (lf 981880385204600878) (lf 6493974572352735019030) (lf 11879653543)) (node (lf 8486466157489772093574) (lf 927836086473162782) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307766132933) (lf 9298185933928534933558) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 927837190347636870) (lf 3457359) (lf 7969786150348663422988) (lf 927837190347636870)) (node (lf 11879702671) (lf 981886979388424197) (lf 6789149501329412243482) (lf 11879702671)) (node (lf 52232238784527) (lf 1035953265466703902) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056395) (lf 9150548944137946316878) (lf 2056395) (lf 2056395))) (node (node (lf 3825475609) (lf 3539327) (lf 6936696425724523053070) (lf 3825475609)) (node (lf 11437512780695877238806) (lf 1035953267681312868) (lf 990879885126402080) (lf 11437512780695877238806)) (node (lf 122610110881943) (lf 8486484153190006341676) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 1022407284896333838) (lf 1859763) (lf 1859763))) (node (node (lf 52228882882575) (lf 119855827861534) (lf 7231817312605183361044) (lf 52228882882575)) (node (lf 12685107381) (lf 837768490630152220) (lf 846777890384609336) (lf 12685107381)) (node (lf 6376087639) (lf 9371765743541136310324) (lf 6376087639) (lf 6376087639)) (node (lf 139104999932092) (lf 1022418281489170468) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1384581) (lf 3506479) (lf 6051207673089068548108) (lf 1384581)) (node (lf 11611234443) (lf 819754097153851444) (lf 7231871356900223533078) (lf 11611234443)) (node (lf 14564270277) (lf 1116988373152940062) (lf 14564270277) (lf 14564270277)) (node (lf 135805324288167) (lf 7896134307331279798330) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11879456909) (lf 3490145) (lf 8117450174931155845132) (lf 11879456909)) (node (lf 1450159) (lf 981896874993221637) (lf 891797393983979546) (lf 1450159)) (node (lf 1071978770998050958) (lf 8043564137036567134252) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 15906676941) (lf 8412697199984778100822) (lf 15906676941) (lf 15906676941))) (node (node (lf 50029859676187) (lf 98959536390151) (lf 6936723447322287325198) (lf 50029859676187)) (node (lf 9076626847213796245654) (lf 1144040758250029158) (lf 8191147092427720228900) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 7527091332868290822190) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 1022438071625023508) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013838499) (lf 783720902222528556) (lf 6493992585651732906004) (lf 12013838499)) (node (lf 2089135) (lf 1116992771199516700) (lf 891816085681651772) (lf 2089135)) (node (lf 69825364418639) (lf 8043708256622689763380) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260675) (lf 1022418282294476848) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 990895278759051324) (lf 1597573)) (node (lf 8412526040113556504708) (lf 1026915279751708677) (lf 8117414150532183326740) (lf 8412526040113556504708)) (node (lf 14161600707) (lf 1035941170838618140) (lf 999920069864292432) (lf 14161600707)) (node (lf 6376005665) (lf 9372080995515052818484) (lf 6376005665) (lf 6376005665))) (node (node (lf 11476885643) (lf 3277113) (lf 6125039685380314759180) (lf 11476885643)) (node (lf 95119232770189) (lf 1135006071070359604) (lf 8191201127926667378710) (lf 95119232770189)) (node (lf 42336231399437) (lf 981886979388424222) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257833) (lf 9371972912422530613306) (lf 15638257833) (lf 15638257833))) (node (node (lf 10182728842672787832836) (lf 3441003) (lf 8191020979543525720078) (lf 10182728842672787832836)) (node (lf 1482805) (lf 1035941173053407310) (lf 6789194540624220913696) (lf 1482805)) (node (lf 14698569875) (lf 8412535047308448284716) (lf 14698569875) (lf 14698569875)) (node (lf 16040714415) (lf 9372081021903331885156) (lf 16040714415) (lf 16040714415))) (node (node (lf 33537051025429) (lf 126450682527749) (lf 846754800640425998) (lf 33537051025429)) (node (lf 136901614280857) (lf 138546786844700) (lf 846767994779959334) (lf 136901614280857)) (node (lf 122610379350219) (lf 9298077843139431333934) (lf 122610379350219) (lf 122610379350219)) (node (lf 66527500640313) (lf 846761398985261082) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1155205) (lf 3490077) (lf 5682236762817187397644) (lf 1155205)) (node (lf 1384489) (lf 810743593928343557) (lf 6125012669280108625942) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 1135032458745249820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811043) (lf 8486430115492035936310) (lf 811043) (lf 811043))) (node (node (lf 918828891648401540) (lf 3211591) (lf 738667310071709708) (lf 918828891648401540)) (node (lf 1433647) (lf 1116992772206690358) (lf 6493974574551758274586) (lf 1433647)) (node (lf 130306960629901) (lf 1117005965339246622) (lf 130306960629901) (lf 130306960629901)) (node (lf 109412288176133264657432618) (lf 8486484170782192386124) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 963853893275631750) (lf 3391869) (lf 6493947546356924235790) (lf 963853893275631750)) (node (lf 101716973625493) (lf 1026940570734198874) (lf 8560136014899087638560) (lf 101716973625493)) (node (lf 48934106488855) (lf 8486421102795223040044) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007667) (lf 1022408384273760268) (lf 1007667) (lf 1007667))) (node (node (lf 85837127663781805736280076) (lf 98959536406533) (lf 5903633724897170210836) (lf 85837127663781805736280076)) (node (lf 9224218816401005428890) (lf 819750793317302300) (lf 8117414165925346115632) (lf 9224218816401005428890)) (node (lf 51133398229021) (lf 9298194936729743179822) (lf 51133398229021) (lf 51133398229021)) (node (lf 2089211) (lf 1130506871300915232) (lf 2089211) (lf 2089211)))) (node (node (node (lf 335889) (lf 3227943) (lf 6493920523659648335884) (lf 335889)) (node (lf 12416524453) (lf 1035923578652311557) (lf 7305631311597431685142) (lf 12416524453)) (node (lf 5436416071) (lf 1035922479140667422) (lf 5436416071) (lf 5436416071)) (node (lf 1062977070778040484) (lf 9371981917422762115126) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 3288473615) (lf 3424599) (lf 7305739392490930634764) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 1026922978548154426) (lf 792718202181648410) (lf 8781442908838841073806)) (node (lf 100949364644900102929465358) (lf 1117019159478976542) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 9150566958536455831630) (lf 1941613) (lf 1941613))) (node (node (lf 10805780631) (lf 100064484048903) (lf 7969714093854136991758) (lf 10805780631)) (node (lf 12416639127) (lf 1135032459349426276) (lf 8191345248612301635616) (lf 12416639127)) (node (lf 122609976631495) (lf 9371972904725949218860) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131109) (lf 1022420479036063758) (lf 8121131109) (lf 8121131109))) (node (node (lf 10551960965571011592206) (lf 126452897726494) (lf 8191048004439824875540) (lf 10551960965571011592206)) (node (lf 139100906021045) (lf 1026919677798285340) (lf 8560136028093227171896) (lf 139100906021045)) (node (lf 6376054863) (lf 8043618184630142189620) (lf 6376054863) (lf 6376054863)) (node (lf 8523800687) (lf 1130511269615927332) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 1646737) (lf 3244337) (lf 7305586270103599759372) (lf 1646737)) (node (lf 12550758539) (lf 837768495797583924) (lf 8560036930209727168534) (lf 12550758539)) (node (lf 5302231115) (lf 837768490630152222) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266394310) (lf 9298086856935755857978) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1543675923) (lf 3424613) (lf 8117459182130410602508) (lf 1543675923)) (node (lf 1450153) (lf 1026932874152804428) (lf 8117540254620284813338) (lf 1450153)) (node (lf 5436465229) (lf 9297942734051098345516) (lf 5436465229) (lf 5436465229)) (node (lf 15906480301) (lf 9298194958719975735382) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738740763) (lf 100064618266652) (lf 6789194530728616263694) (lf 50031738740763)) (node (lf 66524279136309) (lf 1144050653854679160) (lf 7305757420083579682852) (lf 66524279136309)) (node (lf 8120901657) (lf 9150404811357684154414) (lf 8120901657) (lf 8120901657)) (node (lf 16712130791) (lf 1130491477466808342) (lf 16712130791) (lf 16712130791))) (node (node (lf 8338730055520019054755) (lf 819749699107340332) (lf 738671708118220820) (lf 8338730055520019054755)) (node (lf 139650460467374) (lf 927843783054671900) (lf 990895278289190972) (lf 139650460467374)) (node (lf 122610245099727) (lf 9298122882434240004148) (lf 122610245099727) (lf 122610245099727)) (node (lf 3547567) (lf 124806381568048) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 1044938474623098940) (lf 1204363)) (node (lf 30239724199971) (lf 1035922481221517356) (lf 8117450179329202356244) (lf 30239724199971)) (node (lf 11953832472922519257092) (lf 981902372551442460) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6241853473) (lf 8043618185729653817398) (lf 6241853473) (lf 6241853473))) (node (node (lf 42334217707533) (lf 3440955) (lf 7231844329804901122060) (lf 42334217707533)) (node (lf 103915728511117) (lf 1144013269854748679) (lf 8191237156723686408214) (lf 103915728511117)) (node (lf 51132727140365) (lf 1135009369000722462) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638241449) (lf 9298276008120105762874) (lf 15638241449) (lf 15638241449))) (node (node (lf 12147957909) (lf 3285391) (lf 6493929531958414721038) (lf 12147957909)) (node (lf 31339638464533) (lf 1135020364855738446) (lf 8117360113933724549152) (lf 31339638464533)) (node (lf 14832787605) (lf 7527109346167288709164) (lf 14832787605) (lf 14832787605)) (node (lf 130857723297968) (lf 9372081032898448162936) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 51131384569883) (lf 138546786828293) (lf 7305793436785970806798) (lf 51131384569883)) (node (lf 1531963) (lf 819749693805658140) (lf 8560136018197622521894) (lf 1531963)) (node (lf 122610245066907) (lf 8043744282121173909550) (lf 122610245066907) (lf 122610245066907)) (node (lf 136904835801273) (lf 972862188551864346) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1105927) (lf 3473695) (lf 6493893502061884063756) (lf 1105927)) (node (lf 7046766631) (lf 819750798753185838) (lf 7231817313704694988822) (lf 7046766631)) (node (lf 127007486189767) (lf 1144040757645852700) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859747) (lf 8043744286519220420662) (lf 1859747) (lf 1859747))) (node (node (lf 81604190059559036492267526) (lf 3391821) (lf 7305658327697637818380) (lf 81604190059559036492267526)) (node (lf 11142328842871013457958) (lf 1144014369836744758) (lf 7305631313796454940698) (lf 11142328842871013457958)) (node (lf 1062970472097464460) (lf 1026938369496236062) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941707) (lf 8486529206778466173004) (lf 1941707) (lf 1941707))) (node (node (lf 1253401) (lf 3506557) (lf 7305604285601620901902) (lf 1253401)) (node (lf 828761849185206420) (lf 1117012563415990362) (lf 8117450185926272122912) (lf 828761849185206420)) (node (lf 103367511432038939215151126) (lf 8043708252224643252268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395718072385586) (lf 1022425976460066828) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18144022454287) (lf 102258473943045) (lf 7305586274501646270484) (lf 18144022454287)) (node (lf 68723570860085) (lf 963865983540641820) (lf 891809488611885104) (lf 68723570860085)) (node (lf 8389369885) (lf 9372080992216517935150) (lf 8389369885) (lf 8389369885)) (node (lf 8389566557) (lf 1022435873407041568) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 79791760605869320014184452) (lf 3375405) (lf 7305577262904345001996) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 1116988374160179246) (lf 8191075027137100775446) (lf 15637881001)) (node (lf 5973286981) (lf 819750793317302302) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 7600977394952135344186) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 3293529) (lf 8191183108030599725068) (lf 5435957261)) (node (lf 1369121227842879528) (lf 1116994971229945914) (lf 6936804518712649908250) (lf 1369121227842879528)) (node (lf 113813078204559) (lf 1144050653250650142) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501005) (lf 9150611994532729618510) (lf 8389501005) (lf 8389501005))) (node (node (lf 12416393365) (lf 9059942428) (lf 6125057700878335901710) (lf 12416393365)) (node (lf 135802102669463) (lf 1144039658738401380) (lf 6936723459416915230756) (lf 135802102669463)) (node (lf 122609976533143) (lf 9372080991117006307372) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564533) (lf 1022401787740766228) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214846493) (lf 138546786844679) (lf 6789122476433113088020) (lf 2214846493)) (node (lf 16980091053) (lf 1144013269854748700) (lf 972878680488017976) (lf 16980091053)) (node (lf 6375989279) (lf 9371783757939645825076) (lf 6375989279) (lf 6375989279)) (node (lf 1148555360443678942) (lf 1022418281623388198) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 7379454317793767374980) (lf 3375413) (lf 8191029985643268849676) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 927840488345157684) (lf 8117360108436166410262) (lf 33538393350181)) (node (lf 13893214411) (lf 1135006070465789982) (lf 13893214411) (lf 13893214411)) (node (lf 9076870067985174806694) (lf 8486466146488078221370) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403094675) (lf 3359079) (lf 999876089399083020) (lf 10403094675)) (node (lf 3959857203) (lf 1117004866700378188) (lf 6789140497428692369440) (lf 3959857203)) (node (lf 1728595) (lf 7527082324569524437036) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 8486529214475047567450) (lf 7449927727) (lf 7449927727))) (node (node (lf 120409073868939) (lf 112155286536197) (lf 792711605111881742) (lf 120409073868939)) (node (lf 11511308765289616048152) (lf 94560953024540) (lf 8191345250811324891172) (lf 11511308765289616048152)) (node (lf 14564384921) (lf 7896044228741662457902) (lf 14564384921) (lf 14564384921)) (node (lf 17114783959) (lf 1022420479572934678) (lf 17114783959) (lf 17114783959))) (node (node (lf 55528894308389) (lf 837764097751072812) (lf 6789194534027151147028) (lf 55528894308389)) (node (lf 1515697) (lf 1035930175722176540) (lf 8191345264005464424508) (lf 1515697)) (node (lf 1144036915530088654) (lf 9150566944242804670516) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3227913) (lf 124806918438968) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p38329 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x55d620287a2aae7059c03f4f01986e55bc7808cd2aae30fec3914f018f723c043dd8e9502ea077c1fe8f8caadf1ee43dd8184830f15f42b44185830e007c0c2556d85f20bdc03f556b84ca0f0c1d25569874a20f42c955678482080aab2d5470b521b5428b851504de09ac015556386260c44a7f48d78f620c040bb944b0b1a20f645288a911d51366ab184d90c4e18b42a081d511ae24bc41e5563919a233c497892111ae20fc2a0862b03a955163b99544a9b71ee4a6d5561925e235a703ce07295e376aa0fc509283d234647888d09c0f381c3738e12a8f71ecc0ba85b728f5557e45488a49c0f381c3758d08aabb0fbc6b3555b9116513e49089049c0f1ecc1e1944f128a24d436b86e90dca37a4703875b0b761f1aa70c6b729c22282a27c3c31136556c70a8c7d289e2f6aaadc2652aa255661f68dcaaaaf111c33b555585f61d4aaa9d46912695546180954f8f660e82aa6c5010b9e162aaa5c7b302ee17542c75549a9ee1b52464c9451191539e31994e6aa8f1b2c3a685a8aa8b04a41a755438866198aaa0c5bd0dc60284a31553f88e201faa15c4830a12170c2d454278f76509c1db942b06220c4ca82482d926220b2400c80100bd509e3dd86d304ea09dca13489592562252a9ec9151272232a46fc8df113323b444c553b8a0214fa3fcc7f910bd54e6374871caa6f1c34391553592321adaa99c7090fbd54c6375952f8912547aa80c7bb0ea20c4418995010b5524de23194ce8fe31fc449b427184e21b52a96c42b097154ae3a8852c91c3251447054afaa5652bc3dd856caa570f4ca57545f8f7605fc247945f2a531eec13b817f076d549e03b807b03c954962239422aa471c2c38e54af9c260fa43f18e1491df1c2ca5747f58fea23baa90c105027915b637387cc8a17142c286802a8acf15b43a28566aa3f1c2c36a551d8916121c015551b8c6619a2a8cc63b0e22111c3c1867eaa2f11fca7a55158efe1f7aa89c253049a195aa79c6e729e5544631d863f045d244e3fc89130d6d543e35b8935128a244aa86c5b917b5542e46288f110c954261fd871e91d31fd447455079272238aa82c48f2a01540e04c817d2a03123401554ff890a12040155465a8ca238aa7ec027030553ee1ec86f5055953e6a758948a9ef18f431f802a9187248446154f58dee52baa79c7bb07a61f32a78c6390de252ba438c6330d6e24543f888691202251c162866909a61f623f9c633113a22843f887f310d2240448c82c50cd2134435b47f78fee21c2a77c66529db21aca75c92f120553a613382bea86350c435b54e7886619a2a72c90512422362a71c7d929a20afaa70c9211231537e17982aca9bb099c18083a8a9b717143e554d98a1e15baa6bc8e1128a24d2a6ac7af0fb2534416154d3924221b2a68c86d1242252aa67c37d00be225c400c91f10015336208844aa99700ec12681eb04295326026824f059608b2058c037053e02c2a63c50f0b49040e08181010ea5531609a8787026d530e38680b701621ba404782730da9530601c8303061e0482a11c785284552fe3a387510ac952f62a2854d0ea552eea5d934708ae4d32a5dc45908c64d12a5cc04d04a601fc2c283690cde1e22a5bc03902be01faa4dc67108da526aa5ac63b0ce61b52a59c1eb042552c6127824d05594d2e9a5845708aa4cea9a5d34508ba4ce29a1d4b1269611549a154b188b6118499c44dd89ba10542245421a84252c42268411097152c623484b8a8431374a1054af8f7609b436a54ad82ce11cca55549b809a526aa55c04d04a201faa54c0ff0241529e0c08183076a52962d086d4a94703fc0af8120a94309a437b949f89061b52a4ec07700ea018ca4dc23100521132a4cc55d0aae1d4aa4bc04f08da01faa4ac10d0a12060aa49c63b0f6e1df43a954918546522aa47c0ff066e0482a46d48b01661bdc156548b806e02c2424c93310915226126804d03d608c2a43c0ed01e24312a42c2cb009a093c11948b5926222d20ebc3a903ae520e44e8939107552063d6947f0b1e0e8c470872f0ff224d43e3547f8f5a226c45187f90fea24d4474858d0b1e1cb435487c6a8fb02f40e9545d8f6611e40ba945d0ff2226c470947b874e1cf42c8545d906222f4a2e81b6a8f31ed437687cca8ef0e641cd807ea8eb1ebc3b687d88d4f1a9c3e389350ff2226c49183a10d661cfa353c6a70d561cfc1d09473924e24bc44f54718f5e513ca1f87d891832184460946fa8761ad4254546d814243faa35c71709e551a64a2889aa8cf1ee428485a2a8cb1fc44a3546389ee11dc25354618ef21e92a2fc7510b555096a1285aaa8771b8ca1d54378c621d7c36e9436a8bb18b4253545b8f6a1bd41ef87cca8b30c141a054578c721952a2ac8291256204aa29c7870ea551463dc84830b511f4e3da86f30fa5513e3d7816d078209941d2544d87260cf2a25c1770751512609481d0a88f1ee428785f70912168aa22c7b90a1e17dc24485aaa887083ca20c63908561972a1fc947287b24e444e543b81420a32a1cc2ff074150de100864ca86b122428785aaa8671adc4a3943192722452a17c301074d50b63d881770749250e4a28942a85716a43a883b6a85302840db54278b52509628a85170055508e31d8713045619faa10c41508a1507e2e285a2a83b175c23b843309a933d6133826519e9) (ReplayFast.packedGroup 6 0x1da437d8b1d152e1d7cad3c2012afb1924479894511360fac1f38abb15c609941dd9550963b0fbc5bd80390026004401d839306860f3c57189a113ba060458e9470a3db0c9447cc8f91242220a855c03700760ba413482ae96b321c43498b67007200dc0308015007601bc531822f16b247b45a1c8710d262d9c01c8037007642ac01e865516ae1d7c438869316ce1a0431880b90712569c5a1840b14560ee41f683e50dba098c5bd8ae30c921ebc17f957d11f9569e3af863105b20bcc51586dd04c6192447b892f10c20a241dd83e515c547b654b94ef21572aec11091ed2156569c97d55af91ee24bc4304b5990e21a4c5b38a630dfe1a0401e865516ae18c401c803b2b5a2a5c1c994ef06860cfc55d83b907b60f3c17d8771044228ac571866504c61ecc5ac55ad90e21a4c5b386ff0d0200f432a8b570c6200dc01d80b9040228ac17982af056a098413683b915c61ecc17f8b4315761dc411094358cca2d66a7283a0968700ec01b82af04da1bfc009801113ba06041f68b7b0ed22d6458ec5cd0bda17cc2fa8b43165650d458e55ab8d921c8aad4d4d3114151cea39873ea9df00e401d89178606245a910c6ff0ee20884a7782c2a01308047e948719fb200ec43892210c762d9c030801500de298c1178fc904424022910c8710d861c7c01e865524422d5aad3c1a1134148863a187a324420bcc515522184020e4c54b51fd807200f48fe921d0cc24882ad2c94511360e82ac3c03700761c7c36482ae89a3098c36e820109a15606100935eaafb557c1d054e38e0e19e2438c87116f61dd438487a307fe1c7a9b0c7af0fb121c64389523163921c62ee88711fb31c34177871e90e31c044388f3515761db41798b5890e300f432a8b5700c200540378a2b10e22d9c3bb87070cf21e8c1c4822c90e31b7400884c500c201ac0658a63002a01bc32f822f10e23f64804cf3515753f660388017098a018432f844b0ed2098c38087af006e00ec11084d129c609fc7ebc281217921c60378061002a197c1178071002e131422587690dba298c131801100d6032c38087af00760ee479a8abb044213443f982012aa22a5c1e78ae289a31da438087af0442457c9b084d110e13cd61c4877b0f45195631c865496b300dc01d82b507720f6c54b82af0f5e09841368ae30fb20bfc4a3943d0741240e481892f1199195634d865495530e4c19f47ab924223e205ccaa9007200dc01d803d2b021a4c3408b590f721edc3d5874b0e921b3c36287bb0e4612f405c82f30a5e1e7c19f8f350fc62c2279ac037007600f43db89191ffa08047ec8fd7093a3cd27fec7e3146124663f18a9c922f0e2419f40b985b218c45a18b7b15c62d9c58187690df60bcc17786db08f228ac53182650d6e245c48c8915125e248449c8903129621a47ea87d9058210bc2f480b909da2c727eac6fb0cc51ffe49587ff00bd234e469805e9f03017cabe82029e1f23dc497893a95532d64ac08f0f15521b143918fd50e820be4ab694771ee716143d242cb859608ba7a4cf731eba3d2c2af81bd1e913dce0e181bf1ee6157c7d34f77ab123e043d24f4d9f8e3e347a6855f03923dda412c93110493f96a2788e69f03058cac34aa98d8a1c8c1fd8aa89eb324e4492873e95531b3c02486c5009e13b4026804b0d4619043a5874107fe0dbcad2900f1ffa3d647f290091f020d1c2668aa8ab4b00743a587bb05e6084c19d95a513fe0f2453b55a5877e0f0c4fa481b9266206aad1cd0d077e34baad0c347147d567e3f18b6eab3b03dc096559b8b9e17442e98ed29d973b2c77a85d71db53b2e2ec85dd1d953c3e3628f0f0e4556660ad8134ab2f225443b55958ed21dc472e5593925e2222ac8c75f2b0b24bc493873e901f24c44074f0f9e1e5612ac5c7690df615acac58568ab1b1da437d84ef09da562e2e6842f0fb253e433155858e820ffc3d254e5a89e2282787d5810d261a8c3408b590c623f543dc87b70d9e1b142b895851e1e2df478e95892b1617342be85851dfa17fc03f850101d60bc42768dbf085e1bfc3b7853d29ca198aac5c7b70f723c3c36786c52b1617442e78eed1dfa13a4277858101d6525a403c933100d5616ac086a31faa1ee436786c52b0a2d14ac685cd0bba176476c8ef309de1604075807eab0b560434985d30d8a1b3c3d58b590c621a04ac2958d9faa560435195892b161ee43db958d0c05563e1a394ceab1b1604ab6558ba05a18b47e3558982ca561e078807eab0b174c024804f16d213b437d8769163e1f644a58921120a550c2be8b2eab031b14ac0871eab070f0c1df89f2ab031d041ff87a296b31b145ac957f8d361c72abbc25b07260bcc1084fd58d8a3c06350871c96b32d641ff8f6c96b33c043a087a30d461a847b68fd516ae2d64ab64fd58f6e55fa7b6c6c50e453c067b6869b1e013db63a087a102ce1e8a780cf010d8a1c8c7b6839b0e821e940b2816105e61edc3a5833d2aee1eec7ea83bf0792349aabbc7e31c153f567db862d201d3db63628f010e4601b403c874b0e821eec74a839b0f4a058419e8e0905e6355410c83bb1faa3ff418f8f6c9e031d041fc87a50b0a1d041fc87a30d421a8cabb8f010f6e1b14391957f85f21f8cabc557d90921ff2abdd43d110d234e3ff892b11a5212e495884aaaf32d745af807eaaef1d04362869b0e3e)) (q (ReplayFast.packedGroup 6 0xbec3a88ffd113a1b843ad84d104ca1eb444487c72b4a24d2444c039007a2222268c3e707de13421d0c01707de21c401e86550742226c44ec7e316b9226e1f3875b0dc21c341f787ad09a22464132820105fe5694ae144d18fc62ba21d0c01707de42ac7fe8870802f21c401e86550072018400a803b00de47f400b8393155253bc1a182fb0e8e1d4411683b907b61e8cae586810f5a00e401e86690dc2134413283a1113622844a28921126a241448a889d14a5245648a8aab169a21b6319886c922b1eb401c803d113b1d6c3e388898b5a14c2436c6ff0ee22222268c6e10f5a00dc01e8ad714862a8c56d86310eb6098c11086ff0ee2199447f8901128a24e44798935122a13443234669943e27dc4f689fd0c661bfc3b8822104ce50d2268c7c70d6e16b423a849509822b1200bc87123fa55f43d6803d0caa018400a806f12ae0d1411695cb002e28e45458a75151e18c436c826706020e8411087710dfe22843f9892109a229f200bc06100de005405c887123fa55f44ab8345045a572c3d6803d0caa19a4370801714a62b5c5a68263287218cc11087710dfe22843f989211626134643689050e160afcae08664802f21c405c91fd2afa255c33486e105fa1d74030806f002a0d1411695cb0f5a00e401e8631002e290c52c826507421dc444d889f128a24bc49a89272b91005e05c887123fa55f44ab8669040218c400a80110dc21d74030806f068a08b4ae587ad00d600dc00b803b007a01c4131889d2872226c4a288f310be24d4ae1864d051a1f1c36387090e1616b425080cb0896130457e8aed09a22c2244ec20104f6572c438957d00762b6c11083e326bd19a6030806f002a0d1411695cb23fa1eb401e86550cd2294c56b8a19169a50e4179863304421dc437f88a12b0e248434089050cc919a617e875d23fa1eb401b803b007a1b6433489ed14860bcc15782610da625a41d0889b128a24d43e385ad0b8256e2334d1fd0cd21f8c44e488984421992334c06100de00541a2822d2b9647f403580110eea54cc06386d905fa1eb433482672872227c497888922be287c4d882210ee21bfc3f99545140e17f4505515f8e120bcc3914669868a004c0368061026a1b643ae87ad00762b6c4e082210ee21bfc8af866912f616fc3e3557d806e00ec1dc89752b0629d41e489fc92eb0bcc15a4957a3fa25d44ab8a6f07da24624abc6e10f5a00f432a802d0f161d74abe8aa31556255c51e826705fe50e4318820111362514479885f10fe19243268289064a0c9c124846105b657360a594ceaafb00f432a877b07da1f8cabe47f98ff2226aabecb5d040255f24bad1fd0fc625d454e83ed14dd25d63d6803d0caa1d7444e83ed15462aac51e94390db2226c4a2893512ea1f1a44ec03d0caa2d7451882f32b0e56b4340889d16d947f68fe8305155157263e3873f0b5a13fc29851fd807a1954037801500c20f9401d80372b9208b4ae583e90fc657327e5c6311f9519a617e8631127a24ec490892f120a22243348665069210bc3408643063e47f2ae6c01300da018409a801100d6031c0378015045a00ec5348a9d16ba2afc4f28a3116da0f24100822122bd572e31d92cea2bf4d7c931915f07fa070c97d55c985e609b415755c78d263cd2ae2cb1d2399570e31888f310be192414495c18d020b6438f55bfa6e249a41a3935e90c7248443155bd832a3e2aaddc70b0e3d538e95b91dd032a42624bac5bf12e950e61339438a3b74ad484b819523b54b3e349877729c547ee96791fb031a4c32adcc4c1148d56dead6821b2b630b6415f55ad8d26569e383871eaafb1b64318875d0f5a29a4574826705fe0e8444d89451f9723cc43f8649064a1a045acc3710f452d0e28085e50b19233e49088ce963b249484e8195257524960c681a12115227636c86310eba1eb401b803d15d22274534826705fe0e8423a889b128a23cc49a86470f8e16b424a84c11611151e2a38752913b2ba4534826705fe0e8437f94e090e300f432a8b570c6221c434089250e9e2aa454b875f113a42ac51586dd2b4d2276492874f15522a5c438869316ce018400a803b00de298c1178b43163a2aec44e82211f912aa601c803b15512d0e037806110e21a4c00a822f14c656c4a778a97163b56b45a1492590e21a0401e865516ae00e401d8b1d124a42ac5158b591f9656e454b4fcb8dba18c43af957c924b2c74438869316ce1a0401e865516ae18c401c8061002a00ec03780b914c608bc37f889d2b622aec3b882211f96199447f8901128a24e447989252b6e56e61c983fd068556de3498b6715761dc4340803d0caa2d5c3188039006e004c00a803b152e1d7c17e86490e7e1b7427f8a2b05e60abc297826d0f3656ce18a8752ab6356c4a778a96ab63298c037806110e21a4c00a822f113a298c03580370022018401d840307ca0ff457182b5018e28ac1dd935f26ca0aec8b1489d90e21a4c5b386ff0d0200f432a8b570c6200e401d95b115761dc41108665120224e444e95b3152e0e4c1a1833f060a0ee417d8ae32b6b1ecc13383a0ab6700dc01d820105fa28ac17982af056a098413683b92a9e2b8a5acc40116b156c601e865516ae0e245acc039006e00ec20183fd056a0d0c5158201152d2c76438869316ce1a0401e865516ae18c405c8b59215628ac36e83ef16f6) (q (ReplayFast.packedGroup 6 0xbb63ba87de85d70bb4175807eabf716bc23c891eabf3170ca3355f78b5e5792a14c1df285157d6377842b28ad171e37985c70f95251627b8944abe3099caf855f387a651e2af8c3c50f8e554c1d255ef8de61f32af6c7152a2957ae2a58586abd31bcc2e487caabcf14042da95e588f2162aaf1c2550431578623d858aabbf041409a55d988f2163aae8c7fd10f60b8aadcc6d90f8d567607881e4ab1b15c42a0558b84ce0ea2abbc7752ad71c543ef556981d60332ab3c2631235535605d94d489d71b1c275556588221132aa6d4311201550e474858aaa6b053ca6754d58fd61fbaa61c3d307ed3f2e3af8fca89b3177c26c54b98f5e562aa47c7af2b191fce38287f2a91b11cca5c545d8b6e5172a3dc7b92ac9512e3d9956883af1ecc0eb46a78f5a1a9aa1cc2652bb14c2e02495d09e9b18e49854f499e923d32a17c47928f5509638194d4a84300dca61541d8f725092910c03729193f563199220968700ecabb4afd8ede550a4bac04f284125463d9944a928b1bf4a0e49398c6656e23ecc7af0fb124ce3dc8a8e9263069457e492583462492497c7b3287124b6021959c925718cc7ea49298dd625d2165c04d0595248e3d78b4292431eccab5491f8f62553248ec0332acd23fe0af948e8ccf18cc33343a58f660e92323c6310c8d045601881148cc718cc331420580660812101c0330405108601a8420883f00d420f4423806a108a052c02f0149029e01780a6814700bc051412f808604ba096c043025904c602181308257010c09541198062046205fc041017d030e02080c2818301040604225808a0892113c045044d088e0228222822f00c408b48f58f6650ba21bc047086d10e60238438886b011c21a443b808e10ea332c6330cc922fe49c88be91e324e447a4805928a2012457c94511fd003e48f800e90b3247c42c484d923e2132405c91f101521e648f8878902b247c40a48a9925622ba42bc92b10ad20a64958828903b24ac40e488f9152223a442c8a91109219e4548866908722a44214839915220e246dc8f111b5231647888c4908323c4420483791e220da48dc9212a6923de497892c910324bc44048b3925e23da453c8a7116524464538910921f229c4a848bb914e22ea476c8ed121d21ee476887a90b723b442d484f91da213a3f6c9330fd922b649988ac8fd724c43f548539262214a39fc9290e7d2016491873e8d6f247435b480392361ada02fc80500bd1ff6401805e8ff71ff402f47ef8ff6017a007c7ef001d1fb63f6800e914b2294454894f26c1238e2f6817707461cf43d783a50d6a1cd43579361128e24e4471859287531ecc1d443a38f660e8a1d3c7b3074d1f1e3d687c68b1f1ec42c745938f62164a2c5c7b10b1516363d8858c8b231ec42c846498c621922325c6310c951936318864ca3fb1bac8fe559980965662aeec6e910e102e63da80b88adb1ed42b655338f6e54caa8ac7b72a29531602594c4816303bc05855138c72544aa66c04f299953ee13694faaa43012ca9054c78f72531a26ec04f09b952ce12694b2a94700e4a51549b84a6526aa54c0392951576e0459490845b0134116422f809a08ba118c04d046108d60268234889b013c2264451809e1142225c04f089511260278448889f013c22747df8f6e1f7a119c04d0465084e01d82128b4f1ee42d345a58f7216922d5c7b90b55168e3dc85a28b531ee42d4541f8f72507a3e9c5c70fa51f3e3da87ce816b00dc05a40b3806e02ca0fbc63f03ed106631e8418824300e409040cb8092032a067c049019d19fe31d867e826f012c09b4139809604e209ec04b027904ee025813a819b012406640c78092031a064c049019102de01b80b6826b012c09a46578c72195a32dc6390cb519f631d867c8cf718ec33d46798c7619e233bc63b0ced084601d8210843300ec10c42158076085210bc03b042d10b601e842c876f1eec1db46598c72196232ec6390cb91f463da87d08f9b1ed43e647cb8f6a1f2aa15c7b92855249e01d89268cab1b9432a50ab8dd642aaaa3c7b92a8d54460269510abb30f0caeb553daa7a1adaaebc17728fe50b23f5c7eb001d57563ba87a2aba756a416255d1818e024c04a86d4ab9f16640c255c9a0da46dc0ca9234ab831d4c08795c0ab87570c99786272661570e316862b27e9570636686cb013653daadcc6fb0cc956963a187a0a59f012402682d6845718ec11592cea9a31c0c2fa80bd28ea53441625587ab0e17bc2fa8cc0ab0f32e42f98ed0aafb1a6c3d055578dba080414454358bc2174c665541b8ef21c2c31d86932aad3c06780804f0acd1f6637f87690fb14c2e31f86cd042a0aba788c6310c663c4295ec47709ee135a8fec2f510e10e363b4876b1ded0e2e1c6838aa2bf506c9bf864328153ff63bc857d0f493c063bc85670ad2105c2254b138a0e14ba57ec18d03424242576c15b02b21e9256dc70b08fe13ba547c5090ea50e2e1c5807e94fb29f40d281a920cd29f691881a1220d281e3bd86a307161e8a4abd30b23d20c7c996492780ce007410a4919a26240e40ca910e922b454492a81c9257924168a29117032a413244ed2c524ba07248ac489b8032006c0c148898b061e82438c70b0e450e863858f00802f00ec01c8871002e0f9c1d083b92afa13461c983428743005c1f790ab10e200f432a83a11552) (ReplayFast.packedGroup 6 0x1d6c5e1977717961d545e387750eba2ed41c9869b0f4557debbb8bcb2bee1ae437a86ed17362f0c3ab875f178e2ed43ba87df0b9a1cb41ee83e907da1f3c5dc8bb7170216b42e2826511ae2f02afbd5f7178e1d64b1e55f7abee58f6b6a8bb4abef5ddc5e587cb29b62f04afb8bbd2ee20fb45db55f7abd22eecbbb8bcb0eea1d7c5e1872d0ba257dc47388cf2c7a2efcbbfc57d2af958f6bbb8bcb0eea1d7c5e195e92c7a2eec4a28bc4aee35ddc5e587750e5a55ac2fe85cd0bf62e045df8bc102525df44729770aefb1cbc394872d2b2655841a5853f06e215c43d247818f6e1e04bbdc3030ea55ddebbb87e5178d5ddebbb8bc30ebe2ed43f18bc90dce5deabbbc7e317925ddc394872d0dda1f2ca6d8bc10ba657dc474894d0caa148cabe8777178a1bec9b0577b8fc65b545e4577984ca553abbbd7770fc62f22bbbd5e917755dd61328b9aaee710ac32a57718b5a162c2e4847917755dbe0f5822cacab1d44ba99655076d510e37b9442aedb1d1c19d576b825210cc94757698ca614babb3c5070b0d5d9615a82b1040e09bc015563190da0884484888f069d1a6634c96310cfd5d8ebb1815b026e56642a483632ec15d8e08381092ec31e6c3a9575f863e080abaec109020e1d4ab63c08901ce522c0599725018e11fc38b96c6902f22ec40b575b82aa04d4a6294c10ea55d660ad8553026d5d5e07b811889871ae436384bc8977130c35f84baaeab12dc25786d4aea70c4413a83b6aea304541bc882191322082ba7c02f01be1fbaba6c1a1022d5d2e3cf84730d4a5d2c32e464f88e21ba4327574b8f3e13c637286a489d713ac2785749808e010c952574780f2161aba2c0730b0d0036095800d04455d0e236844eabf3120cafc57418e8a14b2b9fc6b90d8e12fab63c6f72d8d5cf60b28586ae77161c3bb87528c9f193c216573982161d4ab9bc0f7022d5bce08b96f312595cd60f78214ae670ccc090573186be0d4c3a9480d909e2032405c80b022d5cbe07c8195022d5cb604580b2ae57213c4105729868e079c11357278106030ab92c08901ce0322b91c74f0e860dbab90c255042954fe01e953eae3f143c2b4571da40247cc140905aae371d942b985cf0a794fd69fe93f50c2e4cc2b8cc50b0a5d5c5e2d886a6ae2b03ec095571381ae035498d5711810e0302b87c0e301b2452a8fac031006a00cc8fa570d86ae04ea346c7fd11da1a32b85c5d528715c263a387510ad10b0613382c0aacb11a4ab2570783ce080ab82c29d04255c0e133947d29060e92a68c22129a10c2e3dd830b28a55c0605081baadff0c4c1db56fd8ef624cab7dc0ed016d5be60ab813aadef03a406656f58e2208a433f56f39036209ab78c08b03055bbe38193609017202c40f56ed88f212a2b75c8e110615ba637a83d987b21f32b68c77b2da15b9e0828136adcb0bf41a5542d84ce50b2b71c30b0ea55b863888783088e19dab6fc2010ebe1922b6ec6b507515b6e1c096d986060cf2b6bc3bf125d5b063bd96c0adab0f743e656d384ce2542b68c3830f495b3e1c48ffcad9b1aac3e356cb86060e0c19d56c984d20ac2b63c2690da95b160bb83a6ad87080419256c187121e92b5fc7f10f8d5af623d870509b55aee387867ead7311e4aa556b784425512b5ad51d0da95ace3fb86b6ad6321dc44a837ead5f0f140ba9678ad5b1e0c3a956498e225922b55c6b10b155a3e3ae86e12d1d5aa6340886cad4f022401556a583be4b1ab51c301078a5992b50c7772d315a7e3bc9698ac571d74b15569d8e0251d2b4dc7752d31535e36f94d6ad330e4c3d2569782aa04d2b4ac305076d1f663ec94f910d95a4e3b8822110da5a46aad8348ad1f0f243e355678e0a559ab46c83d2a955a2e13283c32aa15a2605e870505815a1e1809544ad0b02f438292bcad0758dc29f5681825254eab3fc6d3056159f609487732a75135e23d80bd0e0a135ab3dc301074559e6a3f83a2acef056c09d567581da12f2b39c50104ce235ab38c47f0c0159be1288232acdb01d403c81e4acd7058c0f28075073955260bf817d076a5522b34c5070a59599eacb82e2accb05b41d15663860a0cf2b30c3af0309597e95681c323610a9615286d4acbb055c09a565b8de21972b2cc2ff074d595e13283a491a70c143a944fd91a613f2b2ac2770a15594e046948aaca3081c156564f8b6e163a33ec7770cf9593649f964b906e06dab24c44709d1591ea0f86bf29b559163be870f0fbd590e2d7816f285158f637686910f961e8429194568cfb1a4433e471391d2163233ec6770cfa1ae438995132c7a08b2b20c5090a5558fe0f78210ac7b07ac32b563b88221122b1cc5c30a12580cafa842b08e6161c0b08530ac6f236c39f56358a0e14aab19c253045958c60f9822cac5f040c1978120ac5b0414a62562b87961f1a20fc41f114e017ab14c6ed0f95589e28484270b8614aab12c5c50f9d588e474873eac431bb4a2b561f8122031ab0ec5830f49586e07e81348f3315c43cc5619820a585e0ac8134ac2b009c22556138afa1e82b08d56111c9583e0af8120ac1b535c2c748e3914a238ab05c10b062a00840c056098122033ab03c103024121ee3fe887b05c1535ea6b87c6ac0b092c11e8938ac0714242e1842b0a5520463f68810ac030fbc30355ff825e20943f7552d8dde54b2afec0910191)))) (q (q (ReplayFast.packedGroup 6 0xb84bf4887297735e545dc5829811260a2bb7c24d2edd58ee234963a81731af405c54cd88d25332a59c03b2965636e3be97b0b1b3070c0e29192b14f0c24c5356c985d25b2226bc5eb09ad635e3ba9532b1ab05d42c758d38a02512ac68c83d074d633e34d8f34b19b1e1433f5573858a1ad426d425b84b655cac65c255042161ae238986a8a4314843a958c98e0e350ac63c043028e1ffac62d42b0c09630e338844ab1831c2c39098bf8d7e13bac5ec71709d962ee3298214b173054c3ff58b78dd61c82c5ac0ef311562ce075961eb1631e7c20558af82ca0792c56c6b90d920ab2c55c7790add62a604c80970da9629e183802ab14b00a410958a38e1611fc37486d4b14350740be802ab13f0c041a7957b2a9d234e3dd88d2b13b1ba423f8adb05930b24075930ab1371d143d25455b05e03eca2a574580ee5d122d3c5a70b52143c3035449a892210c4a79474b1331a4c3d45889b11212e2c49d89303a5625e07495fcb12b143c2fc85a2b12721044a658918046009c28a81810b51623e1de83a2b11b03b4c45c08b2915622637b948b09755cde0a09736b10f157c09b588582b20d5c09a58838dca195ac1cc44930721132051c49f035e020c051588181a6431aa20c6ef2881028e06980a2852f0a5c36a4435899210d2400c03508ba2002c3fc46b00fd61f60ae81e4b0f7138cb9258799176017ac3bc3e90c0561d60b2987381da079215ac4732bd90aae15586c105695ce60869738ae33007c00d8013004a5c62c38c7850d495156a2a812aabdb0594af6586f86120cf2335c66b0e1a08bac36d8692ed20852c35c6530d4961a60b3879f0739619e21c880d08456196236844cb0c711cc2c354578422515c10a586181da02cac2fc53502756176076948ab0b7037c24e80a2886b115c21a58598a1216a2b00d6010199615e04180d30181615634d86e50e3d614ebae8136b0a30d8c1b58752b09f11ac224584d8112039c059584b81fa04dac24c35906a21d4ac23d72d01fe022cafc81828b4b14242d2584593d2279403f522181164882c21c011003201fac20c32d0ea560fe03980772ecd60f6bae98268827104c216441f808e103420f583b865a0852c1cc7110cf160de046808f0da960ae2a7982ab06b194c2165833899e071c06057b7849a5edac18c1c9057602fac17c1c92e2160260189808b05b020c24e80a4afa71bacbe9582b82b65b9ac14c0e729155c1e283856eabdb00dc076807e901b22b445b44df8bfa57b2168c4df09ca1b52164c2c905a21b52053c0a7101a5c1a08ac0f9063e0452147c28101490a1e14386ab051d609e0ad854f026d609602298238ffa22641bc58218ab2042409b581f820a5662c0ec6030c0e12242d4581b8472079c102581989c657f2c0bc5070afa14bab79c14101ee072c0cc96f2924b2494827819120b56006c0081a703223caac0ac2ad056603bc059580f8d9a18e431f980f016601d4077821505595ef6bf897bcb01f1b34c07581380960134b915811afee3f3c7fd83211ecd603e1599721056160363a6841b0a5d602e0a080f7025560264009807903e045ac02c0e73007022406358019f32063c79e57ff9ff6069c79c57fd807600dc15957fb8d9a1d3c31c863f05620ab4bdf97faae4318e431f9720aff70cf410a57f9828a5742bfbd7f71ed60c6c7b157f7863a0c7c7e957f59fc60c747b24f8183ce3e02bf9d7f3034606447af57f39ed606347cc57cfaf9e3cf40d08f6aaf9f068cbe757f18032018c05957cf834e3c92818c46b2f9d3e9681881931f495fbe0da97ed906e228abf5d4a900ca5efabf3c1552fcd5fa640780beafcf03f409057e5899213f2be3c6390c7e5f1abf1cf951f1e0c7c7af57e181c25742befc0b32fbb007c0904fbfa04a3efabedc3a72fb31ad42c857d78c7218fc12c8214afab173c280858cafa70bd439150238c5a408a7dfcfbb0c4e3efabe8c8ed0ff95f3e31d863d0a961132812c62b0c5a4092be6c96d12e201fabdfc0392f7d5f2e4a3943d07453dbebe58f4103423dbabe5c1a503523c92be4d7c91f823d040d0818f1ede5eac7d057c9af923cbc0c981a51e565eac79257c9835206740d78f8b2f563d82be3c25704295f163af864306495f0e7d88fab063e3d82be0c2e90e3d5efe07f97bd811653dabddc8eb2abe0e8a73dc47b0b1d237e2ec8e7a8af30df446f8578a8af1bc4a2b57b982b6154c09c4563891213ba2adc55b0ac61d4abdbc1eb04215ed6077948aae371404b8d57b382ba0482bd8c67f2c6619dabd7c65d04b2515abd6c6c90d821a7c39051f3a59a42c40ca91f2af570584a5457a9a1d64df414093b8af4f03bc25e57a58dd203b425f57a381d2587aa80c7512a015e86369827504ee5072bcfc5010b255e561f4979517955e36bc687c6af3b15f4b4f579b8e0e1a4c38e57998c761e0cbcb482f8a5e12cc2964815902a20ba1ebc6e707ae1f32bcbc5070ea5535eaf385b529ad1c9eab687258e4e1ae43924afd8c662bf2bcac7e329e62f22bc9c157026d201617e877310095e2622396e12f1215bc33f959904a6009411657918252497abc7c15902755e364578934aa0316ac2479500af17143c2b25789888e1e0c2b257878ef65b8e3dd96e2af0b1c24a8a5783a8d2553abc0c25904315ddeb0787a4aee30f743e7563d88e210b2afbd5f71792) (q (ReplayFast.packedGroup 6 0x683617783f6b417055409c56e586ee5b92cdad9b53329682613399fcb40f099c36c99fcad5b18ecb565a05a8d224baca7c70b31395f663dd83b70e9e628ab40c3010f6205dccee994f2fb15846b089680b25317ec24499293335680e083813cb3fb67f4aa75a01878667feb4599fdaaa61f1acc9c707332567ee4408324b3f31ba426059f7888a19facfac441083167ce0b181e4898300f401b84c0ad5b143cb5659f187826372cf7c221113e564c1a459ed8d023f62cf5c02503015aae49d89352b0a2384b5559e9aeba04f2c8ad91511b15b36a1e87f12d9a553acf3d4dd29cb539443654d184c65342cf2d725097d664e3729992b387099cce157d9afb20ea2cf1c1290bce05bca9d96110b1967863d9826524ab11dc92a59df84a608caa39c6b50d6251cc4a859dd860205dc35959db8dba200acecc2ef2bb9675e17995dcb3ab022cc3059d385fe0c9ace8c3dd28f1673e10096df11f323e419357cb8e0205b42fa97cb26c154de1779536b39b5fb40dc59cb8df651c2ce4d8a90301671e10098deb38b51a447959c38e0a11dc489596788f6659ace0c6c9056166fe37582aeb1f763e4c7d85a2b37b1bac15859578c66655acddc6fb2a3566e60bb947f285966de07480c8b2ab18e4a59833a8deb0c34caa43e18dea0f843e6550f88ee1c14a8757fd8da6123424797fd005566d636399a8b36702d4c87808f0b5166c6c8f8722b35f17e4bc259ad8efe1d4acd5c6e70f9523761a5888f911e2372cd4c50f0bf216aacd3d8950d8e6652cd2c03b00720d02cd1c2790da96686110951ab2fb65f4cc7599f85b25772a32d4652bc166763868270b1d71c34c75589db13a5772ccdc5fb2ad56666c518600b32f05b4b8159958bf25452cc9c68f0e41664605e85f12361663e3749940b31b11fc25e418bb152062acc5c1ad2101662601e803b0cb9661e074930ab30b018c0155983890612facc0c6330dfa11ec48d4885910a2502cbfc7490e9a628acbed82909d965eec1b80b4b2f301d43525977a1d20a049bd5505aa0a65d63658752aa0b0c1ca825973b14e1d4acb8c17702da30c2b8fc7792e3d65be23287feb2db065485246778eee19dacb5c477123565a60e491b2b2cf1c1448d4859809a013c33f422384462164415596580fa08bacb1c1eb045d65860dc8327110220caad9c027005256cacafd73903016576a75886cb2b718cc37e891ab2b3143c3a959578dfa244acaac30f0055654e35a83a4b2a3063c49257db91c251a4bed594f913e16443589584b29b05d466654ed857e53b4332594b8e1e1df433c5949ab525a22359c7b311ca23acac2955f0d660ea2a25c1772895651e01d8037055565160b68177185d650e01180270301650623f84be83175ce40c5549f8dd2527ac9fd31f2306070c93f428b81421b8c145593da42e43a40d09332a4ab1b8c48d5151a2a2073c92a593ba4b6073c8ab5939a29e494c0e79334b10b0414c425937835a06bc9995935a2b249740e79356b1b3636494b81c7224563660e281c323354a36946932d24a2073c8a6528db1b24a340e39120b26746dc8f481cf221d64c68539039039e41b2c97c26d060a0f541db592d838e447ac95d7a12a020edac94c7450b55649e66c8c8d044231c2256c4ad096a1b52c92d2e32656063c86e59238346069c834592188f21642c0ad83701650acec0a808b0565647e07780b6b23b1a443bb8678b237466499981c3252953f601194fc888b013c222802aa81f10cca07591982b604daa89d513046152fea5f95990add645ea89822eaf5f1974bd78210b22b513ca8d591388fe1ba456d9829097d644623c86b71236557c473942eb21f022c05a590d85e6642e3758722b213099c180822106920afcc83d4d3111559461359650b20b024c1db570dae1a04ec0aa833cb2070c040bb850128e659eac80c1f931f963fe24186e92a9163f636c875b0c9154163a883092a0a16aac7dc48f005563e628a848d0b4553d624194f4b1ef11ecb599688b1eb1bacc79c26d055963c6c739752b1df1b6c318820104c60f1c489885f28755a46110969131db1a0c43655b7ab6e572ac75c2690dd61b52c74c46d089123be375848911dd624e38185f5017a624c9b058e7804200940c1560d88f216d4b0658e58f6611e40ba891b0b1e1be42e687deb1c702841e390b0b1c30bfc1de9664aef30bfc1dd9778b1bf1d7c450889f0f5622043248793064961b612f986c8af3054c2bc573b8c765ceaaa4c7bb2a9152e631994b8a91f18cca47441f88aa107a053c239014d5fee35d97faaea3052cba846998e8e1a62a14c5bd285151560e49454b063021cc1854498be6512246fc5d311bd603e35d980eaeb703f4bad574b84be5d2ab18c7712c615abe2dc96ae91c717b44714f4d8d763d32c6ec3012ef1636e38798da822b052c08a428f81ba0a3ac19c0d9306519ae129866ab05b0364c165891891a6242bdec0372f795d360a4974caebf090cbaf56858bbe5a12c35c25930d5630e23698c2b1770964c5d5719823a5c62c1dc2573075612e0aa984ab0d3097cc34583588e260d257ec6fd15f95bd63c296f4ae4f034cb93570584aa5c12b89c0d92e255c3e072970eae1b0564b8656058ed25812b4ec5f52d3924e63b48938925b0504496492b8ed224aa165c24f059553763d994dc91ff00e447f57e981ae) (ReplayFast.packedGroup 6 0x6b3e3b585f326c16b363408afcb35304a4c4f54e78ede539acb9c7b90d96123ccb959758f7265d42d555058f72143c2fc877f2a0a66a2d65c76926c167be3b899eeacb30ef40ba9658b59317ac2c746a78e721cac398873b0d4d12ae13383a4894b12ac35484a4b58f18ec31c86a4b58b24f4d61c7ab2dbd6b0636d875b0b6a1f1acedc6310f660994ced55a988f6200a20ac67f0cf21054c7442bfb4960884ad482beb57f097c1ce5abd84b2084ad5dc11d021d02c6c1b80b0ac9b5934b475ab9a312070c94254e78dfa539ad5bc5c10dbe58aa888c31d2221081e1ea8206b2b31ee4cac48a58e7a1ccc452958ab56b04441935ab3807600e419f4207860a669410355738e0a02f42ef95728407090416e887710961ffc003820290af011442b44d78f66135aa9cc7092a716a661e285bf33f9693e0bb96c50e7a16322c9c50102ee164aa3ec16d0b8257c226bc5eb02ee11ecd4c88a111ce135cb6941e18bbe078227cc6310db6693c95e41e182ee11eca3e81e11142239cd5944d78e7a164a0f0c1e1017a1c1423d82670f66534c4679aa32d120b1426b823b09f25f82a3ec17708f651f441d9507287a6ace2c9873d2b155e861da97a0840f081cc975ab187862ecad57c6ff0cc56a8e3189aa2b55b120c374990d0e4612f404697b4ad931bacb6459c38f66670a13ec26302da0f041d241e9848209f40f48202b55705b41d359918ae6664276dc5df1db56aa638584e8b54f0a3406e8288b54b0f9cbca5aa38dba559ad50c0ff03016a7e1e08d1ab53b15cc2a05a9b993e0f9c638539ba76e466415d939aadeb098ca185649b44e111cb2496f502665472d4cc26732cd1ace3598592b52f1a943925a9382ea3102cf2c8c310696456c8a8542ad071ecc18081290ee65a0a0ebc12903ad5f4622197b0af6f0f1462157898e1a527a74ec4890b553a6e3889788840f0ed4aa482b3040e540a744c71b0da939fe374999c9ce703a40634e6792865bba711c2f31b0b1a6c3924d298e1255fa345d7d10d15326e38a84e897ff13a445fc46b0899210e6948e9b10863a245ff85c3117e399a5ffcd291d36210c7449a971cce57e45ff8e730bf65eda5ffda971cce1ba44218e89090650acafc8bff1a523a6c2df8c9b098a67943f18e9d07da6a4c2fc8e232a42361473f8129017a44b2d4bcd291d3622fed4988be9d3312242fd85a29d2302440c04d29908668a474448bf9b0a1f8c74e8709117e1f9c74c48bf8dbe16ec3d688431d12326cc6b85fb2afe39cc748968508ee1c14318875b1196234440188bf0fe2098413194630f8e34a404e83b9352b0bcccde5a938fc60fbc74e484390863a74d498e6708f216bc64d85d50fc63a6ca2d856d17fe34a41dc816f2c865bac2c74843b526399c2d78842aaff1b94abf5a93abd23a6c2d887e31d3a210e1f783ed1b0a388c4218bfeb52315f43004843993617540ef816f352623ac42181d303a202f40949a90b527163c2c6847b0a026a4673f84df1ce55dfe3bc977eaf6f1f8c74e41878a0e061a7c0c02503110b1e12781f1058e08b226dc8cf09b5215e11c8f80801b20a442b800c85370a6cbdb5a8f827604d43bc975cb51b0a7cc5a5a8b82ba52a2d44d09b035e477a460c0a10dc62302cfcc48333f1580eafc86392c7252f4b015a87aa9a21b2d42c0b5321e09dc1db5a83803e6a060398120ac471ec4afd85012c4567eeb4783c9040267ec49d45e38a02178caf05a758b7a05d423c9a750b1e185c0db4e7b82ea16cc2e88e7aaddb16dcb765a7f883604442985a7d88f2246acaac74f32a966763dd999cb4f71ed4bbd54a18f725282c9bc1a1326d527e3dc949eb063035cc185a1d8ed66872b56c7b92d5966ee3b499bab4f31ba4cc656df8dba5b7ab6ac6e72da960ee0f7983ab04b00ccc125a3385ca68cad3bd68d2aa169d623c85af094d47b636e96df040247b2d39c6e90e3d69c634795f4b4df0ef41e08d0c94fb29f49ab91e9035e429acf7c30133de692aa70c26729c2692ad36c6e50d1e699ad35d68534d323444515a678e0e1c72bbac2672ee969960ef816d0bbe5374a41947cb293099cca49a4ab4031b84d005a638776357ad30c7093219697e12a840ab4bb60dc17997b4b4b70c040de83a8b4b302f42ef915ab3131bb4cc45a5785e60f6c10798ac8cb31a3c32c57ed82da6944bf69428b4ab1fe4a1d5a538d026882d28c3012cc9693e23b953cb49b1fdc1625a4b860256d2d13c783344d68e60fc9a38b493104421656dda87a541cb6e57c18dd61c34be05a478e1613b292ac70124a95ad638596b4b48b0114021834eb11f05d4c4756ddadba164acb5c6df32d5690e31886db0f661c0c133891ab4831d5c180837704025de41dd99fb113d68fe2378530a8cb687c2f49464b47b332c0948ef2b47717b42c75a398d021d5c36d8648b46f54dc1fb5a3585e662b6c56990cb46709a41565a31a99a15aad17d55f129e228c47485010bca4d843568592b45b15a43c194ccb4571c3416b592182ea16dcc905a298dce536ad13c4470add689610086dd31bd688e3859538b4431b9c7ec5a1f8e0217a49b05a1d8e0217bc9b05a118e066842d0dda13081551263819448b43309a416b5a178d7e1b1c38f564bac96228ad0ac3bd1ad1684e03a807307391e663408798b4231c046cd467b8e0e19ead07c70d07ed))) (q (ReplayFast.packedGroup 6 0x3d8c1a383771c22598cb4b97bf1efe3dd40d38f269ea318ec31f8f63046a6c94366874f1fbe3fb41fd84031fc60edc7d698b31ea26c1c66f81c318863de40d196971ec96c1e7d68fe3364a3f7c7b187430e9e1e94c0f82f31ef26ca40e1833b360e3f227f6c78b0f261e547f69b2d1fd16d2e3a786cd076e6c945ef9663135a5efabfac3172fd65fd2da4cf7f068e3f8ada3cf63368b0adc1fb5b3f8eb66cfada1c3c5187d404e7fd90210f2a6cac2399012b6830adc1cf83f6b67f1b64d4c5b3b9fa62ecac84c7710dfe642278dcf1b1cb608846de5b2395822dbc1108a6a9eef097c3a18f77363d6c767f4862b1f5954267e98d5f17660f146974fd39fa63a8c1e68c049fa70f0c1e08c449ec73f4c2b69b231fa65b542b69509360a5f9c1fd86bb0f9616b41dc863f28b618e410b83e507fa0fac7b18d0d1ad6377c5ef8c8104fa05b4451883703be6c740db4f639fa615b41fe96d52a126c14bf3863f28b618e410b97c336763d8cd9ecc3903be3352d9dcfd328b62eccd9cc1df18b93d8e1f58fd30ada542434083b90c7e516c31c96d5042e0f9436e9b3704025b7c6028d8b1ec623f413181a12a6b219c14655098d861aeca84500da01a54d2d9bd6df338a5de2d9ac0ef3667610ca455b31b6162f7ad97ca31146a2b32d96c473365556f6ade8f5f8342063c7af5b2b84ba6b1ad94c6390c7e6bead93c0a128b93f4e7e99b258d861aec1ff8722b6471b0c35d84050e456c86be382acab476c84ad154df8d9a1aeca6f5b2187920f0c6ef5b15a15628c27d7cf2f1f5e0a047d559858c7e18f40359984b623094c1174f939f1e3e4c1408f2aab7b56f47b04fd39fa6100cd8f581382ae07927e9cfd31fdf0fecd8f4f399fde3f3c1408f38a01b090c1238fcc859718ec31f82ca9fa76c84c099b150e9a1d3c31c833b07ca102cd8882f705e60bbc17c8fd31aae357c5188d0d19f234bc36c981104ce0efc0aa9ad1204255b42d6953f08e614aa7e9c40b36220f94d909813068a4034c0880393096055429a956d08a615ec7e983c907763a8a7e9cfd31ff6404c12187950af14036d90874f0676385c6ef83c31f6a18b48065b218c7218fcd8f825505e6084ad64c47b35916c7e36186bb0e455c8e1ed840aaa235444b91437bacce0dead8ec6cd0d7602741578faf1f565f0c1408d0cb63718ec31e855308996c6636186bb0e3d6c5e5b6868316e96c563409b138d861aec38e5b118c7618fc1659722b61f1dbcb115b0d8d761f32d85cbb3040230e2ba8c31f2ea16c263b78664b60f0c6c6405b05ae460facd805b0385fe0efc1925b0184a65442d7dc25504256b6618e831f26f567de5ba87e716f562fe2e184832d671ba425c5413ad6618b43159412ad674d4c313934eac53385470586831c21584636086c90e3d06d641b81b4845300a4114844aa97f1ae4c5f546d93420f1c54b430b8a0e0c2aa29c6f528a52d0e4a2890315f92b3635086a300fd29de0c281810a120084c7d44c7a82e46cc266941080c30124030804f09d601840318019159229dc2638aeb0fc62b94a2d89ff12fa522caf48ac709ee51b253bc5dd15d6131e03084c68c8b1dfc28794be8bff1224d6c44c780ca01a4c6b85870efe141ca5f40618bfe2b4c2b884c71592018457286ed158e11e42d885cd009a1f9c3f18adf15d615f4ae583ed159a210c4e18aa5123e1dbcb0845ff80c22b942638ac90bf66c02030c6e70f9616b42638ac90e16013c02484ed0a3225f4d7d85ff15b2131c56486ed158e0124385804f09da122456986cb08ea0194026801b0032018400e806700d219142c386a50a9a67da322c6db0dce18c43da804d2b9615f4bb088430f9a1c8c56682fb07720b643b7891f2c46239c3af88c310c629dc1f089ff01425bb432282868ddb1c2c027804908fe13b22ffc5ff0caa148cb1445ff95be131c564806500d2161c2fe87e515d5131e00e8067098e17fc57286ed2c52148c32e945b2daa08422ffc01d0fce1f8c56f8aeb0eea1c2434d86e530aa195c5a187a2898f17fc57284c70fce2b7a263cad90bfe2b9436c87ad0c62013c02680492b96210c37e9b010e120fb41f7990d154a270c52289ff017a0884131917322e20b1426396b2b6031f8c57545ff8bfe2bacd7fc6e70e1255c43e645ff8bfe1f9456f45ff8faa13142be9a290bfd6bf6387877d10b16bee38586bf0e396be623584e8b5ef1a4c33b56f58dc25bd2d7ac5011202241ca8388db0bc6187429e54bf8096013c2b748118e8e52fa060c81101816bce4368842b5e30b94157430d8f0e0c343a95aefa9ee24cad76c0b3016e1bacc1b5aeb865e5e62d74c347044d5a5e07e9696b0ff013cc3f44c18da61b0426059f588fe1094cfa5ae7b5ce33242f08f0cb5cf174c2ea8cdeac970f04050964b2cad6b96aa299070589075e18081d6a907520c0e85ae38baa51fac47c2ff311d595e1e09656b5c3251ca1e89491102252c43187ab0dba099417f83bb0ebe0804b6f955105120c94d5383270c9a118412495ccb2a7654ca40564f88f2593a161c1bf24990af616186af05790afe37f82beb45f1dacd17592184ca0f043d899210dc61ce4c885adf8dc20f343e35add84c650ead6dc22104ce1fcad6cc71509e517962f28501345e5b741d4894735af1abc9b05ad5b39a0e9ad69c5090b556b4617f875d33f9) (q (ReplayFast.packedGroup 6 0x18e41f19829067e5a5c7b58f091e4e301461c8bb31eae1d6cd0085ad2a8d3c9e7b382e5077218e47938ca119aa317418086d90eb609947d7819333f93c9e0b68d2f1f5e06f40c78f269eeb0b9454f8f3d1ece3c6c36686bb1ee93c6e1dc863903f20f9c78d8f7907b6377c7058c8117be63f4ce29a509ef31b0c31c86bb0c7e6af438f4f679e7a2a7c22982e51c2e0f9c1ed8ea3188a357c7b398291ef233840b68f931e560ff419c95bc9ef32a7c7bc8f679ec61b0c3668f669e6f0b5c79b871e9ef3114c79e8e1705ca2a7c1ed86cd0d864b3cd92874f0c7218fc7b5833f357a6c6279eca9f1ec61b0c3668f3d1ecf0b5c79b9b189e7b0b942298a9f1e7a3d9c18b816b07721b3431c86bb07ce3c6c7518e97180a0f8c650875d0db205bc74795470b5a1f1c49e87ab0c9207e47bac2af309a5774b924f3d862e1b343618a9f259e6c947b1863b0c7e3cf4bf38f0905ae08c479b807929523c6c7d44f099ed60b4c7844f6b807218fc31e809101fe00aa79ecf67062e2a7cd9287431e7a5f5c1f38f1b0f4640041bb8ea09e7b0b94d9297e3075e301465083fd1e793d9e18b86cd0d862a7c22982e51ec61aec1cf83e336325f5c79b9af105ae6134ceb97249eaf65c4ca68b989ea305dc2ea85b12cf13c6e35d99ec953f0b947b18a9f07a20fda54fcf1b08a636fc31c8db30db21d6c17283b919f22f2c2df8a9f1ad60f3ccff8d8a9e670994cfe4a9f9e3633e42298dbf0c7236cc3ad8bcb0b7e6b7c49e87ab0d861aecb6f86810e3d114e17283dd28b63c6cd9286390c7e085c54f8fcf08a63ccc7a7cdb3040233e2799ca9f364a0b941fe8fb10c72516c31f82171f9e114cd8583fb364a516c7b186c30d9a688479b82d730523ce4d9c445385ca1aec1e984530f952a7e35d87cb05ca0f4c172845305fa0ddc1dc83fb07fa18fca2d8639042e6c947b187430d861b341fb8a9f0d023cdc16b98291e66357462e8bb30f4a149479ec1df2f853cce31c8faf1e7a3a5c602875f0dba0804ce781a11e653cf631c9b3736793cde31d863f16df094c1184a9f8d763f62229c2e50b5a516c1dc8ddf1a1a0c0413283fb07fa553c5ef8c81114605b441b8453013a077c0db445399022f7ca2d8d0d0c7e18e410b81df1f5d0b9678d8b6f05ca114c3a786cd076e6c947fd8a9f06ee3d8c3a1863b0c7e0f9c11a8dbd0f4a3f8cc0f8f4e953f3d8cd928a9f07ce35aa54fc74f1ff618ec19d833d29123d42229db251ec61d3c7ba8f7f08a65a5c19e44539e6e3dd47bf8f631ad6377c64082ef1fe6114c07080d701ba3ed47ab8f3d02ae5be4b928135020a3e64a228f6688a76c947fd8f371ad63dd47bf82ef1fe6091c229887705c1114ed928ffb1ad60bbc7f982471ec65a5c7b5814b153e2a6c31c8895103a3de43ff837f2042114c3c59ac7023201e407a81349ef32a6c70586850ffd3dd679b9b251ff63d8c3a1874f0c7218ec31f83471fc608c4a448253067640843d196289e6f6c947fd8f630c7618fc18b83731e6e3f8c118823505a65214a4480791eae3fccc08961b1efe3dd4a548f989eeb021c0e497e89e6f6c947fd8377062e3d8c31c863f068e3dfc79b813500f2055410a97f69e6f0c5cd928ffb0e8618e431d863f0c7a03f408297f71f325f5c10a902100fa1984803844b089a6c6ca2287a719be3c340bb8ea085cb0b9478d9b0d1e6e0f9c7b8cf651c2e377c1e28bde9ecf05dc7014f659eca0f2c1de8ea29ecb31141df8c049e6f36fc6b583cb179536e6ad18ea334c6385a172cf1b364a1d3c19d82e50d7636e479b8f65078a0f043e68d5e9ecb3d9467c83cd2daa36fa7b2c6bb07ce34bc3e68fd29e6f3cdc60283e717953cde6dc9ab10d761f346224db99ec618ecd92874f0676522419e9ab30d861b3435d863f0c7a516c10582f305625fec1db8db905ae022408e802a9e133e447b883471f2936e66df8d8b078a2f2a172cf630c76522436186cd0c7218fc033804914d6084c17282d696df18ecd868f1d1e3636e4d928f630e9e3cdc7fd8b6f1e120cf4caa8f51ad2e6d227a7c3471efd3c2631d8d590c723c4c31f8217201238425b7c63b19b66c947fd874f07ce210c5b68b6f1ec61b0c36686390d7618fc31e82e5055a0ac4a448fe305ae0d1cb9280891efe00acb4b8105067a3e6410a817700f23c24a22813a9e6f18ec1f39b4310853c6e31d863f1ec60adc11a9b250d9a1d3c35d9b471e363d3c7ee8f511fc6102c1db8f671e6e0ac407698af364a3f7c3a786cd076e5fd43a187a51fd21e545bb8e152f7e598a79bdb251fbe1d0cc468f37050606cc0d68feb1eca14943d28fe90f2a35727b3c74f0d9a0edc7f18fdd364a3f7c35d8f6705625fd4da54f67b11a2ecc1418f369ea318e431f83af079e0f441fe8f91042e3f24d988fad031a064c7b28feb0a4a6c727a7cf1b368e18e431d863f04423c4c7a883af079e0f441fe8e11187e085c6ac82011f9a3eac7c782bb031e3d3cc148f329ea318ec7b182b736466c94366874f0d761f3420583b71e3a5e8c61f8f511fe60aec7ab4f51b64a1d3c31d83cb079a38446ac833b04165fea78ddb47056e6c947b187430d9a1d3c35d863b1ea26c8c11083fb08061f341db8f1d187e3d9c1a38f751e361e94c0f82f31efe0f346ac4f679ff63ec40d197ff2f7e3d9a7bac63b187e1d3c36683b7364a) (ReplayFast.packedGroup 6 0x560aa6cc03900760f3ca2c4659807600f432c4b4d807a1954ae58b4ca96f0f6c49454b585fa408aa11c1810b4d507e1c987a2a04b28accc48a188adf5a3c7879436826f04dc3f1920d204a508c2b783eb026e507c00b83e70dd22b8c58183c12fda2772855c03700762bc456883d331c54096855803d0ade00e4c0b83eb026e28ac4fb8a0b331257a481090250eda28645018a1113e618c43af82fd2c4551ae3ad94d6a01300e401b9009163a478401c803732a1508e09b87e3241a2682a0fc7e31575409601c803b2049503e3738722a80f086cae5536f8eee1a4c3d0520d8dce54da882d5cb143d2cc602195fe95f35f14a1b48eb888e1a922b7c8eb0ade04dc168902115f22bfc59e899b0db615b4a2d83b907a6289456e80a104ca517257cc7e5026d23ae09b82d133121f945a8456f826e57a4168c7e50fc62dc209bc3ef026e0b44584856f33ed0c2e0368039007a01c4185456f80da00e401e80710b920c2e29997670a610b461f79b15026e2dd4036806f26de2dec1688abf2daa2a741ce83770add0b461f792b116ba48345a3936f16f616bc23c9b15215604dc5ba806d006e01bc03882d111ca23acab0955f0616141c59885870ae65c6c217942313521a94d8b80a122090c2e3da82e500da00e401e80710a5e161c185878713522ba43a99a7b34de09940ba82fb074d0b46037806d00d601c416883ef0b1e0f9457c8ae8a6df0fbc9588b5d241a2d1c2da9b150dba04dc5ba875707ce2ba41e18f9504ca24d44709469285e26a2958c03b007a49ae372865ca41b0fbc810920d16f540862848039007a4082906c3ef026e1f9c5ba502587ba1342811c6312b21279628096372cf904de01e8039302e0fbc09b860313ca01b403589a903ca077c812413787de004c036803d0072605c09b89e5166201ac01b85090a6226a40f281df204a1664ae48129204540a6141936ea04b0fbc01e8039302e2cc44f2801300da04dc7e6902387d62afa800c06d007200f40389000a04317142985013a3ca428c0ca92c2a01300e401b95c4a0031d143bf85870a5d3feeaa586b5349d3fce36f960c9fdb07340e4925e9fd7456c0e5911a9fd300e401d91df1fcf4bfc19093249fc700e401e9ab31fbf1d442984fdd8e8a14c27e9c7510a5d3f362ed97909f1305dc7c3d7bb0b192cce094977c964305d40b789c09623479ccb692c4961b05b4b254af982ea26a2502d05b23c2063c8e649cf829e48324e6c5d7281d272e56b998915c5271e5559989157517be3708f328adf00dc01d998916ba26a410080a1215d0fd62e98af085a30b4403f83f50ade17bcc2289c709121734a0f87e313b9271e2ee89c68ce71e1c18199588bdf15bc168807f007200f42e683f50bde12242f0941f0bb62cc4c0b99f68bdf17842ef8b208adf0fd4168807f0ade17bc2e998448bdf0b4403f85d50adf0fd45a385e113991396181838135650b462e683f50092013c27282d1164651ac2448b490baa6112168c3f509ca0b44c2244e589ca15bc33989cb0bde2722339c5f30bea2c322b7c04f009617343c3856f0a1e17a62f485ed0bea2c422f4c9c90bd2273a272c04f00921734a3584890bc2174c4e742d1809e012c2e685eb0be22d24599878729b1032e06586e901965d2437282d12552011493a867301961b94a59926b09ca41fc24e8a0515f20a0432192810e364ac2339c6eb0195139606586eb008260a489742d1a53e08a62349a4881970104897804524ea0b4c020912f019603ac03a804524ea5d2411482330ce61392114c041225e032c03a8077008a49d4ba48f891f0e3f341688229045e52d47e7c095019d3f36020912f019603ac022927500ea5d2436481f1045e1396338872081975d24020912f1f12011493a8fcd01963e1c272930a8197032c011802101260254a5a996508953f36020912f008a0b4c93a4fc980ea01e4bee948a9f7714743a94fb18fc630127d5c2932ca53d8e3f18c029e7b3cf4a0484cd280d3cf626984cf2805213e204841b1e79079e01b863f0c7a3d8a02cd80d0811015e0f3805900ae216c42788ed044e606c1bb86889e7b1d342984223844604aa204cf3d08123ec42918fab0c5a40a27dcc089059e031a7d8d02508113eb607c98089f5718942044f75808e01147f344099e7a10247ba4fa984be52da7b3c4010f45102679e8f670e86549cd898f8f0f4a1024d8f4f678c7218f42378f67085925c6c0889709dc33b846a083c31ce13e6622c98b89f2b0f0c3e34f939ba637cc1e18d009f230574c394f8f8d861aecd9587229eff055cb734f799ec23f040d78f2e9ecf1b2c35d852302ca3d9a7bacfbb1f7e148c7b5c6211f813d9ec3984be9ec70124b534f3d8d861aec8118fb908061c8a79bc5b30b6216bc6084c09985e16ec6044f278b7a16fc75d4f1b8d761f2a784c0e903c9395e07699f2953f0b3cc594453808a08fc3fd42cb8d861aec165845336021c7a229c6bb2a6d0b96d8f82e507f63d8c55f8ac1364a1d0c3a786390c7e114c3d187a504ba1a8417982f900fe084c0b0833b3022373a229cf630d761f3472e863b1cae18e47289b250e9e18fc72d868320260bcc17b8d1d04260f2419d8dce85cb114c1fd82e488a71b343618a9f1ec61aec79b82e5153e3cf47b38f1b07ce0ff47ba8f670d9a1b0c54f92cf08a60b94d928f630e9e))))) (q (q (q (ReplayFast.packedGroup 6 0x643451544d186ee01bc09b8015068a08b417e875f0db26984268820123da1a0434198df3296692c42144d18db21d9c1bb806f026e00541a2822d05fa1d7c01c803d13fa5a444ad9a4b35a2287c44f85ad329623dc3cc8532831306244b68a9083130b4454e83ed14de125c54b803d0caa0fa400b8a8b14ea1ba4375875b14f613444f9402d892e0b4401b803b007a24a40168655002e1ba40c48a9d152e27cc5458a7b07da0fa43ad8a6f14ea13462dd9a008313125c00b86e9007a195401b803b12520b443ac818909a22dec51583e907762b8a268c2d109a20f244fe83e914611d6601b803b12520b441f68a3116ba2c2410098e31351062624b80170dd200f432a8037007624a409b801500de08b4ae58189157628f44fb8aab154e2ac4334c7ad04c61bfc24a418980de04dc00a822d2b9600f432a8037007624a424b818914c628ac5ab8b670cb30884ac0418985fa01bc09b8015045a572c01e8655006e00ec49482d10f5a062451889ed220a28641f482210cd24d7c3219392831301bc09b8015045a00f432a82d100da01ac01b803b00e20624abc8b4d14a60fa41108ad7217a4d7c14082be831300ec0378137002a08b4100875d05fa01b400981352b7e0dc420099fb0c4a4c02016c037007624a424b82d1026e01b4009801500de00b45ba8a91144a2dc41f683c9045a0e7455a92b116a2080409a95be805b125c4b48037007624a424b813700da004c00a806f0eb206241f6822d073a4ac41f4802d026a2b5c57189fd1546103e1e481fb840256fa0c4c037007624a41688a3103f60f941688037007624a4518849716f60f2401c8013002200f44d492b116ba0804c7191f3161262fc0c441fb892e0b445bd83c9026e29a4036806b002a00ec0378071045a2afc1ce837726e24e2c10082212af219645b6402d826e005401b803b12520fb40368013026a01bc1168497005a1f9c55d402d802204dc03580c7092e0ddc3b3802d145627b44d883bf35724e2c8c48fe90576100c9d4402d85fe1ecc01c8037005a00ec01e83bb2ef256fc86a93cb24123fe49c59189250a227c0fd82812b0a011404180f72752103c3f5840310325d34992496d892e25a63f38a96892f125c2b6495d92ba189c31591e292bb48a431691e492ab0fb41ce449787ba125a48dc1a1031a421a15fc267057d1ade3af96c2892f0ee435b813700d600e401b80130022005403783e907be125c3ba891b07f20fec1f683fd018e06043d287a3045a0c543408955137228e44ae8a7492ab01b40098135002204dc03580c70f7a00e401b803b12aa27044e589fd03be080448c95c903924aca4aac06f026e0054116801100d6031ccc48039006e255452989d112bb077c0b68919256e0aec95a495585fe1ecc2b886b70f6a04dc318875f366e19a44fb89b10c765914a4994bd0b9a13fcb418a0a92371adc3ba83e93312264c4b6897b12c60bfc36e891384023f2ca349778892f0f7c1dc830b0b5a1adc1f49989026e01b4035806f00e24084af489132f9a28e453a89f3150a125c53d8267364d244e00986b707d200448108189200257a4cc4891312aa0bfc4ad891b16a22bfc4ae8b3c92ab1ef401b803b13962b1456889fd04020284590908292371adccc4803705fe256c48d8af714322cdc37180a102ea3ca44aa491b92b61adc4b48a1112362bc24b4c95b05fe05d41d3895d344a280a4aec6310db625524adc13704ce09944f6495582ea0e9c45088a311d26392489c6b72bd240841f49989026e00b44b4899312aa266c4c0898d12f618c43af82ff0eca261c26f891313051d963b29622922707844ae46b785a25b5454e86b7146257a458489a933120b445ae82010dba04dc5348263006e00ec05083c731c60a341e9885f10ca408457488e1106e2314d3a8b46914b098c10083c72875132611094e687eb3cf48d091a30992467a168c3f50fc64ac45ab82d1002e1bac515891315c6536454b8201026e298c131803d0072605c59585d90ed6229458189a128da50ec733885e92270fd43f1803d00720b44c0b8b2b0bb21dac00b86eb14561f949588b57026e298c381895b005a4d844a39ae1287a2a5c2728abb33e22682452c3f50dd2005c16843f587ea229448986b712c61f8c35b90250db618c438187af0ada0ee41e989fd04ce64448108a1092370f041009a552ef12296489826333121f8c81083f50dc6246c4c98b370ada02841dc83d328ba272a1fad5e92042244c3818af113021b9cb6a856d0f9629ec1fa83b907a616b456282ff02ea22947c3491b8dba18c4810891304c61c0c3d7806d00d601bc0388a47131a5b542b684792f9a0ee41e9891b12f622844974a478dba18c4810891304c61c0c3d78a47149611e448d88e732425b54a798a7494975b545424a47abd2408413187030f5e0804c7783c7287611e442f9a052155244ecc48137007200f452996d50c6228e43af87e514ba15b41e98a4305fe568c81098172bd2293c5259623148d1ade17983df328d1266190831f21a9125e53d86db151512561e486df0c62080424c9437092a5a3c49e8863092e246a24ac495094254d435b449987921b7c47988fd1166244c433893b051a1264b474497892e0a32ad1c137007200f43b1876b14ba605c52555918b8667e2ac1c70735ed1966372865889a300e401d83b909a2) (ReplayFast.packedGroup 6 0xd420f49c1802211cc12e958885370ce414d49b9853a62d24d8c3cd07922f7a379d6e332bd131e024804f098e13ac37986030912691a4d4c16d0955264ea608fba931b4bdc8d781c925551bce26386f30092013c2e88507131a264a4d0c1bf2259264e3f187e50f962dca3e9c5070afa14b2379c6f30e16131a379c049009e131c276847f09122c2c5a485af13d2019403180490096079444d89ad03be22722e8c6b90d7e13b2263c9a1098e66ac5be44c793422c8c2638b0b09ee27a402485bb235a02f4535870d2a6e0bbc36092ce898f26a44d08b2313d2177c2e884830b4e1bcc5be89b1098e181c2cf898c8de7018c00d80190de61f4c4c99982936316fc4d649a993422ddc4d487e716f926a6d1485d0934317443f187e5134268a45b949a18fc626a42f085d1009e26c458f87012b062da43b489b92a6e299c05e96ef1296233c95e8b050a122684afc49b98ba21afc284898d0c0e168a4d8c01b00321f2c3e786bf07a6508a4d4d9ab13c126864c686069337127499f4993b51a576c0c094fb2915261e027804b0a1e261a4c6c04f009615f44c3c7790ad517a6027804b0a1e62aa2e8c06500c6079430285d10bd226344c389c8931b01240258983282e18b4c9a45d196922c8c2e88987898e260e312862126a1131e0278049098d260662b8c4f086631424bdda232bba1ba423f870b0c7a18ec2049865083613b4d3c97a71f7125a60089a232bba0974385847f15b613a4c4e80eb08da525c3a68743358e1604576856892c71c34a4486932f8255fca5944e789ce138436a4115831a04524adc54f2ced24a60ac98212e6204d409d85612eb9198e22b846321e9186e181866289ab1c042ee850108f6519429e861b09a91a5e34b95a691ef0224c304799802251da3acc5dd0ba23332331c7872f2d195ea9385868acb06f40964015802a310478585b71d89005600a85c10b6a30b2272c40d08aa108a268c49d051d130601780df0ff9125e01780d30fdd0c2e045859903050b463dd83052f3109c63c386050ac904de331890309a9029e9d99369270a0a14053406f8b7616f4622406d8ef2584a035c3bb04ca0bfc100875f0dba24f449d89350f56218c4409469286e0a24d53828d36060c9c1d38461048e06540a58fac807b00443a5956304e100ee06b80dd209500e61848340806f004403f825b04ba1e8a016c6e50d36195a00bc1950229005660785b91d71004e1ff8343067a09540f78212802300b400882fb35660fe4cd24011805a1394008803d0eb61b6409b8013002a00dc51e826733fa00b427280370026005c00883c3098227da01bc0150026004401e875b0db200dc1e18f32806f00540098011007a1d6c36c802d026e00dc01d80390f8e24d4a349a4b296e27b201cc013002e00441e284c112c500562d680150615004e00a80130072004200bc0150022004c00b80398fce2b7200bc02d007600e41a183db0772004401e875b0db2256c00b4015802a00b401d803907260d0c1ed895b07722aa417d8011007a1d6c36c801780d667f200ac06f026e005401694ef045a004401e875b0db2004c168803900762ba45218aa30eea0e4c3d1834312f61a041dc95cb002e210c374886d158a24042e096be807b004c01d803d00da49ac56b406d805a00dc01d94b7007600f4036865d092e005c5a844978fce0042036c06d0dca2862036c06d00221b943f38b5080db0b4403686e516b901b63ba802d29de00441e1806d07262aa43d182fb0d0256d4450944f092e21b4268449780de04dc00a802d29de08b45a6406d826e00ec01e926b14a501ae2d68fe2802753640164011805a536424b88f70026004451540138eb200b2008c49715c624a40368013026a2774008813700d6031c3cc8b03006e25a41fe89a1030202840b6908112db41ac0e1903692d325a424b802d0072004c008803b068610044d08181201125a624b8ae311ee00dc01d83b9055628ac1e089a09253139401648f785e60b6424b8799160604dc53182d116f600b451594d907da2b8c55d89a104c60f0414587f934951e66016803900761e641fd83ff0685005e24b80168f33125c37482d116f61c24391475987b6651a334c75d077e6822260c03700760fe41ff82aa892b1b4c25e41898a025a02038c31f25f900b624b82d100da01ac01e806f00e206242608655002e1ba4375802d068a0fb43cc8b7b146255e458487ad04c6125437f95c716d900b62608497002e1bac374803d0caa062401682d1026e01b4035801500de01c411695cb07c60fa45348b7b146255e4584866916d9130626083e911ed130616884c10eb20fb49588b5c8eb313040c4802d07721d644e387e715691d663ac8497026e4ac45ab8a5315ae5644d25899315ee557c4a09ab68eb3125c268875925622d5a3acc2fd25622b5c59b8f5113a113469588aaa898300b424b875909a21e640c4802d092e0b4457484c107c523de24b82d133ed1306133849705a22dec36c83b9006e00ec37582f313520abcd68849705a22dec2d685c109822c223ccc2d1026e29a41f68a3c89a306243af802d07720b4409b801500de0d1417e822d09a229a452e870906ee1e648f6990d13d91e66168813714d21a04341994b14b113460c4802d0772125c16884d116ea1d66d3083e289a3125c16899f7092e1c242688ae33482)) (q (ReplayFast.packedGroup 6 0x541254bc01135dd2a46008997295170044c3f4a858022514a53bc01114ed29be00897a0949f0044b24472780221c9a51dc0112d6927b6008992a8deb004437a49c7802263ea222c0110889260600898fe926f0044c53491d8022628212dc01104b5243e008965491330044a8042eb80220baa43ec0112a91215e0088f4c907f0044ae0438b80220e2a3f4c0112b11198e008947a8af30044ab645378022509a285c0112a3913d60089502899f0044a7f44cb8022142a20fc01129ed0fd6008941c86f70044a55428f80225232141c011295907f6008949680570044015407f802201fa053c7470f4902961fe840308020294a26966306861d1c18383092d321e8c0b282590d421a6cd5e86eb014e610c0c040a78022018c07699432ec9029620096d508060ff40ec816b01fe05747fe8f7f014e06040c183e507ce0fa41d997a306765dbcae580a50e4a1a6c0f29985050607f465d87e319710a0e47784890e1613b4d5e802930c907f63038283051e07f471e87e31c750a3e76987e31da10a0e6cd87e31b3907f609494491dce08842ed9274814b03fc053818107ce0f941fe840107660cec1f4949503060574201831730e602920e9c22114dd0296bb797a31ffa3dfc05c878b0e4a029402381d30506115c266911f22ee40fc8b581fd047a0dfc44c84c08507011c3c58ff7275a49f49c390cd22fe5d8411e8145068e00bc06993c708b2533a0e9d5cb098a1a8422781d3051e0dec14180d701ba411a1bdc23b048e4e3a141c37b21b24f3c7ff802f05065d8417193df10ee1164c63437b808e1a8434d84c50f1605141bf8897113221e4171827b357a00a430395f9085a0fd401a84550ff90a3e943907925223e0c123802f01ba0a0cbb082e3254e293c43b41d3808e1e2c0728457099a074c20f837b224240d47a3828f2ec2054c895441f8476091c8b6437b83fa011c3c5828f1e4640f48209761068e412429b8578851f00bc101c2832ba107f60a38145231e3d4cbb041d3a2464624821916f048e0514017958e814b5dbcae584c51ffa1c94350844f2f463dfc05c878b03a6080c0fe80e5014a401c94790e3272a4f34bb08043005e0d1c0a2893727e107f69f78203234e4a8406b90f327b20a0c0a296b105c5029626295cb01721e2c07287250d42113c0fe84cf014a4a9483b92710b320aec95181b32f290296101804101ca029479f90d7217e5d840a283470576198c51d887a814b0a0c05242038476091c9c640a5810600bc02080e505c621dc43a8807014a60b427a8409318e5744bb0814527b507f68b8918b208a449c11d834705060dea0e9d5cb1ffa3dfc39281fd0d42074c22780d922f907f639293bf0d42113a0e9d5cb01721e2c39286a1089e3fd49d5938524f6432cbb0823d008a0d1c0a2802f126e4f02053c01108023ff47bf815d01fe5b5420183fd0f160c5c0ec816b0046008400c80810122025c0458a850d721aec37286eb0dd22a2cb65976d2d321e8c28e88d30a4a149c34086a30d262b34c328a77046203442e885cd0c0e0b5c3ea81fd0406074c14793c3277e432c0d9849f014d0a3e1478a97207e1334866428f883e2a4488f918322ee40fc8bd89c722d5074e54e8aa308ae13342658aa71302074c41f8857051e18848b4428f84820b8c43b887510fa212c403890f123a07a414787e90c6e27b242bd03d208240d481d814510ad2a9e141827f20752a8e5538aa3050609fc85a4aa78c424f72551c24705c621dc43e8895121e0dfc3f481450f8a4a8a54eca191522500c9ec940d274243cc95084a103660d1c5f14a91883e44a48c6916722e646840a2845510ad2866141827f216d107e4c080bd19d233b45a18cf28407286420f802f15224a449f793cf272e465c9f49379028a0aec22a828104052a460178a91251e4f9c9bb9395279a46540a2845d05020aec1014a9188ae1334891918922c645bc0a2828110ad28669da93b3099a45e20fec0d103fa286454893b70c424ed2548c41f05024de4310937a943333ac6a28ba50b7e4e6a20fd07521ca435485e90b121c6051422b8347143107f60688ee1152207f4141827f215e41bc85c90b3216a42dc1238145006a107a0fec0d1152e41cc85690cb219a521c86890c9028a00cc0fe841f8936107a54bc28526d64d8c9ad936d26d249949b389c7847a127c0a289c6952334846a283c517492a2e5489abd0f512a1601080ff05622a2c5488a850f512a462938655357a1c92545c011012e026400c80211ffa03fc05c976d06765a643a783050a4a1b54b5a8a770e12181a158c2b104de09b40c04a858d366af253dc75b2b7129d63db99ac94df539ca7c9a1c94d318c43af82fd1eb1298e3a687450e9267a252ec5072eb529661e5964c94a71b24d56496392c65dba32bc1650cad19a617f8668949f011c7cc4a4b877e6b42523c7ad2de917963b585e490231d4440848578066215a521c75d33f5282e3b98a0a93fb1c2c4fe4a3d8dc23e5251cc5b31e4d10563638414861b18fc1864a318bce59f2288c51133e917fe2fd85fe8197010c06546458bf21912515c2f307a263d2512c7b33205287e3d898f694330904c124a11b152529a505c50133c5280e3d896aa93fb11fccbe49f78f063a6a4f9c3c12fd927b63d6996a93d31ebc92a49dd8ebe47b24e8c6bf2ff9272e3d89966938f) (q (ReplayFast.packedGroup 6 0x2f6cbbc8c00906b210c0ba8bd92ef22eb2419ce931bb65b7c69548318eee1a4caba95ac905b376c69586812dbe3a4a3e4cef91b763964a928ee88c9b1becd65464b8dd254dc6dd44a99f0e0e9439a9ad6894b0934cb143e18f6a1c1c37386d487b31e143888859149d0ace1ea82b2865319bca444323abf605d4c6841bb8dca1c8a0dcc6e310c6230c050946e82f71ec4d3e405589021062001c4cb083100061ec8323077200cc01884a507a20f3c000899f152a28a400183e515720bf402a8b5507c21d7c47c4055945200bc01980311a521a6cc6786e516f256547ec86fb14c2098c146885f10ca250c41b93610c3206ea001c6dd0dc62d54bb98b008003265c00086e1142e34a43f18a2e80030e7c32584a9006600c4326875d00021f1c49d98cf110225cc17e832680031d74001800100a601540178033006a00c4b15893d127624fc4618881106e0c9c19481bb03720bf41be81df112220b40bd96ed0fc634a4583464d9a521f8c54d44a98fc60fa4254464b805e00cc0188a1713222a24b47875d127624fc4408837064e06ec17e81df07ca3222252c3d906460ee40178031094a192c37b83db0f9219344bc8a73106258ac49f88370376077c4df48318db2388c56a464d87b20c8c252864b0dee0f6c3e4883112d6193444187ab14ae26443f1883890630f6419184a50c961bdc1ed87c9077220c40b5817502da20cc41a864d10fe2204a34893b2c561aacaa74835a8562a0a419c2ff136d20c60178031037220d441988310f562204a348a570c9a2a2443088f5319e29b2430c267146e1f8c1f78a9a8f930ee401780330062267c5708a9505fe21840dc87c9106a20cc35587ab11020f841938b5515522d042e18aae90c305b44ed47c9805e00c4d6a464b86460ee41f183930f92267c5708a2904ca1ba44308b790c96688c79a87a316362ae43bc8b291fb2074c530464b805e00cc01a86810d362d5436e864b2b5e0a32430c3ef14c223f44ed47c98f922184132826314820fbc3f18ae690c31b841c9802f00660a34430885f10c622cca34893d14ae1f1c39788670fc612a2433c7750f461a6caa78ad489535dcc5ad44a587b20c8c1dc802f006600c425483db094a2c04500897f15861b84132828d10ca20dc0dd81df138912960178033006a00c4252899f15c228a413286e3051a219441b88c5151912963e486df005e00cc3f184a5051a09941318ae707de2902252c7e3005e00d4018886110ca22cc41b88c514ae12943169701132220e669489a68f9325844fd87e3145e0fbc4f588fd135d12a61ec832307c60ee4017803509521f244cf8839094a13dcc86870b163520e60178031118e20e40dd81df13b51f2636f886714f61f1c3e487e30eba34a454d4867927a1eac4338e230f9119363ae864c8f9326443e48ad490cf295c36d83e115291f265aa8a890eba6adc442864c89532c0453c8ac30eba19343f18883160e1eac6948a5715e90c8ea2d83dd07a657a4cd587b5077200d4204802f006600c43e485c509522b3c561897914e627ec23c88c10dc62204b7688bd11c2247c56587790a0e3ff43a9837105f60c8a254c02f006a00c42548867150629e44f881750dc606e4cf296ec895300bc0198035131625fc4b084790dc60994146950b0951219e17f802f006600c44648867141d23260178033006a00c44648833118206e40ba8aee9193099417f8033006a00c44598881286e0c9c1918aa906e22bbc59a8ffd28762c9442f88c9128a2c3c34d9522951b06ec31684a48567083ca21826d0de20accc974a57806600d436c8aba943b1dd43d249d5811606024cbc6d914ae29ea433c17515526582354c2fd2d2519360198031077e674a2c8c3d310850f661ec8b3910ce68a45b243d990ce2d941ec89970b6e57a457d43d987b2265a1f0c033006a1d7c32643d990ce2d941ec83e1143a0f1cb6a8a8c87c3219c5b283d907c25ba442143e190ce2d941e083bd143a0f8454643d9805e00c44ea86ab0d520f644218175037220c447094690b222ac639e83a687b327541ec8a1d10ce2d9436e95f316950f664ea86d710ce0f645b24aa98e5e1cb4017803102ea06e4bed883093ab2aa4396802f006a2ac457d8479095222f447089d50b212ac643395e916c92abe0178035006210aca2090ef243e0a8c19c97af00420094d4094909553219c5b2802f006600d401889d5037220d43d588c30c9a5bb45a58afb2bde1724215944121de487c9768339295201ccaed49d582de275252bcf0f157d219e4338b150fc62dac1f783ed14ae2abc1f4884313aa69944cb48fd805e00c40b699cd1351219e554886715f61b7c47e893d10c600bc01980350b76230c25486b5051a2874555c70b321923f64338afb0b762aa453d87e70fc62d2c5b08d2916d5219e23f8aa9005e00ccceb8a1d0dc22aac2d6952d16962afc47e8867333e0a1a555d9d7143a1b84554802f006600d4d1195dd0d020b64143886110c622cc49e864b0f8e2d2c3aa977316c12aa65548b39005e00d45558ab115f61b7c23c84a9117a238455a8996957f00cc01a8abb8eb6193255ac3cd07960f1450e8a8d108664bc1f4816b13aa68ec5b54ab18e1600d42048997079a0f1450e951710852aae5548b390b72265a554c7e70fc62d845b585fb2aed00460088f76954700445664a9d8022) (ReplayFast.packedGroup 6 0x1a041dc96d528b60fb41fd897b1d2e34bc6ef86dd040268a4af496cf1f963a3c7368e8511c257ea4bdc56d07a620c442186332daa1da44bc8d611b0668a4af496cf0ebe36046bd96231afd25e62b683d31062210c31996d50dce516cd1495e92d9e21c446f864d12961eaca27896915fa348c730826313d125a66908dd32dbe39c247dc69b1c4263bca9b8d6c91f31a0434d8e9713ba1d7c1b896231ffa3a1226ad43d2a0e05d426a858d0d6a2ac22dbc96912f6653a05dc0bb1aae1f8c2db8d5491930c1c10945b78dce1f2c2b683d31a4e2eac2db85c51a9916de05d8d570ba616da05dc0bb07de33c205dc3ed1a2e315405d88c91aa61df438788f91a9a666c2fc8d411a921c1405e877302521364217867f04360fa4693826706026b9247cc8c91aa6315447c84df1a821c1405e83e907da345c69388fb04ce0c044a8821b2ba523e62c483ed1a2e0adc6a483e911f2349a464c3ed1a2e315405d8771044223246a4812912f235042fd8d4d07d2349c133830112a255ecb4349798dfe02f421984d8919331541f68d170176137c2fc8d411a9a02f4464897384421bfc13383012ba6254247dcd2718aa0fb468b830104ce02ec2e6877d0e1e19fc21788fb1a92137c2fc8d411a9a02f44a89a692d7923ee1f68d17056e02ec29a8773025225cc6a085fb1a9a23e647c81770c4a23ea4b9c705017a13624b5c773044210ccd7a94e691930fa469340bb91920fbc67883e91a4e099cb228d5304421dc4bc28d49017631546a681292c8e627c6aa83c5175516de0ba95e91a6a11e42db858f12c323a4115494d88f213524a1c48d152102ee37f8267142e286c1f68d1718aa1dc411083012da6228444f94d3289e564c16294e910da546c1a4834f0176092422d97f891fb1d4c295841b081123ee09485010bb6074441d95072bf6163469a85b12bd2355247ccd491a9a140467885db04ce235c464c3ed1a2d231e109838f34bd230683981c3207d22f637f99a0910b486418f937c910708b412882530f4521fe12c825f067d0bc617880c510cb174439148618fce3b1a41ac45f084520ce3f38efa85cf03141739a188faf68fc29647c98dce1c2438e473581f25d42389c00b06760c1c1164591876e5d4c3a78313147513562d998d484471afc36384af306e61820bcc0fb039205e205fc22b0ba61c4a006c5b30ba600342c784792bd2379a006c1750b21002e181833a801308ec0068813017e00240058222895311e42db858a88871404811443f8eda1de42be8ffd0a0e01b41b886810696048ca5c438d8456236c468843309a908ae3f1894d095220cc3e4838d0e6a08ac43f8d892b961a4cac185d30b121f541f28c712ede35e4b4e802d1b3636c4a0d8443087e688c301842d10c2365a39ac38d045620cc2e9894d0c9a36dc1f38842871b1f2441985d3129a193438193610ec21db43b588c11caa5b3c1c6422b8f9220cc2e9894d0c9a21bc3d7822b0e6a1c0c13393610e621db43b58e551c8a56dca0d86d72b5238ea39ac7350f921ddc3498833129a174c3eb93610eda20d23ebc7c90e6a572c10d86930eee08ac419888d0fae21946bc830116b20d22432c87f0f9121862d7915e8e6b08ac41985d3129a19344518e550eda4d8435783a9187908ae3e488330ba62534326822b343a21843bd8345118108ae39a87c90ef60d1441985d3129a19347728693045668449b088358ed622f239ac833129a228c2e9883510ca1c0c9b087350ed65b4c66048658f92571c41985d3129a193443248358f9220cc2e9894d0c9a506c41a886587d636da41ac8330ba6253432688a30e064d8439a958b02ea30f23e4c5d3129a1f9441987e311063a7c3268f1910ca20d43e493610e6a39644518cdd2da6231a441c8330fca1f8c41a83e51cb11f2638187010f9120d62e9894d0fca20cc3f188a30eda4d843578703106a36ea432c5d3129a1f9441987e311461dac9b086af0e0636ec1f58e59106b31041d483e71d3d0ea61808175075120ce37384a90f9520b60ba96568c971dacb7744a9905a174c2d6864b0747516c4a6864d114615b4b6a83b907a620c4421883507461cf425448318ada1b9c418482d8c96174c4a687e50c9a228c47d86e72daa15b4a2d83b907a620e44198865110669b44169a66910733d40ba83a490cb36d4421892f1c1920ce37385ad0c9a0adc1778fd90d0220cccc98864906715b41e996d528b620e41dc888310661cf40ba83a291075b542b6945b07720f4c419883902ea12a2432c6e72a6e36d2325c5d3129a1f9432688650c961f8c78c464b8ba625343f288650b12220c3b593610e061f8c32548838ba625343f28865114616243f188830eda4d84381864b8c96172a441ce591106687c39a8885118f0fac6dd488587ca3a7cd49958a910739643e4870326c2337439a96d307ca3a7a432c865110622143bb87e311831a4c45ec06d0f460e24722488590ca16b42e9894d0ed614049b086ad1109220e43285ad0ba625343b69361343e1ab438188830a02221648f88e52ac21ddcac18693085e1e842b8853c91071f8c43f8d9b2836369243fc69305de1c92432c5d3129a19342c488650eda4d84d0f887e90cb174c4a6864d0b1221943b59a1d26c221fe38187e31b6e3b941778867abba172a432c7e30ba625343268e5510c35b3c77b4839975e)))) (q (q (ReplayFast.packedGroup 6 0xb6c41896d50f1615b4cd585ad000212a4c6786e70d363f643e49a29088620b41dc9621083600b40fc88a1037205d4af48e352efe68bc71644438d36588420d802d03f266ac2d6856d0772110c6e39779114206e42e48e2e8887099434d9621083600b40fc99ab0b5a15b41dc878b0602553c450944f0372162c6b18dfd08860afa2c5c58b2bd236422c5d5e91d7a2bcc2c58eb68d5f12a4d1498cf074615b41dc96d528b6237c4918d051a2a1abc49749238746237c13382db09521a6c3e498cf335616b42b683b928b605d41d288a30d5e23a468e892300da344a46fc4a934520b6c373869b1fb2633c1d196d528b6338c6728cef311e1abe1d184a90d361f243738fd928b6557c4a788df0d5e099c67c876d12de4d8246fc8a1289e534c254869b0f921b9c7ec83a30f1615b441899ab0b5a00041dc96d528b625346868d59146633e43b886ff044267bc15f886d058a546c1b9837511bd2536aaf894f0dce12a434d8fd91062516c4a68cf30c9a25bed1485d319dd253644f959307460c043b69a452abe253c45084a90f1615b441899ab0b5a00041dc945b2dde25344b7840530aa1c2c2ee98c892df1a6cb1099ab12d3148c3d4494d8e061db4a2794d3044267bc15f886d313e0b14cdd824b028a237e06b845b2ba10b6e254869b0f921b9c7ec98cf074615b41dc883128b65dd416d8b9f17362ecc5d6876d34961c0c11099ef057e2284aaf989f06e20b64a69944f129e1e8cc2a82c5337619343bc870b09a614ec69e42dba8b61b9c254869b1fb215b41d19775319e0ee4b6a82db2a9e5de41808bcc85b712a434d87c90dce3f64c6783a30f1615b441899ab0b5a00041dc96d51142227ca27959311be25345e68bb517b225bc180876d044267bc15f886d33760d3cb0282db08b60514346494d8f1620c4b6a856d077266ac2d68001074612a4c6786e70d363f643e488a1289e237caaf894f113e220401681f905fe25a44a68bed0c9a5dfc2ec8be692d357dc5e283250c9a0dc42ec87a30ef22efa4a6c89f2b261e2c41896d50ada0ee4cd585ad00020e8c25498cf0dce1a6c7ec87c91142513c46f876d05fe6914aaf894f2dde162c6c284050f461de42ec8c228b170884cf782bf10da66ecb02837505b6162a46fcbf3187e26ac5e58bdf0ee21bfc11099ef057e0b6c436951b06e60dd42c5c45b0d1912a61d196d51062516c05d84a911be30e46198bd707da0fbc3e4977917d6162c5e148dfa8b602ec1d199ab0b5a15b4d1488df02ea20b445188e9129a635c2e683f90b1a163c28084792bd23ff4756494da8b602ec1d19a2911be20b4451883711d2228446184a90ada0ee4cd588f90b923b0247cc0a10dc669d246fc4a928b602ec1d196d510623c0c77f8dfb07da0fbc3e497791c8e369c2c5c68129c912a6a2d80bb074666ac41884a90b16237c2e49a291d69237e41883a328b602ec2b684a90b1609941dc96d50dce68a477f8dfb0c661becbbc88a110c667841458ed505b221c22c5c82d114623a42c595e91d7e174c4a6458b905a557c4a785d30c9912a613296d518662f5c31986fb345257a4bbc8c2b18162284371817a88870b646c243a387461a6cb10856d3356148c1fc87a8874715b41e98831108618ccb6a84a91e6a1f241d184431c523a5c6ef9a292bd201b43b8875f1d1e39b4b118e84888712a41d1856d07a620c442186fb0ed21ebc3738fd9335616b41dc96d528b668a4af4806d11be19344a58949128e218ca8384431bae2fec6c08d251d0e398c1009adc8887162c7328dd1088639822c5c4790b1614046918e7d1baa2fe4c778d7e87471f2479a99ab0b5a15b41e996d50e7a68a4af4806d12f21cdc23c88fb11be550c1d147379c320bf46e844a98ada0f4c4188843335616b4b6a945b0d0223e439e873707de0fac47d95e9345225a4326894b128e1eaca8384a912f2162c23c8e652dbe37424bccdd705fa387a254cba11a3e12a4692496991be24e61fc8ffc91f738a417e8dde8e6f23e417d945b2daa5e04340856d07a666ac3da87372d820fb41fd88fb127235846c18d8b34525b3c28c82010c06237c7ed976092731cdc2b683fb11f20becb6083ed0d0266ac3da851912f20b94bb048fb8ada0f4c1f6945b19ce25e4697473791f215b41e996d528b61cdc67e82fd1a1d1cde47c87370d0215b41e98831108618ccb6a88fb05fa35846ec86ff10da098cd1495e90dba2404a188dd708f2374247dc56d07a620c442196d50dce37045f08d6d345257a437f8e1f1c3211e447d48f98d0215b41e9883110860ee4b6a945b12d25b0490688f90f4a0dc449c897b2d2637044ee8e2092f735844ee8d829273343cb498ce691f325a4b608831241a1a042b683d310860ee4b6a945b0eea1de4d1495e911f2237c326894b0f56513c49c897b12fe5b7c687886d19cd25fe6b082211b8125ee710886d1b0525a64bd83eb12f60bbc2b683d30d0220c442196d50dce516cd14857d12fe237c438864d12961eaca27896915fa348c73e96df1ba925ee2b683d300c21a844bd85850af215b41e9857d34521a0441888432daa1b9ca2d897f11be1934438894b0f56513c4b48afd1c3a21b46bf497f8ada0f4c3cd883110860ee4b6a86e728b668a4af4857d10e223e4300953291f318cc7148d2f1bbe3a3c736877111f125ee2b683d30f36) (q (ReplayFast.packedGroup 6 0x224c32482c5109207a253cc303060a2f843a38b8709be2fe4094830705f60fbc5dc87e7180229cc44195cb0d0258c442144db844217c421984da94e71d1ca0f4a6d899e12f252ec7e71885295e5f887e317e51e1631d87852ef5222e31c86f10da900f63a7803c89b702f4382954535ca222c35a84da859f0b3cab44a4f829a05440a991de94831b1436784ec946f1b2c36184ec945f007c0634a29a13e0a049814a218ca66294c1a4a1b94ba612a50bd75d2f252856bb782530e25284e0df8fec941f44dc95b81c324712836012801f04f107d63a981f50da92826c70943f359d17960ba85e494031dac2f99470862b008418a49fb83e608c24f8c123113a06f40e1914293d705d47c349e9a58e18b497a49dd8c2a186496049c59eae32824dfc193031a48c24dbc2ff0602373a4d7c5c529b61afcc2c49a7804a04824cbd89b0a5d26463b687690ed639024c5d2f10c5a4b0a4bfc0a121f618b4851497b81d601fa4bcc9792652189c99349798c5a18ac9ef496f8ca65e024b2c965220e419c0cc909292cb259497c81af23ad25960ca819d2461255e2de816d03be592a49cc47f12471c4427641f583ea09e418ac01f0629244e0b685df2e0523e6026825300fd23d60ef816d2fde6aaa418c5df03be665a416c5252eed0e6610c978107321ea20f7c1ef042d1fe617f83bb12251d7e340806c874728641d1472d835a069c8f44667af52199c13f828521a5199e81490ba8c8f18b431594148c870c04132895089ab1fe447a44a9a1d648640d09334880b0a1432180ba830f1de40c343a3a6f20a048724325954e458c14090428647387470d8b431c310b6e16d85e10bb6175477a42db85b633342e78cc285b717642e98cbc859700d4019802f216506e60dc93f90c324cba0dcc6150c5a4cd205fc76d06910036a2d88310ada1b9cb6a83b9074606e4af480bf2d8200341928323059634dc69d84050c9a17742ec8d3105b634ca202c831001a57a4a2d856d07720e8c0dc80bf0dce5b54b60832305962e8c4a3943d31c23132191c325077233fc6f38dc31bd66374a1f8322864b1dd41fc87a4864719342ee85d91bc2378c16dc2db28c1003605f96c103720e8c2b683b92daa20c420284a907f21e943b087750ef20c8c0068dc91b8a1bec2ec832526c100361dc98dd1146557c474894f2daa003432685d90bc231ea006d6d517b20034d148dfc86470994b6a8dcf17be37e418083233452380a192c2650db618c4b6a894b128e05eca1e9a29064912a62b683f928b61014b6a80bf2d8233ec4188d070ee215b45ce83a3335616b41dc87a50eea1de46868d030df617649b0894709aa68a468244058ada0ee41d181b9017e0b2c3af82ff2d8218c4418945b080a2eb45cf877134522ea4b118939174d10162b689390ada0fe405f9a290f4a1d842b683b9074606e405f82cb0ebe5b0431899ab0b5a516c20282ff2c463454629816d31c2077c2ed8129290510166a38c5108f25a34c4742db880a21c2165c2ff366e5de434088a1113e1ea43d5888106e22be205fc9230d0206e41d182db366e1b9c2b683fb05960344391870928b60fe42c280bf365d0b6e373856d07f666ac16580d10e461b0c491879b0d420fe43da86470a321614aaa882c859715b41fe83fb12461e6c0dc864128b65b54bc086a110621b9ccd595e907f21cb41d187b30f1616b400083b90f6a0b6c25482650c8e68a47fe8519089e23e433388a12a9e0bec18087530d8610241658f75336210747d7900d1e7123e65e98def1bda173c0ba847931a51be6474883711f1199e36e863108ee27a4cad9aa31c220fbc6b24647837212a436e83a304ca1cb4af487b32daa20c46f08de70c8e2284cad847b34523792323d6d52bd215b45e883a307720e940b68c788953248c340945b106215b4b6a95e907f21cb467f8d011a0e3ff45a18d0285b715b41fe83fb12461e6c0dc864128b65b54bc08681106266acaf483f90e5a14941d1878b0b5a00041e983b905fe1d7cd9b866712ca24044a39a291ffa1be445088a328d21eac474896f0db63f2c32381ff083a25ec4bc83ef07d6237c30482db030a255c2548f572fc24b724bdcd3f174a34f42e781752bb125e623b89791a9e39ec5d649798f662bf4cad826719d925be6988d3715fa34ca4b2d43d0df315b41d189230d0206e4d9b945b10625b54af483f90e5a68a47fe8965174e2eb437c8b4317492596c4798e118a5199ed9b8047008a282451089650dfa199c480943d311e68a450949698bbe176c7694967929a32ec2eb8cc2929b17842ee85d91961248e2b686e70f923f6479a94c291bf566c765482d8d460e8c2b683b92daa516c55197cd13ea0994d148ffd150e0c8c54040bf874666ac2d6945b34523ff42c28aa3141a259c50a850102ea02fa396c6e70ada1c2cab846f997a26cdc5d146af804600a413c458b8bba174c2f08cb2895312a40a5814f07fa47a2254d21107fa05249964443a492070c8a2432584ca5de4aa88dc685b71c049b09a1d0c9a1db472041b98ada1b9cb6a99ab09521a6cb10858b074606e418086af05b620c43c585ad0002633c7ec87c93452110c416955f129e228c474889f110205d401681f907725dfc291871d2b361e843d486f90b1a1d841b8872d0a024d841928df88b171a6c3859855080a25a20dcc6af0746) (ReplayFast.packedGroup 6 0x4b02588c5011f1127a64f48b1098574bcc915818d269d27c65c08b87172e19a45c149a1834a064c8e8489d985627c44d0889c981328e46044d238a123a7268bd2f9037a4aba68ac1a50356064c8e64d13972a1f9c5cb4b5791a62d5a683c5091d312fae14093048013051400444958d821252242c48501352f4e5e98beb21d2063c9744cf3833e06cc8404bd3832206ac5e94c23b12210b25aacb55246606848844bfb835606a48724b5196a233cc0d481a520ad2cd65fd8b349237308c48d818f20ad34160c681a1211933ce86881a1240933c635d86cb09712326464833c858b133c1628002919323241a14cbda69e4fdc0d390fc98133cdc6044cb38b32172a20fc74f0e9a107a658c26b07e9326e0cb92c498f706649604c79926e0cf262bc0fd341531565a58321063a4d8a004c3470011313e38a9af916552abe0218aae989b011c0219256985727c4923474182b61d024f4c93123aa063c83249dd82ce0e72492c92513ba27a4cc591c49847246c8e44c0ba11206848e54bfbb24643b40d0921a97ef01f4ba34bedab7a3cbc7af8f25031a3caa5f5c1a90326422a5eccfbb06622d5a5ebc25d12f52f4e0d3909097a342940cd92c4979b41f40d091c09757310460083bf17b52e9685081af269d28de8188a36974741840d4922a96f706840d290f696a34c7c5a891dc85430ce4157429385260a8436a4b7982c2040cb998fba96eb00640c04b7196e22dd487681ab22112dd60d381a928012dc6854933703664d625b6d88901652dae909818d25c92d9e35f967e96cb1ae4ce04b6196ce2d845b290510366479a5b3cb67034e068c0d5906496cf64f40d281a920b52d960d8993721492d8684e993723c12cd699b91eb035a42a2566cacd16692d763db973933912d6e235844e854b0a541524b59832a42825abc1612c0d1bde37b84be96ab06940d4906896a306bc84c4b4d835e42a25a5d36527520c7c9004ad5a5ae2b548bf4297854e0a5a5a4cc4b077e316a001c00300552bc657891d923be0c6c8f04b4196922d04909831f26f101c68ee8071262d134e9a8915509a64d125a4cb41063a0c6c8fb4b47a4064eb418f936a96834dcc9058321279d2cf60238045008245c2592c031006a00bc82e40db81b62c92557c047155d2ce622b845d25352cde123824123e12cd657091b7028a477a595c44d1935036e07080da964b036c07280dd21412c860188033005e414a58ec46b2bd52c6e2a5867e962b3e0413c4b0f960e112a584c24704764c3220fc10f083d2c1e31e95b295ef010c57b4b03a27a070c91f4b01838e4462243c4eb090e113257cc04315f12b2e0708aca956b2ad45654acd82922b3257fc241048e4bfa55ac0e515692bee57d93bd08aa4f1257dc46108b64eea0f7c1ef042e18fc3a94497892e203cb934af9808e01149384af7808a010488e4ae780862b9a57ac04d049e01fa579caef24ce0c849424af19fce0c7418f930095df0c7418f926895d3615cb88908695af18b431593c68c8f18643234abb95ae2aea573c0412235273e52789ce8cbb1ae436298410cb92b8e041983295c3052c0a4814124a12306460909895bb1174211497b809225ea56bcad7037e06f48854ad7a36e07248874ad5839249f206dcad501b6038c8664ad5a132037c98d4ac39586452c069909895a32b4456a80df01b240e256ad0a101a64552568c0db01c603548234acf838607148c24acd829e050c8dd4acbae265c3c8bf4ac5a296493c0e793209587036c06a903e944b1dcc512499193224d82348c471082208a4348844a888b0c1c1848937088a106255fc34730452aee88691c5038646d216ed6b105b92ad606b91549563070c92141e38292078a557c041224d2a9e06b80dd207104be07b812e882f105c2984a95838e070c8e14741820a04e22b4c55f027913a655384e90c2a13a43a08627205e05942b481e48e83188454a45698f721b3c35e87b50b96148cb3a44e9a05a13a43dc87b50fc650d2274d02d09d22abc3dc87b7157113a6558902d0f721edc36786c509d213bc07482db156a1edc3a587490e821b4435e87bb0f6a15a40b28a8b070a0ff41b7900f296209340058db89573175476d4aaf8f721edc5574ab1a05a1ee43db87490e821b3c36282db156215a47c281651e1213bc7ad858b039e2aba558d02d0f721edc16d86cf0d8a055c09a801f020a3e7455880e9019213a455ac5530c22409a558d02d0f721edc36786c509de3d6c2c581cd155f1d6465d4aa7955e18b45534aafa05a18647de4aa98f6e1ee43014aa78c2a3f1a54dd0a303364b0a54ac61520652a461998752847f2a4411f824904764e4211fca91270208fc9d84a91847a092c12393888a17142c3024a8d83d653220c5c6d50b42062a544c55914c52a0e125996e94f3093c116492593ba069c4924a738f0615aa509c479289528168a792bb0392494a4f4c197033641424eecb1d1409002615d800891270c9450981bd038244ba324c9dd13d10c961928a131fd50c968989235039e4b1a142c32522f240fc14291608b5f6164d4844258b5e5ae20f4c30503d25b5460141e9860a07a47d842c5884a00aa0f4c30514f22fdc1818be1062e0bec3f38c0107de29cc3498d2917722e1c340884317fa1c1405e96311faa5a4c43682210db21d6c0928247120224241bf88f10fee))) (q (ReplayFast.packedGroup 6 0x6fc0de912282f305e440a982e99631ee42448cb11f3940c631692f0a05f1c2c17782f92c3e158a5a4cb4907760f2464f502d952a445a806c26d3529104e209900ca05361ac392502788da13aa812d09d033a4aea811c347274940860a3815324a1035606a931d22ae4ca492d8009261d406e0a781432511403e3f187e51df1403611484f2a0131424a1599b2a00f300c5ee83bb1761400662289b117653ffe1de8e769ecb3d946ef83c51c2d3fee284852c9fef436c83d834721813fd69e89399068e4a4a06acff501c203548c04ff5a63a035c8ab4fed828a496a7f5c3890f513b863708ee099fb0f3467e4fe987860f245e74ec58fca3b127afcf5f188133fe1df83c319fd3f9e36082d69fc72f24d0a8d889fb758f43904fcb8b7a3ac27d7cfcb282518667d78618872b0e5c1ca4fb195461e8230ccfb10c2218649a94fd984d600aa7e5c6210c4a18749a64fbd81fe67227d7c60d1f5d3ee63dc95309f63506431593569f5f1874312935492c32584afd4fad8fca2e527d2ccbb2a8231727cec6eb2a3d3cce3858f332bb93e66c1480b5011e13ba7cacfc3031e3d0a7c7c2cf0e453e2605682c49f0b02bc2614f819f0247a48538195258d3b5630c8ed49f071c2ca074f819f02475c0c790669f0306840c690929eef1c1c7ad4f75863e0a0467f4f5d9eba1f9c7afc7e518893d7662087e318853d6e79c9a969ea71b0c35d8f8f0e393d36a1b9a7f064d3d2e384990a9a9f353c230845523553d1e957996925f13cfe114999329993cf691d913903864ae2279c70b09e53ce6239872489871ba42614f378bf2635a799c2c909d93ca68d981bf25f1311eada954f04ca311a792c6bf1e493c9e37487229e4b1b1c3914f23ae7e1c82261c4c30e450e561ca807e9e1f29ec05d4f09a87e5bba77fc5ef1dc267f277bdadb34953bd62ee8ee785fe1da4b77943f2b693b8636c80ba8ff30084cf544918dba1fe2035c93d00d66b0a18ac31509213b6e2bd857f30853b5630a934e9c7b64d471e92af038646ca49cc44712713b4e206845508712c0688d82bb2499224e221915324ae072495f4443888644fc0e19240888706fc0de9126864b224c1928443038a2c024b6c18d12d93b2e74e8fa7038e3d2a74ec1bf03823d722b2c0fb0ac93a6e5c585e118393a6608296f09d27143ca284beba1422fac98d47598baa1784618458b8eb2162c65d401387f6004a4fbd8d932710f661ec89f6939f05244e7489382d6224a4dbc7b1330125a62f0896891f726dc47d40018f160002178c70d05e139c60489aa08acb050c2b249838c1a260a11cc2392e51399e3dc96029bdf0504bab43b182160ec251bca371bdd04be0a0812e9443096451042238d9e088a1f0c63b07c12a763228a9c943f1c1450f41378dfa04da720c5d51ff538f60e281c7225938d60c9818f1e8138a60e081c722852ae62c58ab89c375e1cd474dfd804602d26fdc5bd0b6636426f7c6cb0d8613ba6b1d06d0502492a0bcc08702f1353e8d2845b233d2ffe23f98888e971d2c3a78bd896f7180c303848930b1126e24d9417220e1274a054aff95fe4bf4121931693d32dec4f4463d8546524403a8212894318f431d86cb0d862ffa24fcdf9197a37bcb63449b893e43c424d90fe893f127c2509408997b32f46a781930352424a6a7d2c7033a429a68ad04f1a9e422264dcdfb193634548f3819123a9345668a819f2389326e6fd8d630346326a6fdcdfb23c2345490b4dfb9ac64ccc0c692e8937f37ec4df92c7033247a24dfc9bf034a475a6fdd2f9246206349ab4df99f4a3f126f7cfc72066064c7d34cbda20e4be40c79356985730ac0c881ab1f4530ae80d81931f352fee65e8bfb1855379e1d983f69bcb62d45b04de1a42e483c18d91f89337266c85249e9a0be06a4912493193d224c46f09081035e47126f0c19d033241425d2d71130ae42025d1cba3174a478a5d1cba30342069487e4dd5806257326e4c3c51b8f0f0462d4d499192086268bc1991a9134166828d17038207149234d05a58a49740e59356979b05b40b78e8c96eb03fcb784a7796ea29da5aac39308152d361f79804959f6b4c2e54ac596aa4d645a691ea95072c94541496d834225b2561cacf15892a9e5538ac2959f2b3cc96928094fb29f46829935038a2f32682cd05038e07140d2910a9a0b64c40d799329817302c0c7818d20b12d665ac91d11a0a4b025accb591a0a063c8304b5996b2478a6e2d3232506070c8c34c5584b25cd25a5cc55169536e62cc96609427099c5094db5862200aa6cec45525390ec604583b1030135963ba8f669ac706c468a81992575355e24196709aab31fc62483c318ed246e48d94e29aa711fcc5e4c5598aa47fc18d91ee9a9f0c7c8414931926227a40c981a9209d2a9e0708aa681130124b638089083d353629184bc9a9306bc0d8908a959706540cc819721d12ad65658ab49a4f0e4c19d4ab19a4e35240df8ab09a9345040de91289a8f08f49cf4d41a2ba4b240e492609a7f45e496a81c924f134d6948919703924b92698d18324fe072496d4c2ba14206cc99749a1934230aa5e8cbd317a24cca63dca370b5d00de077803696070cd43d14915922a2c0c0df81bd224926864d08c7b23c50a7e14f991e934326846154a0f941e34c40df81bd223d34c68a581c9249d349e92c91550392) (q (ReplayFast.packedGroup 6 0x41ae28381212c2a15aa82cd05920d5471e2e58a3919fa33ca8e0da790a52663a83cc54d20f146fe2b5878707ed46f62dc92e8a3770fe45b051b7a63a189c98d51b587f224928d9c459277546be41785caa35b01b434987790a0e605c2be9a30a3571c94391846d0e0e112a8d3c26d2ca543ee1de95c2a0630fec4925013885614ba0d0c1a1202537a6316862b21f6063c81849a7a19a189c98e4235846608d403c89a689ab37a41e084d4968f1c1c8c68b46a34b01cc83951a18d3e0f1c70a519f96b24656313862d2025463e1fe856c9cb739743f38e5a961f2c3c116518d8d8256aa8c5da3519fa1a7ccbb93b6a30f1c2ca5f8722a30b461c8c28dbaa30f1f943f38dbea30b1f8c6de5183a37e06349204b478e4a1bac261986b055d01c670a8b470c5a01c2587c69704690026ae480091231157667c8d1d044235622abc55d0aae2c3a8c0c62d0c560634978517fabd243426a3c24b1a8d4226077917ea0b341640cd81ad2395416682c8197211145fe7d59814a2fb19c4d88517b8a0e14c28bbd231035a441a86ed3d325c6066c86e51718482091c11d935ca283054c0a59214a0ab052c82a50ed82be6afa866d0cd25ae063c98d50cfa5b2063c8674613a7ea184c8765139afae0a5a496cacd125a091c89c51298c52117422b9404925b0b8cae8887708ae117459c8829125a487288cc6e9342e12f282ac14523793ffe36590609ba7374c7ff9128a04b41548ed410f8a260c4c0874cf3a1d244649744bd38166008c2254bd197a22f4c6799024a0c7213ca5e45478aa2151a268c03100664762002c04500860014931907124e6134493741a18342418c0c791d2834306840c6908ea0ab450482a818f238d45060d0818d210944e611d91faa1af450495b4b6ba2722daa860d0c1269a117c99d50c188c6117499e4a4fa5de063491149cf939e293c8b850b7a5a2063c8604cfda16e435c67e502182a240828aed33122ba4b9a8b9c029004a112c03d812087470e8c9da5171a652052c0a791e4a2cb5d7c8b2516b808601048915169a5ce439c0ca9214a2cf118c22e93ea96d72dac9975163b0023ed28b0c06700ca0e728afd1e306424c128aec18f21cd439687292e5031e4cba8aad2e524260654872515389320a048f95141832e477289fc19b214144f6c1d83b6a27344e40c881a323a144e6960819723c544de0238041231544be889818d22752c3e2368b0e8c27184c307932ea253374c6f949eb860227aa893d2eb243206548754fab81de3eacbaa50fda1fa12dc25a8532a233065490b50fd905e60dc87e985ca21305348de50c7a402431c0ca92d4a20b0574b0350fd899609ac36a8059095e12b62568532a1eb185431393e2851b080436e828ca1e716fc2de8e329f9716fc7e54e7b907a39ea878c2650f66655a876d3f90c524cd2871d55314f527ae28089ea940714042e78a02a01f0f0413280a10dc65172419d00f10663bf270ace150fc61f947094cfd878a33f23b2c7570ec9385670b87e71c29436e0d693fc9fc73f8c1e583c51ac10e2e1c58a071ee601fa86cd8f1042942de86b90b71bb9435e1e383bd079634b23d3c5710f4d42fe85f89b107963432279c049009e13ca86ad21121be06bc9f2506fa0de481a868c0b5350602da862d0c5262e06a49d75087a1aa43440d48193210d434696d818f21a1435695b931f033a426284dd925213606a40c99088a137426c95c41a5834a483c99581a121b90696d4481a50352416284dc19d21353e66385982915b63e620bdc6330dfe05ea865c77329694326131847b0f62432439987392866687a864c47b0f625784a3288e70e62559a85fce17078e357a85dcdf3078e351278fce150eba3c7a42fc2650516217c4709469285d42de1de83c11a1542d63a2852e872b0e543d244d584ca135414550b392021fc453d50b1907a5372857c3bd125d374e1e583c51ba542b61e28dd6a1571bbc8554ff38eba3fca855c42b2f5d04de219813691fb1d0c47e50a98e1a0bbcc2a4c0b8f7214243c244a9981612a284ed8a933454236b2984b9816e522cbaa84ad0dd2023c25c508b8e0e1e22841cf2530b12c760b08b1ca0f74d3c979818f21f92d5e3dd8b56a0f35f245ec5077afe63ed2784c70d05d2642a497cf09125d0b7612382dca0eb1bb4bf84885910a4f52254d1df2136065495c427584ea12a2396c1f3110509d639690a70346419a0fbc275062207da839d5f92e5a02cc0479ad29a9b5e943748d4c892f010424b400981ae0022837d0d3035e4f2235fc6bf0d8e1c72836c7470f4541ae86a9209032a4b7a20bc8bf2aca105a834d54730b241863dc86bf0d8e120cc0a505fa576072c929505da29e073495d40d381a6515282bc2f3316d414ebbd99e8a0a309dc04d503b806200bc82d48fd8e9e1d3447e425784ae084224cd05b093242c258ac0971629191e3239050a06718ac81946478c8e40ea828c64726aa18549a6469f8d3e357c3f38d5c8d3f1f943f18d5a8407091c101469d8d3e1a7403f504f83da6bea813d91729950dee1bd9838890f121c81398c0890f1c2c27798c10d26121a6aacb491aa93c8e3748f22a0971decbbd504988e223e2823c147029a054c8dd5045a772466c15d939ca08313a4baa503f8f3a1d4a81dc6270c224d4281ac62724b140ce31392c09f3b041c1b1813c902b) (ReplayFast.packedGroup 6 0x1c8c335c7250e0e1a92158c00700b216843dc966d0b3e1664069830d05561bac1588025042a007c5b2885731d6415ccc983f730d63f74379430d87fa001a097da2907c504064d783e2800f001c385940f0816642c1f1400780b204bc0698101081616642d086070a1e1ee4d14884f07c663acb04800682030164097840b01a60ec42cc86070f720402152cb47321904c68c0895c825f102c02c86070a1e034c3dc89af07c604c44988bed0b2e63ac1fb8345123612a412386eb04f614d48c680db16b21c94c8682af05c61c1cc358877164a20a48ca854f0a962b34186902715f224b48b987ff167211740de812f239d04c602c908300b2102c4d783e30dd654dc1fb86070a1e1ee4c8686c330a2102c02c89af07c664343929725156a1bac151942b2a6e0fdc1a2827b0c0e143c29a80d30f722b3437b854b0a462abc186965b23ea19ac7bb823700e245cc17195d110ee20a41528acd22e624b40988d9d149d1bde1fb87870a1e15ac79f852e8203418cb344007b2861bdc2638007305614b2003c0f3174609ec5a881a5048e2a9c17188770dd62b3408096690a9615ec557807f10262c8415780070d925eb422e84571fb627a499c481384b20834562842d1505117e22f90d70322068c8e4400785c6574443b884b008e0104003913722ca4452403d12921811a5e57f8247166e09040c692ca88bf4c64900818d25a904062bf816881a701640699a8b2f5616647d740d380b21ee4069952730fa018c07481010bee1224221c15d0242009c3938f53348e441433698648203181c069815d0242040400f802730fa018c02c85092a4e59b43dc87271ea65ab454286a5052b1b94d1b40d599ba1f8c66f40d380b226bc20583e30dd654dc20583e317a601641fb9083068a1bac284827b08165f9c3dc85250a520a5403e806700ea01e411b86970e4a048447c9b0504b2009c00f80f505962a140638607089a2a9c26280d301aa04ae810901b1fda4ca206ac2e310e6203c43b882915ee574406a812b054b245422a8442825704ac3159185216e0aec89540d581aa245422a845f268d03560958ba52235034e57b8a0f01aa283c553880701a6433c22f91b281a74adc84c924f01a6452a14ac7b910ae0a548e98607019a1e1c0399606852b1bac14a918d055d0a5655388570a52165c292850904f65f9c3dc8295054a3ee438386070f0e0c34b03822f027e2bdc4098de921822c24ae88035005e427a409d0cd0c5a269a403c7ff0fde204c4128ae90256447a002c2d30596036c170887b10ea201c002517f848e09049b8517396124d2cae8515d8cda691a87ec1df14092f4e02c8f8920623e4420582a9053243f4a9b908f1f1240c45e9870732152f4e7c490312fce1ee41fb8bd32a2254c287ecf892855423e03a80792fbd0356810901b01a940c6a1590d09f1303fc4ea4bd38c0e141cbf387b907ee1e1c5e9856b0a4a0584aa3899297a70fdcbf3917323ba530403d807317a52a6e7c485ca895b12b464e49dd81e261f2056d15d1536069c0c8908e80b302b40c289dd00b24056201903080b3277405682f905e602dc3749653291641ac17b871d00b212e43a48aa91db620ba02cdb2d00b1277605683fb13b93e3ed3c847f2aca3cca7c1d1c10b95277605682f930fa0bcc83589dd0ada06145e8852519fa570a4eed87d291602dc8bf801f0dd20f8c67e812100f605844ee8fb70c5640524eecf53306d02b67c783f9015923ae5fb89dc815b23ac7c780ad030a100449248eb9f1e02b40c288eb1f0641ae384870b0c093e0ec8691da91d741acd0991d907da18144758f830b962f42835d9f317a214a42b684c30b953e3e8e890fd015a41ac1f186e710e218143848f8f07fa03ca835d06b23a243f4056840b238e23ac3ee8f26a3bb0fdc117878706dd41ae8e880730242040428697e700ee43f48ee83e30dce21c4cd586010c0a14943bf949320d547768e8807708163d4c47587b70fb64412475c7251e4a03a403a80770c0a180c4389a470dca23aa8ecc6e91e4a130c29484bea3a347448ee91d921fa02b41fe91c78ada06148e351d1a3a21c2479351df878e0ef469551dda3ba474605690fd23b218148e898af231e06141f18cfd20b245a43ca95dd002a172c67951d18c0a43f48e8497f89fa189c4bf51d9b0fa47648eec7dd21fa102c8edd40f07c5476630290fd30fa47468ec840aa1fb3d2c8ed50a3913a1874851908f03524b0a851c193033a428a4aac529331912b60ba8cc8815b02b425683e323a21f74a0744ad815a25548e88185095a395c3db8c9b07da1f74d099653016e5d5483b95ef19f912b63db840b0fba03b4b2996fb315e43f442784aca1fb0164baa488baca669ccd6384b8815b516c056441f832e4b0a056c0ad23a21f741548722815b02b472b895523a2061464d87dd0b96326c25b8722815b47443db840b2cda03b43ee80ad01660084047808d11160854d1a40ad881647443ee895501da07940328185302602b420f98af0f6e43f24aad1d11f2247748bf8fc907c6102c0af8954a3bb3d2c8e8c60523a2476caee96faa3b718148e9c70b3215474630291d323a247667c183e2a3a7474430282a910e147463028f830c0a06148e891d310ce326a8e9d5dd21a14746302818523a2326cceb85caa3a3102c302960f003e472e8fe95dd0165)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1d780cf011628ac17991cb0dd6102c3029a1322c2168443e87070e4a61ac5b640cf819e1d3c1d180070d9a3fbc1db4a8396ca0aac5b394f10429139e36a84e71f9d033e0678a7387d2001a4d7d4451f05110e37297ae819f033c1d18007135e110c4ee815d02420c4c425d18d076d110e22180cf135e001c1d183e5080629cc2b6884a94e7055c527d18d2dfe04d2425c3a3000e0f9c8068403149e0f94ba9966d0422212c06a4a4f8746181414795dd14724684679484bacd65114b7b884a888726bca9380070f76180c3038489149e61f403180e90885293e30389af0806577430183a3019e001c24498590b2a5d4cb36870b07ca549cb9e83e7045a293c1db88710e8e1b9429782290cfe0c32527c9af0806181c3608870909746844258d3e93d3269c5e849af8746033c5e88925134f149437b43ad828a054c92d42398c0654bc3034127808e010c8c18c4c819f001c1e983d107ca0f9c1d583ad07f20ff41fd80cf051e08e429297e7051e16541d180070f7603548c281270c0e13c450787530f0608d40ef8b0102622ac44bfc1c90ffb189c8ab466f80f6112a093c5252fce0a3c2cb83a3000e1eec26294450e161b5429486e5151e1e243fe84e30e4a19bcbc082cb15f2036c06a8de90d3e20cc57f91b729762fac6b1812712fd1ff68ae87248ceb3cf433a914d0392494233ac1bf037a4482147c8670c0908e61d19185000e1eec2ca8753233e0e8c254891b048e03544ad854d159a181c3c48bf72e8a131432f99930a460864592867509c61c9406d8b59051e409457c869f03be358c9a587fd09fa216c0508239212919d6592891b154e2aec4b695c915ce24640e482bb21024ad4959828f0cea0a049a195d093171f8c77440cf8746001c3dd8931019e180c83c8fae819f03541d189312fce001c3dd8a8f0e8a16a4244848f0c0e033ca5e90a292bb5f3c7978fb5035a3d8247ec0990b42060a43acf6f1ef10e8e00383a30812106c47e83e90b321814d3c887491fb001c1d186c30d761eec47e95272cda100cd63871e91fb5f2447e492da1760f2c1e68d008747001c1d189238b3221d43dd83e9076a222ec51860490eb53cc65943df87960f3462443a387be1f3c003900d10ea6a2c3dd840307d20ecc8d0888b0a661c944b783a327f6189c9fb488baa4e52f4b9e487587be2d84bd58fae883f1c6438d8a1087bf0ebc00343878b7a16fc65640d581aa1f943f38ce0826340cc4c541018042006400f826f147501665b595c302622574313841e800f016444589af070e001c17c987d1116016443a903102020f7c67e80ad0c4e4392445c3872f566a2cae78fae90eb0bcc00346f7815a570c6f490330c4e44fa331dab926490f7e292906917a10e1e0038403000e0164080812f070e0bcca15991e870f001c02c8101025e0d6617998b4825f24942cc8b6082030fec003c059000e040472b8359025e583c00f94a3285640c4c07815f211e0e7428487b930910d66080800700b20f7c1ac9a13070e50ac05b43879e96001c1ac83df00b21ee40978c9b07ee165c13486eb364263aa1c2d12f229d0d660038387070a0f7c08080590f720fe41f6835906ae0d4464d85950cc61c9437b80771ea61d4a42bc16d257620fe91e81c322751bde05b9b3303fa577479c856b0c0d198e02c83df000e0fe464d859506a20d643dc98ad2f8e1d4a1efc101000e0f7c1f69a131e96622a1efc10113aa006c02c859f0b42650c00387b9025e0f7cd0983f72e5a622c38682692f821ba489c82ac87bf022c1ef988b321e01dcaee8f530ded0f7ec5691cb2f8e1bda097c3f9000d0406080800707da20fc003810107da684ccf98059025e46d2080c00708020f7c00380590f72198c0808509135e0f8c67e9163309220fa080c66307be016408089248cc7001c02c87b90cc6583c28480270036007c41f838510ae46345428fb90c0d20fe87687248def2a14303466387be46d400343df800e528c02c812f8b3210048dd400787be549cb368059000e1ee4384812f01da3d2c44596fa825f0164003812f07be17e4a93973d0e121ee41fe87db1e96503c7a98cfd220a169e8b4862722a913c60679a8301990f7e003840b0e123d2c8ed412f80b2001c09795270bf25cf4d4586f6861b1c942788722825f102c3fc80590b32168400387b90e120fbc0978f4b07c504be37383df1e364272069ca731246181a003c00700b204bc18680ed302662bc0f280650b4e165406996fb30ba008c37495dd2a6e46ac8df860681a70164097830d000e03b40f280650b4e165406983fd315e198a409c3cb078a31da331c725321662b4383986b0a5d169e3dc954720c2169c2d4870b35da1ba4cbf86632ca50c3602c9a29025e001c06980590f720c344098cfd22aa20a46798595107e03a4c57862722d120fe67e90c722aa039482c8247207624b441f8041228245a4231887b056e0fdc1a28795299d20fea93966d2e7a62bc2a7854d00c620fcb1f8874925b444c8218195227521d667e90c710971a7c8a98e149053345c82d819d2399204e186866b96ca642a097c059000e04bc4ea810b33aa6234a93966d1cce19acc8547ff8dd2660a158cec51d9104be003966d05621fe4108812f00b216643e78cfd0ffe0e8e34f862107451ffe3e7918a8def167c2cc852c825f0ac409780588de7) (ReplayFast.packedGroup 6 0x3e840d48f2a800b3fbc1fe8004866b1c2418642c9898e181483582c9306e526422089368593181483589fd32f508e67929a46824f138438582c90e4500262b0855911a5001631d8127000a002411c80cf07ba0fec3c24239819e0f743db86bd0b9a2aa456280d5328227f4c148f488013001406780090662273c1e783dd066a033c28f87530fb6207437482392f12164219ac3fb000a049c4e798a30dd22b143ee8722800b049c06783dd0c76001435e86c50f72172c51c8fc31f46063ccd88f42800b0fec002429f8e323a22002c127019e002419c8331066a0f3c1ee863b000a1f6c5ec87530a3e3eba0ddc1611e72034ea5e8586800b001430185cb0d2d001650d90830a3e14942cb87530a52033c18b80d32d8e25e41d68de9236e430457f80db059606ec1fb82b7000906ee1a283690f0e608c30384e315f1034e9358725037602dc03b807501a506ee44b813101aa37a434f8ab112fe358a093c009019e0f3c19881852ade167c3a987db024e55bc4e798a30376181a093c1270377033c1e78009066203fc1fd81850ce655bc2cf87530a9a650cae783f70e1a28443279640824f181c06783cf001203fc0c080192ade23f40c287f92b9e39c44e78a3b0dca691c1148b1d2c8100261fd800881631c240dd4009819e02c4004863b024e1edc4e783dd0fba5d542e580b7016a16542fc974500462082058c1270f6e002405881270c76002405a802100460a7c06787090e4a1c8c372864f357a0fe47ef833e824f0fec093428f955208e2093c3f90c7600244e780cf079e0f741d88127096e0a3caee95370c0e164633983f6824f60a42e580b7016a008c00f80732b9e033c3928591288a19cc1fb8135056e1c3416b9537159a630c372864f024e52cc8fa8ab501aa283c33a8ab1122a091c22e887a8b2316543dc82392e8a1ae441043b1819e0f741d8859101aa60a405a808f30b2180c3028a39348e157c44e43b1819e0f3c04587f9321e0ec40c2833f1cce18f2410c5970daa193c297481d9116172a004c3fb168e033c1ee80090f0b1edc273c7b9051d002606783cf168e573c4e783dd00121e143ee83ef09ce1ba42e585f90bf658045ac974523291e1600480cf079e2d1cae783f907f6273c1ee863b01aa1e141fb82b705a620744ad919e903b40942548acd1236033c18b80db15d20d1c0ef95c88f0b0a3c2ca80cf060619cc3c2833f04721b94374872510fe28847ad852e80130fec1fc80cf079e2d1cae789cf07ba18ec40e87dd00122a7479385ca80132d1c4e780cf07ba0024ccc85ca8013033c1ee863b079e273c5a383f907f62074ae787db09520fb458083ef1236091c18b85950ea60c1c3928b592c664094410862d001120865b588211271207655395cf0952246c12380cf062e035414785950b2e246415b870d05ae0b8436a88770dca225440e94b3067e0c245b5982713412dae55d896d1bde57225a3c0cf079e273c1fd8931030a167c2d0956f3286033c5a385f90ce60fdc38686d50c9e14c25a3c9312ade0614ca18b470c9e0e8c38482388c9f193c3924b47926206142cf85309673396c3f187e51cb1034e352866d01a52cde36486d10d823ef2584c18f21852c06c1e919e83e31b040f88b0e95d3091c170959706f1225e50780d4875b053c1d64879912e21e41704a738fce3a824e7c3fb231926860d089cf0f2a0dfa49cc4a9159a2aec1bc896d068e572248cc0d507ee4614bbd836930a2409455d82bb12da246234bd4bd1f5d18ee1ed80ce8a6f52f458943a38f725292067c0cf07461d3c36680070a6e0edc34b86c30d7662d431d8639311601d403b86a50e411a5e1d185370d86537c17997d7316d14de7f783a3874601c406780070a6e0f94af789a08a6f516c03843a380e20f4c0034071800e0fa403883a3000e14dc06786972ea61eecb638a7321a240c47e484af096e6314855860320d6691c49c843d0d4a42243904a739f2209b417983b70626583c20546978a6e033c34b80070f7629cc7d585c320d529ce29b86970b860a3a34bc071000e0f94067869713435bec05b991f34351fbe1e38c7e8d2f01c41d1800704da0edc29b85cb0b2a033c1f2975314560bcc34b840b2cda03b4c5797352ed21c9234bd86d0e4901c653980070f7601c406783a315d26312038c0cf053e001c1e883e507ce0eac06780b5004202dc03a822d0422684c86896fb0746001c3dd96c700e6007c09a80710d2e09dc01180d10e4a1fbc11c94bd01aa19d45588abb0c4e18b470a831f260d1fbe32791f515ee2b3406a91850cea2ac448a8abb0c5a117470a8b010fde0c7c40792fb256660c48a34537800e0fa429b8b090746033c0038ac5134203bc8d397d893430e8c29b8591abba2b1229bc00707d2033c1d18b09000e5fc429b87bb2d8e2684302826d0dd61642584c00707d22c22058c7090dd202c43914b09800e0f441d180cf0f765b1c4d08ae915891d2e3a3874a95d31ba438580b12bb92b163028e930c0d2686b7d90d1016e02d44d08073003e03541f281350c422272547c1df03a12a16391990b0dd2643a1d1c0cf074661cc0b299d535162a14185810d105d2a1600380cf0746623407691a733aa1eec51583e9314618142d0949f0e0e623417999d501da022c81498888747001c1f48007019e0f941d78923074662d4d0d988a8747)) (q (ReplayFast.packedGroup 6 0xba415096c88baf3a7c1e08d5a8ba30c0c1b745af82da05bc74544af895e33822caca2b05e60f44136913d0815164608f81688ad33a7c77c8e592ce636ea2b0c16f1389057e008815f2c5e40fa29bd02d32651446288993b038e07148954511acbe4d52285d05f0382071491e44e79c4e346c0b69656896f0f3c5aa44b39c7637cc1bb8ee8895f32e46608c71191a074c66c44a1802224a222fca79161d104e56d8412871b0f041c644459f3a5c32220c6990ced07c616381f0887b183476a42f585ea3e1220fc3d120190a46148904e8813039443d44058ee627921f9c305152d0fc62eb896a871b231437c4369918e085a1acc76f32290c2e6f28c9a85cb090c39a42c98ede0e3214bc2bb23090046d899b1f08066c7c0089b2d1f7d00de1e185ee802300dc008806500c60792008c011006e1d0c14b9b1f13821e8a14bc401006f3fbc14b86390c7e0b243a7803706765c143669a95365100de17280650036048414b972105920b947f7803712e10b967df8585052e1d0c16487a31f7e11cc2bc42c987fe0a5ed8c8fef31623efa139ca6716d20afc55e41e78fc6309a0ddc55f027500de008803702ca5674d8f4037802215f40dd80110812106c36586bb04e6079c25e80370a4a519c3e88c0920323f040d38f40806f00440dd81e7061600dc3a18b0283cf00440dd81e70e9e1d34139874332ea004425081bb0d860bb429288df1bf1079e204841b01fe14940f3427380221d0c01b87a3037609cc1c9830a84e706ec3a180370f460e4c16441e799e25ef20ddc0110afa079c00886c305da06ec17241e7806e01b414b8743006e1e8c0f3884f00221664ae786010c060fccc028a3683cf0fe4139403780221b0c01b82ed05ca15f40ddc4a1129a3f14316902a806f004401b81e706161aec0b084730d86149408e81bb0e460d645fd862d1ed50d661d78181003215e2185c5252f91079e16480110812106c3658525023a33c40f397bd18f50b26008840908361b2cbf585250b5e33c4c268a36806f00dc14bc95d10ea36e45f6403780221e7c7fe8011109e161401b85c30c02180c5a68a36806f004423987430d861aecbf880370e4509fe12c833a80231d0c3d28fbf04fe01dc03180112b4909fe3a199f30f4909ce83b97f31f16065c7b041bb86d23cbc7e0819d1f1502ae1e0885e80130014067808d037602ac139800907e25482055c0cf000a06ec04680ab04e715b413987090f6e012c50d892919360cf4b6c87470ea20c1c1849053026a15a42fc807315364232139c7b714362492055c297015506ee0468005019e06ec3dd8a1b1252598a0ddc08d0096001406781bb04e209cc3da86bd0f722aa40cf86050b96153c2af84b3148209fcb8c98292ca22a6a139c273000a033c046892914365b644ad8a89105e06ea139c005011a06ec067892914365b6419e8309026a01ccd079aec84e304144ea41bb815624945e8815501fa149428f8a1b30965a5cc4387b50f7226bc13840abaade573c50d8b60811b06ec05587090f6e02340779aed0dd26972046c1bb01560b2406780050ada1c243db8561061617e43bf85072f2e0cbc64d85cb095e5d54259808d2c2209cc42c8444861702ac3848f27061602ac3db81bb000a15b43849aed00ee01d4ba2990b061a0fbc05a80230042636c22485fb0b963eba185c3ed01550b26384835915090a5e045870903023e24184834113722a12139c53716260cb4ba540d381de3eacd7640ab81a606ec00280cf01561eec182992f076e5b1cd4286d32856180c3029499348d02ae0dd80cf059202ac13987b50f722aa430285cb04ff1d2407782f305ee60a4bda8a411db610f4417811f366909ce05580d303760bcc077991f2ca6628cc6240ab859202ac3da84e68157033c14b861b000a15b40dd96c70592034c1fb830b2842018c13986050b9602ac6a98511083d09ce30d83f7284201d4b63870d0ada50ac05a997b004209cc37282d7042608c42059aeb08be035455d90fd032e068c34f827f25650c2ec7582690b2e207214bc005019e06ecb6382c901a6180c303859728561c2cd768077348e0a5cd7680772d8e0fdcc7580b5004609cc22682d70ce21c9214bc55918160a5c6fe844c8593034c0dd8005033e0b2407782f32012594c83584b88593034c00282c9033f30ac7e18f8d033e3eda164c005019e034c5bd8c9b023a06ec30d83f716f6186cb63870d098e0c2ca10900900ea181416486c10ba20b5ca4c844713f50c2e375965131d6274428540d38376110406980ff11fa0c2c3dd96c7019e0c1425b40d3800a033ca2c89b92cc61eecb6383050116525406985990c061814835853705a252642e88404888306ec0458005019e55bcae781850302650c7c4859f00360c2463c80d38a5a1f5c0b380d2883f24dca4c4405b0d61c821d8c3b10fce1f8c5bb43b196fa1f945b941bb83761104002859113d21edc3ed810307d21f74179800507622d7420f87f90dca2dc45fd9afb1f5e18b431085272612429499f8405266516460dd8441000a27a41ff82ef05f2001406780ff2c3e0ec4ab788fd0b220ccc25bc4b71f5d16462ac8de706751586002840a8ab30e0400541bb800a06ec5e889a7088112dea5e8b1d348e181a0ddc4412ade0ec400280cf08160cbc0dd8fae888300144928b610763248cae743699c6a) (q (ReplayFast.packedGroup 6 0x1ef44fb8a3f04ce07ec53887a30d361c6c1b48aad03162ac4693875b0c420bec77f440f881e1f9c55b440fb5fa0afc3f38b6283f7007416c8317319600b40fd840f145a2b941dd8272881f01340258a5513fe2a942078ad894ab099c1df96d71142218c52a9557155a0afc5a74a5593f20afc51141fb809a012c4f78a45147e29541dd81fa905b3dccb0e85788207040c4164aed95da26825cdc00535a52e061e898f2960f56c420549338a0e24ca529c00d0b5a37ecbb880cf2c8d246643a86e909065e6c2db89cf14a617dcab248d98e0a1e9a447c77912311e9e3d994e08cfb301c4478fcb1d6232940ef867d1d56172c0b788d91cc206145ea83fd258919f665287a70cf923ae17f8265355519f64478eb1180e378c1e581df0cfa3acc1f48e610fce3abc3ba83ef31ae666c6c785cd332e3a9233ec88f0cf91e9e4478eb111d634cc3d38ca5180e223c7e58eb107da38b41f48e61078a6944aaf894114f6695c75648eb980e223c7e58eb111b239843f18eb30a121e047169a010eaa1d6c7578d291d5923664478eb107d21e9a447c00d1d5e6bfc3f28eb2911b16c472047a78fc63aca33ec7e31d6118f63bc87d68a870fbc18a444184ce1dbc11099a883eb68a41f683e90efe137c28381f4862b09445e587e30fca0c545e4425187da094218ac00d178d09465c0825109be2ef42ef99af0e122f0418a8bc7001a2f242d8990d0c790c561289795335e137c3bf85070cfa07d638487b72bd2516cb6a86e70e422c1c18a81f484a32e045db8bbf025209445e384412cee150c33ec7e71791150e5e38bb7177e1dcc5dc83012bee57a4b6a9a2917762ed44758bc12c460ddc7bd444184a22f1c5df8573176e11045c085db17720c043d997952bee2f040c28bd91f3e1012220c251178e1f9cd148bc884a32e045db8bbf025209445e286330a8614045e084410eea1dcc5dc8301333628743d08bbd06e21a041a5955b15f91106220943d177e2edc5c08bb904a22f1431985430a022f043ba81290ee6176c2b8870933362ef4006843317921504b4588d91736513cd66905688832efc5db8b8104a22f1431985430a022f043ba81290ee6176c46a84410ae21504219999b177911065c08bb702522ee41808773110e11022a1c1290ee6176c5dc83010f6657dc7ac9683110e15c42204251abee2ee45db8b81177e176c387854304a2572a220c34b06e22872128c70f0eea04a43b983010f66086cb438887111a3d6446d84ff292607cc220822d22fa10bc12887a70a81150e5db81290ee6176c5dc86310e722f0c33e991d085e086c2a1888f2d0d1a5e74f87e51d45175e34b85d6985735dc3f38d7897f75dbc38941b387262c0a0d5c1b3035664c25f6c7490a592f660ba817717012f561e28175237916063bc83932d321e8c2c08aa284df09bc7ec46398c72401a0dfc1bf23d2443c0e691c4837f2f5488b81bf23ad2f560e381c1221915867ab8c050ac23a3a16bd18d05ad2f4e23986bf35f12e9638584ee9747158c2758711117d2de654f840a812b03340638023012a313a5b9cf3906692dc63ad9a0096db1ef467e86388deb12941b740a98dea5cd405482ae96d70f24a6b4b5d8dbe1b6475a4b598ece5b925abc00d18b1200e31986ff10052d365cb8b93170e2e345c58b89170a2e043d686330dfa099c36f84772a9a13225a3c50b25d52cde46283f6826f1dbc09b4b13b2860fd2587c5ab1ffe2492581c2f32e452c06123966706f92ba6288879525191b363668e9d1f8d2a6e1d7840a952f18cc1339a86952305dca4043a382de05d464f401180220e8a093c011024d0406008810081a70044069429f80220a7a038c01100e12a260088f8e851f004414741f5802207d2542c011330d29e60088b36811b00440464009802200222a3c0110a8d29d60088faa948300445ab4a3b802244124c9c011132512e600884b8946f00446584a1b8022410250bc011207d2846008985093fb004454849e98022412a4f2c01120a527460089788939f0044799429380220a4a4e2c0111f7126e6008977a935f0044ce449a780222f624d0c01130a525fe008981492e300445bc496b80222d7232ec0110cb9062e008818a92bb004450b494d8022286a111c0110445186e008861a9273004473f4933802229d2494c0111f7519ce008867292470044d76491b80225bf248cc01132b124560089a8e91fb004451d48ef80226672469c0112941231e008949e918b0044c754897802223ba445c01129e91486008852090eb0044c51485f8022234a427c011306d20860089738903b0044c2047ef802261222adc0110ab51f5e00897968fa30044bae478580225b1a3c0c0110f011d4e00897628e9f0044bb0474d80224c2a3a1c0111265040e00881028e6b0044a5e46d580221b52390c0110ea51c06b3082748df305bcd6446d38022141c3dd8ffd030e056470d46cd9d963e32365c4450b211b0e5d9968f17bd1aee05e826703ad1aa61bb86a88d330824935440d881a10e234bc3c5079a34aa1efc3df0fde316a33bc011081661241fb43f5804600a424683f48ce3288419f463f879e598a31ecbb928722e6a1acc73d06b115a62b48f0a89530f342544385924a61341c2463b8e02432231ccfe917420efc5ce45ef97f20efc5ea44a9878a312a0d0c1a10f2a12a2150c6eb04d2) (ReplayFast.packedGroup 6 0xbcccd780d3175e157ea90901489bb0bcc5b642ed88920a4404a83ff07f60fbc1f683e90806157cb22948509ba55a44fb83c5335e0bb22afc54b08920a4404a83ff07f60fbc1f484030bf217ecab485cd05b20bcc2af816b0b3217fcc8d86250c424cba2ffc7bd077e0f0c2778f930d76340a2afc6750abe0efc1e187e71a11157e2ff81290abe65243f38da28bff48f440a92528abf37b41bb8ece8a97112404a83ff07f60fbc1f683e90806110cab4854b078a157c00489f68abf5a5c222833d332a66d42fc830910221c3caef99430cdd152e38483ef08060fec1ff844908860fb41a68291012a0fa4cca82ed86020944133854b2d160bb22a5c2d91142227ca6995932d123054b5b82f3082a305a221c7150bf6110a224c0950892152c1e183c505e62ea22a5c449052202541f782d90a96137c3f38da932923b5a2a5c449052202541fd83ef08060b64179854b113e564cab0855f057e1f9c3848ef11e0a1dcc09496872c8a1df410d85cd0cfe10bcac695c28abf1f9c6d4454bad16692c67741898ee60622277c3bf0786338a224c09505220c042ea96af0b6250e4176c2f3058f1f9c5d74291812a0fb414882c705da112417984ef0b621754a1c87e71a3113be3f38e4889cf1f44acc42ed8eea062c1ff882c858f0bb4c6b82ed07fe0fec20182c709bb1c54221d92909122de427742c785da17fc22182ed052202541ff83fb07da100ca998747067a0b1c29283c50b7e10f49ff444387de0bb4148809507f60fb41f4840309ba66bcab496450e120bcc4c197452cee2fdc3de84e730c611cc0b086a5088610f49ff8e3d1aa9110e2848523058e2c3c3fc844289cf57e43de871d0dae30ac33482c718ea33ec4ab8dc289bb18642d682f30fce346467a8dcb0dc2292a176c7db03160ffc41683ed052217ec22482ed0fce38e2224c7e719150bb61f7829107da0bb43f38d7685db0fb41f783fb012a0a442fd956905e6100c2fc82d904ce02f4b448869287a5b5c3f38d191b960f0c4908445102a453a163c7e717dd0a4604a83fb07de0fb41f482910ada66bc17982d91af2323413382c70bf638ecb448869287a139c5f842c79c8a32346bc870905da591472c8e550ae6176c1638e3b205e64a2163c4c5017a10ccab491b116b646a2148c3fb0ada100c1f6809507d2323472581770baa0a443ed8bf1030a5a92148c3ed07fe100c0c581fb2a6600245f8409583160ffc1fd83ed07d20254148856d1c4d0a463f381fb1c4909ceb22870f163502560c5809507fe07ee3ba882c812b0ffc1fd83ef07da0fa420187b704e61c2417982f905ee025442196450efa07ec22482c7329619fc347869503fa152c20a84dd0bf60a7c0048291162a157c3318683141a04f2341cab10fce376c3168af08cc75a5c0b08ab10fce189c6958ddb07923fd22afc1e90675152e17b82f90efa1c2433f994b03fa59140fd82f305b2137ccd7855f0a96164434142c78efa1c24b2281fb05e60b6410d82c7069a198c26f99af0d071f9c6c38d2b1cea1a0c6ed80bd07923d52331d6450b9a0bcc3db86630bf621d43f38d2b1d02376c7458e690eba2daa331c7e71b0e34ac7408e751bb6098c38280bd05fa6b92224c3e90cc609ca20ac77d0e121edcca5867f082a1a5422486af053d025613983e90806025400486648d07361c6958e751d16098c3708a1e8ccb1f9c600409584e60fa404a86638fce327204ad5330e8e5e1432f82f905e609cc1ff83fb07de0fb41f48403012a17fe2018646812b59dc04a89f70f8a38f4292833d0fce34ac1e48dda869b093c5fd427387f60fa4139856d193d09ce1f482730efa210c3bf876107fe0fec1f7840305e615b46968e9f1b123a0c13182210dfe04a4583886b2b2653ac1a687930cc909ce1f4840304e5103e1fd84031936034c80a4273aa666bfc0048c0283f755a407580c709c60084bd8418b87fe0fec1f783ed07d2100c16c806900ce012c0269afd0316210c52289c3154a08840fd8adf0fce2b94a3c86a515b21a0c7ea9315038649da0fdc0611439062e1ff83fb07de0fb4201818b03f609cc2b68abc84e70efc1e18a71160627e20fddafd03f609cc1df83c3078a09442078a931606289a207c2d905e6099c511990904421bfc583886b0f266572139c40f04e615b4533440f8ada2da2139c26706021dc411086ff160e21ac434959329d650f41a7958b04e627844ec947931da274a139c04d009209ca0fdc30135fa0134024800d03f62da44f08a670ee2088437f8267160e21ac4349593287a0d3cac58273b4b607248a441fb878a09441e2877504ce07ec3b882210dfe2c1c43594eb0cca1a043d141fbb5fa26620c5dafd0092012c1ff83fb07de0fb420182d903160c040fd8273081e099c15f9a4b13ae22844fb94d32d122c5c2fd8f511675103e1809afd009e012402589b514b63d4452886450bfe2934bb58a4883f7013c026806700d20034a3c86a503f6103c3c9938b279a198c33089d6881f2d4c2078b628cc701240258662881f0afc3418a5e83f7013402593d725320d1c9cf418bb5fa0124025806700d20fec1f783ed08060b644de8ab3031609cc0069479156e1a945568683266e46740e1929883170fb416c83ef147e26f4025840307f601244fb87db0fba6bf41ff83e90f6e103c00c801d0092012c4de82f304f2)))) (q (q (ReplayFast.packedGroup 6 0xf0c6e641f383e6384c70387cb03e6384c2e294af030a37fc6ed8c7d17b605b40f98e131c0e077c2ea80cf0a0a1f320f9c55f1bfe1ef470a870907da31f46e5955d332a37d42ed94af1bb604a43b9830104ce15d40b599291be21c1405e84db35ca1364706821b085e07ca2bad4af1bb6099c18081d72b1602f444f8df12b26666cb5b877d1c19157e3de94af1bb6157c6fa85b11c2a137c6f883ef07da31f423d8d671b9605dc858954a8abf1ef470a950d18fa157ca578ddb2ab215a60bb8501060206243e08f868abf17ac2f38df109be37d22aad3412346070c94f454b8ace141cd1696348a7f03a4078870b00ea01dc186844710c914860bf90508a0b0ff49634503a01e31620fac3ef03e913fe2508ffc89cf03a4c3e44dda52e06f499a44d58f6a1b9c47e41bf864a25340df447da58e4bac0d181a723ae424c4a6847c896717b4b27447d8f0a0c921c2cb4725764bac4a6838488935974b7c877f0fa1111627385552ced0e160e3838488870014b124415a8561ba44b5440f879e0c1469343a18172180c48c860687175b2c48b96990172269a1a6c1052cb90cce1998520826b055cb4b986f02690b0611e834716610afe35f9aa8857b0584c0f962d06c624a2149c3310e410a460a19714814706bc40580a283fb097c0fe42898ef60e841c5421f8252087a139cab90b15087e17e963082471dc4091421d8dd211fc38595dd109e0a4cbda41d397e231146138c1b03a630f20fdc7011f01048e37f822129d901c695493e1068e4e8a009c0132c8a01c4148809507f60fbc1f482d905e6635c2b6821d057a12a46e3401380e20254148830103160ffc1fd84030fb60bcc416856d002666bc0048b7f172e2e545c787550b6200da009c3ed07de0fec1ff81fb069a15b43ed818b105a0bcc091807107d2100c20a86010012087c139811f002658e45a642738ada618ca9c8b4c843f0fec2b683ff08061b2c2bc9627169907ee1fd87db03160ffc0388291012a0fbc1f482d905e620b42b68d55019e0874d368b8317222dfcd208b948247048c1ff807109be0fec1f683e908060bcc0fd86cb0ada3554ae141fb8806062c179812307de0ffc04a829100e207ec26f83fb07d20b640b082730bf60024d7f82bf05e60b645cb8301188e087c13388a110c60a2462c8c5318a21d9c3aa85012e2d0a26370828903f20d0c5c785b113e10afe17982bd96fe0f0c5cb4273ac8a55ac3a3856d067a355410ec21d057e087e63787e718e1087666b87e719b1048ed7f83ff031601c40fd84030af2048c0048d1282471c545e9864680e3062c1ff81fb00e102b6316925a80e30fec2b6870907de048c20183e907da0fec1ff8095052201c4056821d088a545210ec2d909be08743bf830104ce5b4c450889f29a6564cb44821f05820af41108ee504e63eba15ec30105b20874b69889f2b26099c45094d32d120b04774876702ee0d3c15e81c3030a4ad2160cee90ece086c1a684b30691087e2d6826706025b4c45094d32d12228c42088e902ee1754aa586ad29d2061460d81df25720d1c0e8421d860236ac76c82672d12135443440ad80e2048c04a829106020fbc2218715089202b46d58ef31e1668f426e8773328a537444f95932d6e0874783842f2c8a1734d4e421d86025a1cb5b821b1e0e07ce3be867e815b02b422484430e2a01c4091809505220c041f783ed07d2100c3db81f31b4a5b4c45188e9084a19f47d7974505e61ba4cc7884f291507ce0bb83010252179c28096dd107623540e88a310ae6187c2b440ad8b5a1124038812307de0fb41f480ad1e1617542b440ad8b5a11240388123012a0a4418083ef05b202b42b985770aea36945968b291de6099c2ea96d311ae228445185030a0a534c474954b0d5a11f4a7482c1043a087ca6a40ad8892110c38a807102460254148830107f60fbc1f484030f6e07cc6d28ef32da6228c47484250cfa29d40c28c27081e149405641f385221d9c22480710246025418083ef0252176c0f98dab02ee54ec28096dd11a907ce14881290ece1124221871500e2048c04a830107de0fb416c853f09fe140426e8541085e07cc78386ff04425adcc8394e883e71edc3be867f2f6207cc39044dd852211240388123012a0c0426e453f812a0a440948767089201c409183010a7e137646a84d5a87a6514ac5444987f615b2221c40307d20fb41f780712ad218040c283252cee191a038c3fb2c4a0fec04a82910246110c2e685f90bf60fb420182d909aa13740b5942b089201c226ec2670602562c45088a329a62104b448ed1183604a454744d588060fbc221844580120942038ced1183604a4038816d03be111491a444984ce6994b448c1110de2344b42444388860fbc54f99292ad1110e1fd95330ada1d1c1f783e9335e0bccb228123012a0a4418083ff08061354192844908860cf407f84dd15d2149453b44dd9b763ba478c84db1df113561fd856d07da0fbccd7870902461edcb4b96772a4264a42078c2704a23104cc88c1a889327dc176ccfd0c71048e22483ed05da5a5c09199a714c659dc296412387d2025414884490a960bb426e82d90b5a048c2af9a010eaa2f6c2e1816d09a9157e1f484dd02460fb4b4b87b70e120bcccd780d30abe2e72091c5ad07da5a5c091809505220c043db875d006e5b344438b590e12) (q (ReplayFast.packedGroup 6 0xebc5b0400780ca018c0f28006803324a419e4007831600fc026889b000e16642634007809a0b0c032806700c601a4c2281df007e226c00c8b0b000e16fc0278049009638f42ce84f309a62c8a00cc04d0dda2c8c16180070b7e00fc032806300360064024806700d2060444d98450906077c2ef893914d602f48ad859922b100fe02680070f7a0ec4046865f0586001c2df8061009a019403180490096019c034818b308a2b0432281df007e6c8c33087551a8228d434d8b5f0eb668041f38aea83171f8c003408d800e01343de83b1009a001c02795832b3d01861f2804d000e0194031806700d201843f1984480c30234030804900960c9400282c280c30b0c025804900c205b41a280070f7a019400d878b070604841f18abb07120bcc13d8ae10cea283c58081dd01ae44c2030c04d000e018457587e12d822b7a046c04d000e02340c581a115be1f8457541a18586012402583c510ad062e026800700ca018c03380690f8a6112046c683009a001c161806500c6006c024804b00ce01a41c18121124a41d4d998755011a0c943e0984513ae270c4dd88131dea26d2046c2c300ca006c090892500d2018c0339b330eaa41d402680070b9a1814303898700c20f14046984513ae26ec77389b4811b0b0c024804b21f901361f682c300960194031808d03ca6bf4003801b003201241f783e90316060450781a1078a05b402681df21fa44c491a83f90576568433a404d809a0124025803f246e070c89a41a18586006c00c818100ca018c0f286af03be00fa046c27903420b0c032806300960794046427987da1c2400382c307de0fa40c589b5137a270cc2a826706026cfc4e941a180ca018c0f298d7000e012402581a1064a1f9c4ec41a1803600641f48180807f0134024804b0ecd007638486d4800f001ca798007003a0f9455e804907ce299c1f48b7d0eda107c83a8b1f2fe228ac13d895900ca018c026803f0096278405e85f52d3a252ca2781a116d21b5c45e886d284a44742188249024a5f840f291488343006c00c867b0e0e249c4458183325d007600383e9076228b416180630032522c024800707ce299c032804f009a012cac183e907ca2da45be8abd0dae2784a688b1f0dda2c14050903d20e2070c0f29096800f001c00681a1003a28b20d0c007001a2b9416181a102da27820d0c1a1000e0034533804f2b062da437f8ae505162df43b489e116fa299c57282c307ee0e0c54c83bd125e282447185cd165e17a45a2400783420b0c0038ae514ce09e451689e102da0ec4145dafd0e120fb45b49057157a1a04cf34279800e00760d08a67003a0b0c031801904f6522c57283c104ce006c024804b030227840b689a91142218ca698279160a1bb458f80bd2d1244ec81b828107fa44cc898833912da443213cc2c300c6006413d948b009a0124050828b206e0aec842401d8586018c00c827b2916019400d812107c606040f28924800f0684161806500c6006c00c801d00921ed437396d502420604a2d948b04f20e741f686830e021c3c4e18a4515d6210c23a8ac90bea02f4003890488eb1ebc13182c30dda1c2c56386d50dc611d4244880315a623a40b784b28e1f1c3c52f87e514d51c3e16183c10e1e2a844dd81f30e061d8ca388a0111c617d45408a87288a29fa387c2c307820bfc3878b7713b22d8c38187691402238cbe58b27167e511458c470f80ca018c03380690e1e1f94c22470f8586019403180490096079404683248e030b0c4f789b313fe289c4fa8a35077a1d8c2f0892e873b516cb6a81a105860e744f7870f13fe27e451389f535fa0ef41bb99ef14450e76b6a82c300c6006413d948b00ce006c0c08065024201a480a83f735fa0cd20d0c2c300ca018c00d801900ce0fbc3aa83eb29160604387870115ca018400696d515be04841ce81e503411c3e51a8a2d001a1d82380c2c3003600640c080630eaa522c1f583ef00ca0074033870116fa1c3c00696d502da04845508211073a3454050871c8e030fac161804f0f961e2c00695830e0227845b4876d0bc2672a3e5c0650586018c0f28049003600640c0804b011a0c943f289d88f8b1f844ec47c18092012c19289c88ecf49348a481c925691d863f28a268eab09a4174870d259d0e0e3bd83828cf7013c026868f0cf50b060a282c08e3b57a458546d78dae299a387c06500c6019c03498448e032adc0068abc8daf2da41108abc8d9716d454846bb8b762dc21c1c04d00960e0a0bdc26302f51abe4218aa5044229122e8c70d05ad0e0e1c185d085870b0c4d29aff135a00343f2899c89a713dc26942c385861f8c4d64683809e013438398cc8c8b013c024804b11250b0e3849afd1332254c0328063007e006c00c804900960fb44bb83ef062a1bfc110801307d2257c4be818104ce0c040f283250fce2674c2a89950586262432285fd131e07844c242c3809a012c0949ae5058648da337ca17357d13ae3b888bc87b3042c6da8180838f45440e381c52249094eb7084732a32094c3c1871110b2141cd13815b00fe13ac06283d88cd31a3cca5466385f61c8231cc9370e4117fe3b985b11405171638488c682031bac3dc8101146d162eb4288cb287a562a156cfaf35163fea135c26b2d921c34b9286eb05d268640f582ac8aef1f9c0f9457596b65d0c3d0455f99f6) (ReplayFast.packedGroup 6 0x1fb47fc885506b6089c7f04133868a017402d813f1e4218dc31a86332f265d64a628535200a10e445c885b044e04ca064c05d00b604fc79086350c6603a406497932eb2531429a9005087222e442d870f02673f841ad83651ff224a40a58f688193017402d813f0c6e18d43198027003e04cc51780fd01920adc7b484c502963fe41ad835f1fc2089442e88bb086e401423581fd06f51c3e31b8633044a089c15b8345018e007cacc4485892a1212380c4cb235e14b2359c7790a0e1f4c42f97e682ff05fc003461d8bee1b4a2f7c7770d261e8a2b5c5330a5e14242e5435989b604a42f8843306b11286287978b094215aa18dc31b237117ae3f38709082a17ac82b83ed17de1dcc30e85ef0d661df434783ef186a0c54322863114f6099c0948a250b5a627c6169891043619fc68398e88d670fb45f78c3b1e12191422083148c3b1d743ad81f334ae30d22f7c3ed17de24d4a349a4b0a8517ae3f383ed0e122ebc5f782650ee617ac32285db2aa204a444f989f2ac2086c2f78c3b0efa19fc334842f186a150430e8a7a8bdf0fb45f782210a8517ae18082652f0624d220ac4150e02309220ac5eb18521c243598c2717f2004c20a83b90bde0f0c5aa969b174e5f4cc57441597f217ac61483ef062a099c3598c271a52308436c875b0c8a1dd41f68be706021c247a899fd183e16ec20a867c8d6717acd7f8c288a2f145c01545eb83ce00343f28c2489af11ec2f5817709ae1ce439587310e761aca103c88b040d1c063f287e718526bfc61346ed9dd61f9c77646d79902080462e400f801e601a2c9c5e70b25198ed62968e89a714341898720869745dc9ff42c3a206436c917428982de593a04ad8d7051217ec04a8e8c85130fbc3ba82891cd6025474682c328550a26128834b05120fb4713434bb1ae1dd43db82d78bf21b9a144c77531ae1edc64f8e8302521dcc73b86012d0a0a2446687a32b2614241b8866306950256c6b87b11a523a543ba87b707da025464f8e2705ae39dc26f95dd1d0639ac28095fb11ca55848658a311bba15c4b4d42d78b12131437340c588ea0314178949b05ad0e561ca807b09a5155e2838ffd00da15f42ab44438886591a23fc90312890a2634086931686210a04bc09728550946128847f2daa3622128c2890dda09446bf831518c20a243c580cf0dae362c2b983ed1ada57a4b238a5314163602376c7e71b11094636b8d8b08fe3624144878b04a21dfca9996d5019d094636b82511b151b5e3f2828888ff1f9c144cd87001a362414487e31b150a263768d7d09be1b5c6c086ed1afa35fc3ba8c610512688c3d08d7b0ae257ec472956114620fb46b642899a52360c36b8d811afe14043768d7d0f621a0434988430ede11fc6bd95fb11ce23943d587011ac25b7c8658ce71ada1bac8fe82888e031b5c6c095fb11ce1eac6948d830b9e1c040068d890eb6535cc7e83b903f2349a380c6d71b0257ec4728d291b0618c463085cf0eea0bec1819623166635b223fc69331ae1c543db86e908fe273caee8a8901a625d2376c4c50dae1dd43db98d70dcf1804283857d00da3ff43f7936f0aaf12842b596990aad1b5e36b98d70bf635f46308f371afe1dd43db83ed1ada04a43a18aed0e5a572c42185750866495c31688430aea10cc95046d7b1ae1f742fd8d7d1e6e35fc3ba809508021e8c340869310861c8c5a186e91af50a2e0bf828a8d5f065c99a449f893e26fc08881be8d3b06c44fb468390422752173c71705cd19ee38897d08ceb1e1c4dc46618eee1e8a223cc1135fe304a129c44704a5197e17c84748c8b197c3228b968cbf0f645cc800d1f5919161ec87e3173118e63bc866100d90f6632286390bfa2e342fd8b8f0b9a6bfc5cb83d90cea2e24a6b87e70eb6197c5ca46758cf618e21ecdaff172e0ee433a8b83077e0f6233ac6390cea2e2433dc0132bb919d6d7f8b970cea1f9c5ca8775283d19d632286390bf62e3c2fe8b8d35fe2e5c2e695e711ce513c1f68b850d021f9c5ca83ef07260c5450a886d2b962e4a161c7090dd20b0c4b546618a0e3ff40af87d28cbf34a45c84639b5fe2e5c31c86450f6e1dd432f85071ffa01b4250815f2359197e3308681171a197c5c98b8b0e121dd4322860116862e241f484148cc3197c38487750c8a6bfc3db87a30c0214243f783e907de004cd398b4c8cbf1dd4ae395832b961a4c9b7806d309e00a41f788828c8b635cd7f8d128c731f9c5ca43d987d22e1a003c00707b117a600386388203001c0804581800e20b226ac00709a90a2600382888af3001c2c0426f800e09ba054c007015113d60038b1287eb001c1fa4395800e0e52279c0070d39134e0038fb0899f001c63c4003800e000a162c007058900f6003803c8997001caf644c7800e2702259c0071f5111d60038aa287e7001c1f94431800e250a103c007040d0ec60038a6e873b001c3934383800e23f219cc00713d90bae00389c68587001c4c042b5800e24da145c0071239096e003825a84f3001c15a41dd800e243a0d0c0071131062e003953e823b001c17540ad800e21f2046c0070fd101fe003857880d3001c27a4067800e133a032c007099500ae003802a80c7001c03f4061800e1e62027c0070a520474536404d809a18ac81a404d815a4a9a025d7d50b1e012623c867c807f1d0c2e5401b9262))) (q (ReplayFast.packedGroup 6 0xd14021805100be015c7f88a9f1f2e06340f140579e42091c11d824904823fe47f0901f1fa261a40f58329065a01943904053802e3df40218051037a070c7cb8f55153e3fc4070805f048e08ec12482411ff23f8480f8fd103d60d541699632808f00e43158fb28073010401c4045914e22c400b8f7d00860144319863108d62a2c11b805f01b203947aa8ff117ae2bd412d8255203e3f847fc80571fa1010622e900a8073229c41188ab116a00d400b8f7d008618dc31a863300723da407b97370fd601047cb80451e76020c7aa989701d2131421b900530324074805860f315e4042022c039114e208c00b8f7d1ed25cdc31a80351156010c31b80f70fd637bc0208f9700a23c843c2988d1eaa61cc0b18ff9063e3f4414e8ff1048e035c02f40419ed2005c790816b032a021c79d80891ea900e64558035002e3df40218f210c6e18d401c80f501fe1fac3878f96807300d445397b3002e3df4021805130fa27740688ff100be091c1208ff9066e3f4200bc05b0082407401c8f6901fa005c80297b9008d005e02d80391ed2315c29a8017200618cc3188ed3116e22b4272403980b600e4020901d002e400c31996f90a6a011445b8ed3200a154c023d0110c1e402a022c05b00720d347cb80f9002e400c01a86370c6a18c445681492022154c802804708aa1fb42108087010a124c7aa88f71e75010601c8157002e400c02d863303765be44ad90050a6a404422c840d101a04ca01ccfb32016016c01c401780b6402c00b8fb3007318a430b901112b6407200bc0451f2e016cb4b8f6900823fc479081572df259740138025003e041c046901f0072014c7fc84cf109a62ec40f8fd1002e0326c398f3a811b016cb7c853502ae5a5c7b4803100823fc480580e50c6a18cc318824908ca032434390111216183c45a901d087206ec8024053803e00940138f691e4200e47fc84cf048e053cc5d8fd08073144c50b866f007220743c1986a808b016c805834d303e014c7d94041808a3ecc805804100a718a48084041808a3ecc1ff8ff92016016c02886370c6a056c2378053203e09745eb818b1eaa03bc0208f3b005e020c04687410272315c07a8f69124a003a046c6350a6a153c2a9901d200a2b8c40b843480a7056c071805b00a218dc31a824b08ca014c7e8825500c625ec0778f551e760104017974f010603243f580f50271014e125805b006603243a08c571f2e3da40a7972b022901161ff8ff900b60114808846f098e0234084901f1a8e09547f08fd12cee00cc319863100a6032402b88b8808b03c40ab83ff1ff2402c02886370c66118c08c8af500c63f8411b825d04aa011480f8fd1028600cc485891111da017c42984c101b2089479d8f55056e600a08cc46302ae016c31a863308e211a480f90050286242c45a985f0871044e2938f6880b70d5c1b38fe100b640441a286370c663fe411e822710aa22b408981492005044e1a28ff906ce3f8411e86370c66089c42a881b00b6404442e89110286407c0a68f692db221240a78fd10232194cc5d8029306a009401082592e6a25bc02280510226045c07c81511f2d044ec5d8029306a194c012802104b25cd44b780310c6e18d431881130fda05447cb9753285605cc0b88e8682a306040c1891b11161c1cc3541198ca662ec014983503da009401080510c6618c408c8e0501f23e5c0c18707118d053e31b8631063e08120a6c05b20223fe41a286370c660d9c7f0823d044e21744888143203e3c8407e8155029a400c090800b88e2002c19982590ca61decc38414d868a18dc31983671fc2089c42a88ad00b640440a4c6350c6220d20a1c6330c621e5c12584670d1104ce31a863108450426127808c8193154c802804700a2014c22d987880bb038c805405b9e42016c28d8a1080b70d5c7fc90030192016c1a28f210c6e18cc02e815b00a218d4318885510a622b444884e508460df480284610f16154cc31901e80b73c8411e805a819304242a4991880bb089c02dcfe106ca0db439040538c6a18cc29a8553200a116c21c40519e4201447d9814902a2053c0a18f6920223fe47be805306a60d7c494405380a23ecc0a18f7d02923da407e81512022017431a86330c62315cbdc85350a4e4014c33900280a3017402d86350c620324028834d1efa05040a28f691ff207f442888a706f5014606480511ff2052c0a28f692d2e3df2028cf9700a23da40a08f7d029a40440648f2108890146064805d1e4218d43198711116e01447be8c572fce14d419784390ab64012028c05300a2017402d86370c6a18c40a380fb20221c5c099884710a21fac4538087010a3d5479d984d092610841ad47178e222434064805d00b618cc31898690d0e407a388c05d00b618d43188849115a04ccbf38f7d06f7051c211901106b7149c80141338c6e18c409940c980b618dc3198631068a0324808814d028e054c7b48f7d1ff20d6c7f0822710aa2124bf38133862e0cdc09940c9868a014c028805b1e4218dc31a863301923df40a081451ed23fe41bd8fe1044e215442481fd1f2e03ec3f6870f810e02147aa87851e7507f631b8631351623fc0fe437b81923df40a28ff902823da409f8f2106ba264a0fec317026708147e840c9868a014c028805b0c6e18d431980c91eaa04cc07a810501fa3e5c7b480870296) (q (ReplayFast.packedGroup 6 0x44c08a811b026602141f783ed022e05a46388ccb3496140441e95e482d300341f78d2907d21dd4a9983ed0226045408b85cd023604cc042830102d21d6c66289eb07b105a636f99fd29ae099c63440859922327c64b8085193251ac64a4133801a0fbc69483e90eea54cc1f681170bf666bc3a182fb0e5a572c09982511922210c6498c9508fe1322099c7b3026605a46548c63194e328c3b8822104ce692c36c87f282d31ecc36f81690e521d6c6678c6b1dee32d20b4c6df2d9a67f4465826718da31944a28c668267334c6568c7119723c4436d847711b1046e089800d070e191208bc5cd0eea323462f8c851906322413385bb0eb61b7c53d99fd126a1cf417d88e12bca1d0c643411587d202b400683b916aa3d2c6aa41138e123c9c056c01305f202b408a840305ee0e8409940eb8a4a191a056c2f905ee0ffc075807b015a045420182f902260bdc1ff8119132e1ea40b4869b085a009c09e40ad822e045417c811305ee0ffc17780b9001a315c08c87a90e36197c38c811b0b961624069874d02f21674056819482f3100c0bc84c50c0e191a0bcc40315a205e41fd86f682f304c4026864502f204c40268ab101ef06f43fe40eb823203aa07ac0f501ed002e00596d883871ee425041bb8f7224620ccd0bf20010656ab789ae81b301f406c406980d20a2a0c5c3bb11d505ce014867a82e31edc22441638a3a29020a8c1611325053e3849056829b1eec269414981ba080a0a1c7b1080904e60768d4c82670464323412d83ce30a208bc2f905ee045c08cc5830b0a018a08bc4031f5d045617c8ffd00c21a84036411387121dec2c041098fc616fc7288dcf0cc6347207dc6ed0fca262a07cc0f901f503f634b87e314e503e63de80f907920efc68740fb9a36389c1dd8dcc81f3157c6e040f797c22fc41e18b9e81eb03d41e29a9e81eb343c1e68e2681d7197c3d440e58fc62972071cddd0fc6377a070cc9d001a327a06fd6530971036621494570cb5032667e96fb018320a467940a38b5e12b2046d1df03e502260c299d511a66232043c773313d02163bf95330efe1edc2fe808505ae3272041d36f0106155a042c7e703ea327a041c7b70c7a0d44053405f9f461ed43dd87b900ae1eec3dc87b70fc6158201ac03500b76134c0299d92e49015e5e6805a806b015c273803525e618b4962403581122f441fc808917a2017c0028035002e1e9202fc089002e186201ac089002e2f4430c8745000a1f6c3bc86070c0613842d4401780ae14740448f9517a2269c3a58161002e02342a8846b2e76113c271843d1979005e04480570a3a3e545e889a7002e017c84d80350a6a14ec65e87db303900d683d8bd10a4e021422e84bb006a051407d80431f2a269c05190a51336037c33e82c10a9a021c65e80832fc9028e22e8035028a03ec0218bd101c61594160882b010e020c400408da692063c87b408989ce015a041c243048e020c14d9086810f2c249884085a67e063c8774083a612063c85c405fa0fa063c92e405da202066c9fd405b8746332a02bc93100ae0ff46798acb0336419202bd1d52122014e088809d035a33cc1fe893080a303b4c2340478ca26af2022c35d065101061c79a5f067500e63618c44802f2844b4b400f802e003c80b4017808e404401c85232005003e0078fb30c46402a007c0392006011c808846f2016005c7be804300a218dc31a816500a63e5c07d800f1e7600bc04287eb103201047aa80e900c60114b978f688083005c7be80fb03920102022c6350c6e005c7be80531f2e03ec0078f3b005e010c04287ed10aa402c06f80392006011c808846f00a201d411b87fb008a119480f400f808e404401c9003022600e480180472022148c80b80171efa014c7cb80fb2016010c02886370c6a00c40cc800f0102021c7aa80570a6a016c305901c80b700e4801852301da2dec1f780c680af005c7be804300a218dc0cc80fb006218d400780871eaa045c40c88b5010218ccb79901d336e61ec262843b2009014e023901102ca032402390110072400c2919017002e3df42938f6901ee0594237900b0086014431b863301be06bc05181171eaa206407497a310a6018c15b8237044a60247f084652092407a023c6272015010606c80392006005c7be804300a218dc31a87ed0082209c26284cd025a401429a963a808318dc31a80c08073402c01c86350c622b7201cc0410071011600b8f7d0c6e18cc0b084b311f23fe4d748fe0807300e47d9805d00ae3da401a88a7008e404400b8f7d00860144790805f008a3fc4123823b049209047fc8fe1203e3f443cf8283066e684c1ae8970808b005c7be804300a2229c01a805f046e011c80880571ed2058401c8fb300a622ac41288b5115a18d4319900b008a3d54075897b151611cc802901f086e114c12284c51fc23f44afe82cd2ede3e5c1a28290808b011c80880571ed2058401c8fb31152202445588b5006a016c802804501de3cec041985b0a4a06a480b405b8c6a18cc0704057806a229c01c8fb300a6011c80888ad108a22ac41288b5002e3df402180510c6e18d431980f70fd60204c0583450112017c02d80571eaa3fc40418f3b01de02347fc825b201611ac80280e1899a10da046c0171efa602c1a28243047a3f445468fe0811300e402e8fb280b7005c7be80533016) (ReplayFast.packedGroup 6 0x240447887f131fa1f1c0fc9a350951021609b83e9010a0fb438480ad02263c9c70c411387d20034042809507de094402483fd1a521a040de890111e21fc40a181131cca1d6cc7e85bf03f26b7cd1a8d1e8287021438483e9015a3c9c5fa40858e1202b4793808482370c0413381d4810b050c180811b010a099c694800d026e1a043498179181a075637f822110da679cb188909039269320bcc30104ce05b4cf38ec3367e3afa0a1c11b010a0fb4694800d022638cc718875b0db22f8c0b690f32be104de6b2804882370fb438480ad02363c9c642411b810a099c694800d0602044c6568ca70eb61b6407cda990c8902161f6870907de02b40428f271add021638480ad1e4e012420087091a520fbc3ba800d1b2e364c3ad95d51ee611d418a85bf2fa66804674404987da1dd4a9983ef0172044c04280490bf666bc0bc81370cfa050c07c8d6f1b2a04a42198aed0aea495c0ef831481f3050c08983ed07d20124cd781370cfa05e408d8085015a00340ea83b916aa021c07c8cff0602136c76141d5810a050c05e811b04ce044c1f68049335e04dc33e81790eea54cc2e68d29001a07547198e310eb61b640f699fd05f61d0a0f6c3ed026e044c00690f317c50756d2584410252228caaf8ec31d7e21044a08a7b0c4a07520a1c11307da0fbc02499af026e19f40bc811b0eea54cc2fd80851b1a38ac0a184411d4d04de09b814302f2046c1f683ef009266bc3ba95330bf6021405681f51e9607b20fac13702f2046c3ba9533009217ec1f68d2907de00340fe81f51b36366435d8d7083fb3b7471b86bb1dc907d608d808512ae04dc0a18049335e1dd4a9985fb1a5200340fa84411da21aec76641f5826e1dd4a9980490bf60fb45f241ed99d634f468884411a85050e08d87752a6601242fd83e9015a00341dc8b55010e3e4c1df83bb1a8904de08d808507de02b400681430c621b6c09b83b916aa021c0c484ef19ee0eec6b4413782f204da0f1c515083105e605681698d261c9209bc0850236050c36d8631031213dc23b83ef009266bc3ba95330b9a1c24056800d02d236946db81370dfa251434088d1316e676c67b4169810a046c0a186db0c62062423b87b307de0124cd787091a521dd4056875b0b761f1c49e89351186233ca349463013a05a4878995b128a098467699bf316e06cc62a874282d3046c04283ed07de35d4b5183148287046c1f683ef009266bc04287091a5202b4006814302d205e436f80bb0dd662dcad686810b761a9c0c48da1168636ba0c4c4770f66099cb4287052a7905e608d800d07de34a41f68085028605a44ab85bb0d4e0c5423b96850e0a291c46541699c9e36c4d359a4a8287046c69480ad001a0ee45aa808701760f0c1dd8e088237046c1f483ef04a20fb402499af0eea54cc2fd8085022602b470c8e5f0cfa1c9434981bd1086241c4848221086623443fb957282370fa41f7825107da0124cd787752a6617ec0428113015a1d0c17d872d2b96210c3928681064606f4b18890702522344b428e6e8093044c1f4804902d2046c0a18e631a520fa474383ed1c3e003404a83ef04a257540de85bb2165050e0b483e9001a012404a87752a6617341f68d29028605e471081e30eb6535c70e417982d20fa40068049012a050c08d83ef04a206240bc9ac1127a513caea81bd8d021a4cd794189828611e41f4800d009202542da811b02d20fbc1288d290eea06cc3d186810d26210c31986ff10da24043f88a471e1d050e1f4800d00920254042811307da38640a187372d365e742b8867d17ea16e4505414382260fa40248169023606f468f800d012a34a4732875b0c620fb470c83ef04a202143ba95330b9a06246e881e70f5215c42be814283cf1a0434996df108623cc457886c837b0fa400680951a52399436c875b07da38641f782510e1202b437598b72b5a1a045fa88430b725e344364189ad365e742b88143828619f20bcc7752a6617346948dd903c61d74a6b8e7c82370fe40b480ad0e4a1e7cae1404987d202b4006804907722d5408d416987d202b41dc8b55001a046e1768087815a3d2a024c049001a044c604404987d20034043811b0092078c77940498236021c04281130eea54cc2e683e902ee05a4a1688a311d2163c0f1804882d30fa41f7800d03c6369208dc08502261dd4a9985cd07da0fbc08d8177022a51fc255967b1add046e043811307da0fa469483ef16ba078c71f8eef1b3e0c043ad9a08822b1b7c23c86ca810f00341f78d2907da1dd4a9985cd0226021408a811b0e7a0c040b48087142635e20b4c11b06021cbc00683ef1a520fb43ba95330b9a044c04281150dbe1f1ca6b89351ae651a44d48be88237021408987752a6617341f683e91a520fbc05680b91622021c5ae811b1b4e1d6c01b8cef0dd621c4373411b9622099cada99fd113e1d6c5998e46810f0fb41f7800d1b56392c09487752a661734006826734961104043889f04365df4ae581891e0d045608a8e331b2e59cc75d4115822a35bccdc8e2e822b04546c98d910eb6062208ac12904ce1104aeb8087280e3ada042c1130eea54cc2e683ed07d234a41f7800d022a045c08d8133010a0c040f181bd02d232b46318179194d078e3ba9533017217f437341bd997e330463381798eb6681a0b4c00d1a520fa43ba95330b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x174c3dd85ad0c760b2418a8c270e1a00f431e41378faa170c2e487e3176230bc1328f5d0dd25dcc61b8085015a1b7452b95dd2b5a1db460d8c3d343e26dc4a541198d66061a054c13717ba02a408c87e517bd04de08c87e317bd0466d7f8bdd002e15da08bc4832a59045633f98e90cf102a600681f2810b0fac024c3e5001a0214024811502260f8a042c389010a17bc09b4085815a1bacad68085023202b437595ad022e1f8c1f28251077e02b437595ad010a633c00b8c731b661b6450383150b7e58ac49a88e128d222340548dac826f0f941288085319e005c006878b02320bfc18a81370eba16fc3f1803719f104de1288db114c229946db8dbf19ee31c437d87690bc26b849b04119802e00346b487e31ad50216bce8084822f02e41c4877b001a045c6b496d106060f6c00c4117801a005c6df83e504a236dc63885e10c9a251ca1e98e106290336066870b0e99045602483fd0226281c08a80a98dd60f94c6780ad002e5b04b67891b02320c3c8fe860709ea09bc05441158712281c1f2877b002e00340c296c12d9e04643d18603022a172c29182f4822b02e44c1877b02a215f43a9860305b634144df864481af045406b9880822b45e406e904280930e24056840b07ca633c3bd811301720034a93966d1476045c3a8906d014e5cd41b08279315e0aac07482ed1e4a01249cd97a51812308c2984049815a0e242058117014e62bc074836102260f9400698cf2cda5cd4836827905560bb409980492b9e18548224049801a0e24056840b022e029cc578f250272172c29196cf0b5a03a41b0811307ca633cb36973520da09e415582ed02660d8c57b80d10ef602e451d8b2105f60d143c59ad30b9a01248f99059218e090482a94cf1602117408a40498226003417680170c8a105402482672a9e557c4a0894f0c9600e208bc113056e045cb604133a72e4ed415d9196822f1dec1c480ad081602e451d966d2a4e0f94c678345001a62bc26580e9231a1c94d4a86930e9e1d4cbc082ed06de08bc3fc81170c8a34d4310851926f6485c9e982e525d1045e28c80c0822b0a04870411381720e4c08981150ef6045a08ac393015a044c20580a5002e0adc1fb83051095044e15b83cf02263cd404a4113af3a0f3c00b82b70d260fdc042c39301721dec181811315da1bd2024c2b7002e0fdc0248017001a1decc678389010a3a5c75186d90eb616fc09987c7127a04543d1413387121dec00b80b9001a0ee47b2811786060064b4c41158d02005c0068ea3319e3a5c3d5944f31fa07e40898ddf2dbe34bc37580170d26210c34080ad2d9e3a1457e88711cf1044e3bd838a810b1f8c04283890092003473581130bde210a089c00d0bc219344a589470f56233ca839685051239dc746870b001a633c74a80ad0e4a64343408d2d2dbe3774181891a810b01240ef80ad001a577437495ad10861da43f18e77312605aca1580568093005c0068115002e02140068113009204cc08b8c12826759b415b8017015a02e4aee86e92dee56b4119813317e6307461f85df017a08848ba83a10c0a0ff420087790a1e45bc8b6885f147644445ef4133acda07641fe87e3015a1ba4ad695dd002e00345f88c3d2b2a306ca689893176205ac5c08e232ea664bc10a4113802e021415b83f7002e02b4043811317e62f7c60982fd0dd204ccad686810d3630fc4368c392d2624041b888f115365b7c2ca8bb28227044c00b85e10c9a252ca27800d02661a044368a56826702b43924113826600340894133815a0034349870734e6045e3f18c10810b005c0068085022b0f940244085815a1c9400b8493017200343408693010a295c02481150dfe21b448394eb11a22524b4281171766307420f870b23fa248a08bc5e128e9045661f81138fc630f204ac01707ed021e05684b6810b1a4c34d8681002e003452b8049010a177c3ac85db0bc23a6c30e8c28810b00340248085188a1f6461e40858b7602143f18c3e810b1bfc436890129d623c43f889492d1e51d45ef8c393202103a024cf631809005e05c800d0eea0fbc69483e92a660fb42e6804903b210041fe81370d021a4c0428017010e044c128809517fa2f845d08a1d03ce2f3c0f48018812b0fa409b8693001a1dd41f78d2907da54cc2e6804903b20ff43408085002e021c0898843012a094424996fb33be10042e08115079a028487490bd0b9608847fe85fb064504562e68d0f037a2404483950711a20a24b428d250bf63482089c113022a0c542e0816d078a592c67280bb21c65a8a08acee1022e0f0c0078115026617045864133831216ec099811b34021d6c619413397ca666c5f441179dc202ec3ad947d173e046c5d64113822e04cc08989571a3504ce5f8811b1879045e18a895719ed044e0b6830102365374451858b11d23b94144999b1e0d005e04281370d261a041f687752a660fa469483ef001a0f6408987b3002e334c6468c7119b21b6c37f99e7152e015c23b85fb1971005e08983d9010a124c1f687752a660fa469483ef001a0f1408b8113009204dc1ec83c5010a16f424983ed0d260fbccef86a30d020ff420087752a6617341f480ad001a0c04b5781330f4a31a466381850b9609e4cf380172735044e0248085026e0f642de868107fa0fb41f48d2907de003412880951906326436f81bd0eb6) (ReplayFast.packedGroup 6 0x21c03a83e500c901d6182918d076e1c9479282b30dd6642cc568b652ca21c1cc35808b0d4a5c64236800280cb01141f48305041a1c94034918d076e3c941eb806500ea1c1c34a87231f5e018c374990f196603cc03e8341144215aa03ec3050f76147c390866d355208ba03ac045010e0c14106918d076e1c941eb87bb0d4a01dc238846d1f5e01d428f894d31161c8426187891966159a03ac305068208742974065808a0c14106918d076e1c9479286e509e61c8c43888ef2c1203cc0458075067a0d04104865300ca42d432e4075860a08348c683b7011602d4a208337047501a603e8075034e21fa022c087041a1c941828f39008a058428e81a700ea01a4a49833480d30c141068725008a05843dd918d076e149407f80871e4a01a40488183044e519a117c3e72c1101a6182820d008a1eec8c683b7057a14940438f2507ae08bc034423b841a102a117c3050f76058439282278e6a618a0d3c063096609fa034d46701aa3d745ba81a6808b083479c8087060a46341db87251e4a0f5c3dd833d068221fc0b3988500c65d14c1f87350a8e5c1c4999799355201147ad986b07ce5824104841900d209cc7ae82272642456c14b9312844f461406a9045044b068c055421d8a1263c41b4420d87d201fc04383d71eb9081606e82e082ab0c141db988502aa598a101c7bb070609dc01541fd8d1a119c22d93c083f703b44bf403d807a304a0fcc77900da18f42be869102be3f4a0fac4750e4907b62ea82892dd6590a0f4d143039e491a0d7c34b243206bc87541e78d723f9a0e2c3e704590366d6c937506424f4a059c62721ea408c9564051838a024c076826d0f760144c9783b70e8e28ec0f380b30046036403e81ed041a07a20f6c07d04da0edcc7986f103d310b47e940d98126079c0e2826d00a20edc3a3992f0f7628ec19c94f32ea663d407680b300461d4410a81e901b21c020f4d8351fa5079e0e2826d00a20edc3a3992f0f7628ec3a8882f01250146b36809301da09b4910840133aa0714028863f03ce009408690130429079e04980ed011641cc0c141d5a55e4e9c1a393e4838b61d404941bda7aa4a140e791888357587cb0480771655069e71e81ab13ed02aec998a952216071429b409384da66f203fc3fb00fd00763db801c80ff06f404982f308060c2c0b0807f08de11cc35f80ab2d66647a055c1bd05ee100c17980930616058403f84730d7e11bc17c8a8b0a3a1f3c05684bb0156002400985a3057e302446f93ff26ae069c88341bd880602b4004809308061862055c57f0af601fa049c1bd0ada02b404981bd0f7a004c17982d907a657a4d1481bf0fca33346508caf015631720dfccab01c2140c66441bd815a004c06a8093880602b400480eb012606f42ce956f05de0bccc5a8403015a00240df829f03aa5b543e483e107f6077c13a8b3528f206e430a85e12bc6457cb1441d5812606f420182ef015a0024c59902f002646140ef9a5901f506fe36086c9076228340ca41bd81260bbcc5982f3316a100c0568009030a53cc1f485cb15b609cc0fd86e931ce03fc29480670979024e20180ad0012024c19281bd2fce14a44a696d50d7a1b1436786d1159e286c25e41bd880602b4004809307f6063400982f3202a647c7cc942b04e50636366847d037e06343574093880602b400482ef05f2601406395690042007c24580930e16135456788c71f0640520c4c5892bf2002401e405d80ba4bda00cc533315e00640c481d50c0a180c3e9853e83131edc00c85331fba3f7c0c487d70cae0ff4a264189802e033a064c3fd0181006629995272cda132c25d840303123f747ef81bd0f6e1f7c1f483fd08021b1c5b2801928ce061406441d59fba3f7c3a141bd8a66549cb3684cb097662bc074840303123c945d2946704e630244b2849b20de441c8bb923127fe0614c738407079e0f4486a82111eea4dfa0c4c53322f6003432b40838fce005c5d7403d807a00e43dc81512bd2020cafc86070c723d720a8c21d331d04de31e83310fa5020ea15870907d2020c46383ef1419020e374870907d2065201ec03d2bd230ba01ec03d0fc630c201edaff185e005c04140398b92170c01c8c2f007a020e3f38c2c807b170c01c803d002e30c201cc137010600e40a8817987ce044c18a41518b923d7201cc15101521d7404187b1007a17242d68137007224d447081791852140448f86b1100a0f945f94179807a04dc2d6808302a202a45d989b10b9200e43f38c43127622043ae87bb0c7a0bec18890ab187215bc100841b064e0444c0b41518b9200f4622813787d2020e01e85c90b5a020c6228137082a0f642e7850118062ec413288d707da2fc209bc5c9010600f4622813709be306a09bc5070b92020c6018bb104ca00f462285ad08f604dc1f6864534ee2fc209bcbb118060bb43c0813717e1050eaa5883d2d8904de322954b107a190a041c1510b5a050c163813702f21de42be81890f6e020cc6b418982f215f43bc8151007a17242d69509176626acbb98c3914f601acb4c80a882f304dc01e85c90b5a105400b9509183a178c474893f2ee629ec61c4151807a30143f38017180104de09b86650b5a04dc1638143ae16191209bc0ad2bb900f63f181370b92300c5d885c90faa1ba47ae80ad2b5a30f4aee8c1b2ee630dc36e85c3185e)) (q (ReplayFast.packedGroup 6 0x1474c5780b90e9e101c0b1830701d203c400b869307ee2dbc2e8440d9ece101ec5780f10f361c92202c37b05b607521ffcfa708f9059e38480130e45018e239816700c50fce417824e838f071c2aa43e3860a54a41f943e18a161374975404b8f72145c2f44039809600e21efc04b2b0d00fe025803e87bb012c7ae43d980960f7a1ebc04b367503d602580f481c7012c07140fd809603f202bc04b00ad0f4e0258a5681f7012c07d43c9809612ba0e9c04b03a50f160258f5e8787012c6e443bf8096175a176c04b05d9066602581988777012c7b842b180960ac21d8c04b1fc50e9e0258f8281ab012c06a43a380962ce21d0c04b1ba50e7e0259184872f012c7b24391809638521c7c04b217d0e36025892c8717012c419438780961a7a1bdc04b18110dbe0258b4886db012c51c401580960052037c04b00dd0d960259a9a86c7012cca24361809650d21afc04b13bd0d7602589da86b7012c4cf435580963c5a1a9c04b1ad10d460258cc08697012c65c4341809637ca19bc04b18e10cce0258c8c8663012c620432d80963be2195c04b19b90ca60258ddc864f012c617432380962ec2190c04b17e10c7e0258c26861f012c601430b809630f217dc04b18350be60258c1085ef012c4d142f58096332a179c04b1d190bbe0258ce085cb012c72e42d78096327a166c04b19b10b260258f18858f012c6df42c180963a8a15fc04b1e390af60258eec8557012c764429d8096357a14dc04b07c50a5e0258dcc8523012c70b428b809631fa144c04b1bed0a0e0258e0084ff012c68542798096383a13bc04b195909be0258e6a84c3012c761425d809633da12dc04b1a9509660258c5a84ab012c6694251809630da127c04b0b950936189802a8497326c3418b60828f051c94981412429051e0a39108848b0924345424382ba3e44ace99bc81b303646f0424199020f2462e40a38096158402b87e1014508ee02599268327064c7c6819d1e61064e0c981a91e59017eab7805e845f0f3c0224227806a227210ec04b1a3a1f8c68d4209809617842ed8efc825b012c09640438086051455f41bf893a19f208dc3970b0a047c08d87a90ce2265a0c5c6310ec905ee371817a82370cac053408382b606fa034c5f72e3d014e43c837e806f020c10481170e1200dc3f3839f023616fc0298c8b00fe26a40b688a12abe513c4a08a7b00d21b94cc9871f1ca61a040c59ae31c91062ecca820d1c862bf471c4053823616fc0418209022e1c243f39a4b1142557ca27894114f6014c668807f0dca664c38f96a919ad014e041811b0b7e692caaf894114f6228c41b83010412045c3f38267073e1ef47a881df02da699447a81b70316014c10680131dbe3b3ccc984411dc50836ccd85fb0efa0382029c1851dae01fc43380528317137ccd78ed68237020c1048117006e1f9c1cf8bef0bd6191418099af1ea230b2041c209022e1c2401b87e7056e0e7c3de83b9078a1f0c1e18bab17de020c37582f3029e59443408645023630ec0c5877d31b630b4ccd842f332a30646128705017a1dcc09484d883170e7c0c584d7082a137c60c4209802e045e01b9b408093170c08b403787da00dc3f387e304ce0adc3de804901aa3c34d7385b12f6e575a01bc3ed04121f9c3f182b70f7a012406a8037041a08747638f5d12ae51f46ae875b34ae3c5210ec7bd07da0adc3f182090092035401b86731066176c3f38c430fce1f8c1e2807f03be5774ccb8eea841b1b643708f1534ae357201bc7e70fc6099c3de8e151e3e0bfc1df8a4b006e1b7c6ae8ec733ae3bac4188f5c84131f8c3f385bf010a0fb462141ed80fe1c2cc2a41eb8c666c3a0e5c201116622047a641bfacee1dec4d041ab8c7a180a006c00d1889069e20180508317179c3b987ad0ad21efc180850128e6164c28099dc8307072c0e6912c82eb059c3cf986282c3152433a414387125862046c32b0e4100e601c85ca8097012c3f2800dadaa0034d7f808d29e615b4a2d99ab345230140548bb3077216b461882ff04ca11e40a18644801b0034b6a80cf35fe53cc2218561030a463c32440e187de137c38a8489325213d40d58562811b6bfc04695e91d826744af487bd088e003406780e108863af2070d5e90f7a111c65781df01c205b46f583bd29e616242ea818502ab141497540e1811a53cc74b8e6d01c2171c74740e1b3a253cc2c48c05030a32842b0800d019e16cc2ea85c925f10236a79800d011a6bfc73685c72daa3a3c60285b30ac2033c2e48ca1030a175497c408db5fe57a43de84472daa32bc6f582ff077a012ca2d8d3b0dba671c0c5404babd253ccd14945b001a012c5d78c01181e6bfc6218c2d08f2174c2b683dd03e620e4450955f011a253c61a864d34da30ea046c7ab34865b7cd2983148097003422194f3001a516c3de804b2daa07cc067808d014605541f781611a563a2c0f680e082c3003417f8cf5074e228c474883702c250a41c68cc882c300346a8842516ad05560c280a335ce4bac0df81df0a09012e006945b1d7239a469c83c104ca5b542d9817503e60bfcb2c8cab1146050c2ea88e90d5a11ec025858d1d52137c39988e31d8d01f60f5824d094a664c10940758fce3c32034c7e70fc6393400b8e5080cb16e437c4045808a0194106918d02aa0e442c84065860a08343928069008a) (q (ReplayFast.packedGroup 6 0x3564519855d01761dc44369383217a0d3c0ff868501ba0494ae8418b84023c4c1108fd72705053ed5a91f281e30a7415f82e506aa0a4432c82c6817f1eec3dc80b92ade028c7cd406d81e203a48c3406990be422c103406180c201b403480e105de021405683330eda02fc19b870303164d840a7894a831703841fb82ef0b9a17642ee836106720d441a58de70ef2511caee803e829f02b40a78d8504a9053e3d5806104b201a405696df02471a0439240bf810a0ccc17e825906ba0d7c15b83e721520b5c1b7825504ca6374d9b82010dba228444f87ab10c62204a1b9557354e1adc230824906ea21ea030c0610afa02b437595ad059a02e404280e106a202fc13b99d71e120f2205fc0e105de176432689472a0e252c46795fb128a0bd41a58489112e2cda036c06900c20384177857d06a21dac2ec806d07a2191416b90af1e120cda036c31700da0f9c14d406d810a0ccc17e80e105de0d442ec876b07f21ebc19b870326c219144a58949128e513cac985ef059a0f2411d84eb03da0d3c29c8a6904a901a6145806902260cda034c3eb06660adc1b2839300c2038417786450afa0d442ec8f0901c20bbc12c99f12abe253c32685ef059901869b780611fd60ccc3d4839305160bf407082ef06e20b34322840100d20d442ec864d1292564c05f823b07ce0fe487d82d680d301b4030c6a100c25b04199406181c20bbc9b782cd0df60d1403087a90d023ff41a880690c9a252c4a3944f287a2bf4d84886d069608ec1b283010c8a1794cf882f504b209a44e2406986a203842ec82ee80c30d1407082ef26de0b341b883930736018414582fd02461a04b498337029e01a44a49593087d01a61cd80e105de4dbc16686fb0ed24d842e680b9122a0d840348f00829f047434080e105de4dbc16686fb06a2053c4c883df0e1603120a7c0e105de1bec4a58947289e50f457e9b090696086c17383e704b25de416b412387360e72070c3ed01c20fbc19b41158d1e19a4bb7988281c3053c1a883330ee60fa416b830101c20bd428081150c0217343d887b7002e0cac2b9812304aa18c43ab818b0e7e09dc46d86e91aae14f421789ce82471b9409180133325048e00b832b07d20b5c1998267056e0454070814f0c020d4417a82cd04761bfc0f582d932121e4c09141ebabba56ec13b86812bf63f94d84414f81c20bd41f482d7022a17f41a583ed06660fbc19b82670c8a39ec1d44115b1ae0cac1f482d701c20bd43db97852c8a0fb41f78351059a0ccc19b83f106020d2c2db827703d61e3c3c8969281c30fa407095f90bf20d442fd834b0e1250ac0b585c3118e0b5c1f683ef066607c419b94dd0fb62284a2784c9059a624408a40e18c8a0f0c0a78709332a0d4400b832b001215ccb2284f5059a038422889cd0695053e38484032cda549c00b814f0efa0c32070c5fb01c1053e00b82773336053a1e1c709332a0f0c00b865687870f0ca99840d802e00221e1c7750efa00240708277029f0d2c1e1814f04a90f0e23b870905ae1ecc19586e507da0fbc199833700261c14cc9871f059a1a043548a9705161b8cd2b8258829f191436d8631065611dc20682d701aa0fb41f78333066e1c14ce187a711e60ee41e19a353472053a206c3e901a90d2e1a5840d0fc632ea206c34b0fce005c65b43d7940a205441f435993064d5c3169416808f1c940238722807b00f420a41e99c7a62141ac41839e8e060c0f4435986b24b148ac81cd26ad0d667148f2883af3c241fb403d807a075c1ee832d9e12025211ec4e90f0900f60eb803d010a0f7201ec1d707ba0c3c11e81d717e60c045d9826507ae003408b8315215230e43ad8eff007a003211ec1d7061e1f943f185d907ba0d6c17b832300de02b404280950e8e1ddc1e990a9061609443269ae1128e02a4a1e98dd0772349ca268b5512c661f407485d083af191418782f107da0c8418083ef062a099c0eb832706c608f44a841d7861e0c541338321060219143d9820d05f617c438280bd06b26b940eb830b043605ac334942b04a213e417c42f18a8600dc187406f812a3c240378095061e0bc420a979d015242a4128849106450bc600b800d010a0c8405685d9065a02a4b4c941f1e121a043498323061619344a58947289e50f457e892b31ba0bec21783b905e262bc5aa432da15209442488f0906450256042809480df0c3c0378037062901be03784152f3a42a400b806d0d023c243f18411187101be00b80ad061e1f8c4d5832d18721b643ad8037062a1c3420680a90776106482b9a731766304c037806b0f8d106618787e3002e0cb461c875b006e0c5420686811e121046054830f366e2eca206c0170726507c2068f09176628f401ec5bb0b6200f2206c0170d2630fc340870d0a6a0214056893d289e2bf47b980c518390cb600b808517e602b418790a90d36664c18a87a3283e30fc1b883bb33dd0c3e1878c01065a005c602430f8fce0c3a196c7e3061d08f6451884111d2227cab08a312faa187c0e8c1290bb60742021c23d00850b16196840d1b461f8c162440d865a00dc74083e907150b161f78efa856b0c2418382b508220b1202ac75106260154015440786126aea137c4071cda1f8c137435984421bfc1ac4407880e005c73444078fce09ba0b1d8af00ee05742c384070a3a02e451d89e9081a) (ReplayFast.packedGroup 6 0x557c4a08a7b356e3c0cbb98ebc80eb1f8c03a806580ca035400785d503be1f9c04e83cb002e07ca04ec589030a003c06a816f002e033c0aa40658fc6037407e80dd1bbe03541cb800f02de17547f9826f0dd2077c2dc97731d2e29ec49e8935127e1eac470883700ca06dc73c809d331a106ca1b99d71a5d037606a83970b72003c2ea815e81ab01ac06a80e501aa01ac1e240d5813e0c3c05482ff007a003c26f83ed07de0c54178835b06c60bdc19382fb0642162c05e81e105f225cc1289a71061502861118b66813f00f4cd7806f87ba01ae01e877900dd01863f182fa801f003c11d808501a9003e007821d002e003e03080dd0026035407c8c8f001e01ac37595ad19b618cc64087ad0c8a09241e585bf194228ac1f383d1112e107c4b18c7306966014110939b22de4e0c15c85c3195e1b7ca879ab680d7191406e806118ba1b8412080d519020bf43ae89e313ce16fcd6f893d1276230c431809f195e3e94050806b03da335436b8a430ade0a3420e828706e60dd435a8409094d027e06e875d0a1201242e181cb19a901ae45281ed19a9003e030800f00d60f441248ca080d703740308ccd0b6203e46408c8f05fa1d7462e968f127a1eac2ff8cc301aa1de42be957d190233543af96de801f035406e8061199a16c44f38c8f01f232040918c5d04825a3c007809f18e642a466a83e700d6328204fc01301ba16c4b47893d10c6230c3d586e10f160bf403089e313ce098c4e5834b0e165774c2a8caf19aa11e40bd96df051a07fc5219557013e0dd4122412380c203e41248ca11902323c17e80130dd60f9cbcd8c7319b60934028811706e2048cb49424d90e21812124c06101ba00dc375953718e503e6030823b01aa044c6398c8f07ce328418080dd00c2044c63990a919aa1d6c36c83e719423c2462e826501f108ee00b821d87d203743f38c9d006e0fbc63742078e16181a06ec06101b907fe27d841d094507c6188824c82ef04ec09e8073145d057e0bb815e83cb0f541f141e38a1a101a058c0130161018e12f806282bf51fc1d286ab32a504a63ce815e822f004c20540b380262d52038c0b300e102b618f8129064101fe1cf811701f9004e03f80ad00260f720e2d6d90c7e0fda0dfc305067506becef966f0f4501863ea80d50fc601820d0c3fd067105ce3c283e102e624920c8c0eb031f0ff40bfc17309ce1494309417389ce0ee40b9809101fe06045bc8045294505ce273864909ce1e140cd8191214e18548504165871e17841ec414f924a00f20a6cfc71f4e063c7a24083af3a020cb684149800a0f72084c43d06b1038601c861880ab028c7d3403382c6100c20081650ae200cc01e87bb0c7e02a432b81e52cda191407480ed01060f941f383fd07d20c5402a81c5150608445a083d30c2a1884792872505fa03643cd8523007205343a18de720a2000c217812d02520424579831b01e1015601e87bb00420c44ba99495029100ce32b80550066005c303403383e2038402a85fb006605940f280e90806053c2e883f6829f038402a85fb091200cc32b816503ca100407483f7317a5274a4d866081c3195c02a80cb802e180a019c05530ee1c2ca93865702ca079407480ed00aa2aa404183e507ce032c24484ed089a00a40b184170b32170c2d695650bf659b411984010c7e03442018655083e011c39286810066523c07087e304f1038624484ed2aca2c9457b8403291e0ff40708ebf1a6e198c13040e1a0b22d045a5824709f60384ae883750439038605083c7093100ce32b865502ca0794076966d033208cc1fe803281971ddc0b9814d07d2180c24487430622148401540558cae05940f2805501d2100c243405582c6015428c814e80ab058c0b281e501d203b432b80e10f76020c1f481410342613c0ff817f01960f943c580d12cda100c200805531ce07140d790d5048e06fc1bd8405282e48c4a0884571ba906fe3dd83b30e9e3c8a0d7c0e10cae05940f280e902fe058c07683e902820684c2780550a46093c1d984030f761d3c88c405592ca148c1278495090a01540d6c3fd076d01561888054834305fc07083e9028205940f280ed02c653f44b2824f090204e20bfc0e10f760594a93850902fe1234c7c83f50a46078c5ad83b32e7505fe284865701c206b40bf81a0835b1eec20181498e9e1c92070c657002e05940f280e9037e650c0c28ba301c205064b4896681c306fc7bf816503ca03a4ca181851746613cafc865701da03440f8816303fe100c20080e1069601843f187250bde330c6578cdb0d022d0a070caaf02c61004070906720fe43fc87c90df0062050422b8247368a21ea070caaf0f16058c200802f07fa08ec10380e1035a4844916922708ae0522070c1af27e64f549fc852308ae091c07094ce8477470c0d69296840f05140a0921083ff100c90390d3035a0ff49dc41f1810a195a0dfc403037e07ae7929ad2837f195c00b840302c605940f280ed05b625940c5c5230986093a0a7c51b0031049616487e5057d0426094877311ba1502078d12324da0aec93c40e1a52e4fe49f690eb025206fa06ec0e105dd02ee00b83f7083e361410c403380fe00cc7088d6b1a1a373c11093831fae4d7a019c0f11dc216fc03f962b0eba24f449d944f1102564c0198123021100ce17e814f1e9e00cc17e818b18ba)))) (q (q (ReplayFast.packedGroup 6 0x21dc44a83b902d6077c3f287e715ce574402d83790632018c1f680fd073e26a4afc85231142228c15581c7289e1fd427d858b08aa6abc31780fb024a094c10440639e960fda02dc00f068a0ddc7e683f72f0a0a2202ac0192ade0a6c0c2801100ae004c01780d5001e0124bd58a7d0b3a2314553827b004a4a34580834503be3f341fb98d72f0a0b12024c01100260064ab7829b005e2a9c13d8025001e015c94686eb0ff2061406a851115d22c041a281df0c22186492f859d068e231422f9312804b006414d8013005e003c0128ac2805f3c24c86870b2c110096009829b0dd6004400c99430ff20614ab780d5001e16642d080db16a2431446294a92f5603fc53c8e71075a01ec03c819507060abc4608707094a0854017844b167a19040249641306a08fc6e2879303f9004600780192ade0614ca1829b04e21e1414c9a8d055227540868f8907f22b3405082a315fe134402a80110fba0354784802480ab2b9c13d8ac310e23c9455a91ab0b465744a5d8523269500961fb8085019d006600980190e4a016c08b8019004a019402a80d5001e0a6c784990d34c260141fb870b064a0d9c042827301460e7c96e914505764b4a02dc019004a0154007864730d2018c0738357064900962e6802500af032406a40558032035402a89250536016c06a801900aa24940098065053624c4127832d0549015606a80192fce003c02b822701b2183402a40d981aa0064bf3800f00ae089c0c98bd1064a03540028639002e2dea02bd7e70032015c06a800f01b2037400c80550b9a01941d340dd8032037402a84f10b9a01941f7827281bb006406a97e700ae003c06cc3d7064a032602d829a818302140024055804a0a6c00c80d500aa016c0a640558032035402a8cbd03223e0202ac02501aa006402a8931000a0fec3928faf017f1e6c4d3405b865a001202ac29b0032035402a8005233e643400b857d040d015606a8005053614941fc96c1143a075a012c01900ae03540128055124a1494ae14055801e035400c805701424cd40678fb700b601541eb40a181aa077c0074055822e0e2427f978e804b006402b80d5001e2f4464d819f2fce1e141eb401980ae0ff4012800f0032073430a92e48033015c1fe8025003218548cb4025804a076402b81550032009406a8057001e0ff48cd81c9252e5f9c0ab9873224d006601280d5014202fc00c87b70f72015200cc0bf0032009402b80d50f0a0ff40c79126817f100c05f86bd1ed902fe00c80e9315e009406a80570f0a0ff40c7861122d1028607498af004a0354200805701721ea43c2847502ba0ff48b48611224d006600c80e9004a0354c5784e70b4a59a45f697410f0a54cc16d89648033009402b80d5001e0064201803307fa531cb369527315e132c0608f252fce04e404ec37b0305006600c809d004a035400784030a5a5f9cc3e818306da009e79297a480330274013802500ae035400787490e8a28ec201966d2a4e59a400c895d03060db421580c9096a1bca04ec0250b49009e20080893136009c0ae852c804f100c2008089313614b4090852b012a009c3279536811310047fe803280eb4ba497387950029009606a80cf012a0ff40124029a50a4b7c0e49188804b035406783ef2cda100c02b8085017e54dc3928693004a00cc2a298af0e9e03a44fd81e6804b03540678403080254dc392869300ae3c2437496fb0d8242a4b368219010a0094d1584e70b4d009615b95272cda100c00782d30462035c0148025085a5974165916b1a7e34d48bf916710f604fc090814680af03541768057065a033a02bc08900ea0bb43758013077259b402b96c904d209acd19823d345608541f599932a25015e00780d501120e842ef807507625bdc05e91450336015c82680ed20e5022603a82ed0dd6035400983b9001e1c2c0808057011216cc2ea92f91f4e028412788c5150a2b6a03ac2ed1556035417683b9001e0e84d3083bb0bea01d4032805707fd01d606a82ed34c2004c30287b900123c9403a4089811242b4141408987960ef41794057801e05b40b780570796375a03ac085166d01963dc942b1a46169403283fb03d5019606a80650f0a05fc492406581aa003c0c680650bbe0e82032c00f031a41740e08384806f01d403280d501120a6c06c8037019e021404e4037801e1f8c3dc85bf03be4d5c2ce87e7006e23146de808507ed03661fe80898ff2003c06a80750fc601942df81df01ca1004b369a8b0112033c2cc808511f60fdcb328f092152557c108894101b229ec705408981aa003c0ef85bf00ca0394d45966d080610043fc807527724f5490c80f9048e052c3f3803705be21dc44a837d06fe0d1444283f71e12084203ac06501aa16fc00781df00ea037404480e481f309ecc4682110ccd0226d4580d508021fe42df87e301fa038c009808507ee1c348548f090112085c69780d90b32199a072d3350b324cca06ec07500ca1ee406a85bf001e077c14d80fd010a0ff404e93570b3a2cda04ec7b90b422cda03ac075053603f404281d680eb01943dc80d50b7e003c0ef92bb25d64ba4201966d019e165c96a87e301c602141fb88c5215234bc10c8a5905024b32032c06500ea02743f18e8e813b005c3f38e8a80eb019403a83ef0fce00dc00b8da880eb0354032800f0fc616fc701807531c2) (q (ReplayFast.packedGroup 6 0x650cb1e40678bf25e2c291989480cb1edc284872100be217c38487df332a0194011842d007a549c444800880cb14243db87210612217c0c04053848e014a02fc2b5012e171200fc795077d000e001805f0c8d000e00f8011000613a40ad844500ca0dac4d0401f80be000c274894d01c60fa4033806301260b6c1f2813b027a59dc039801f29163e04070409387ca141c033806307d2017c00184e9129a038c04984450072025413983f31f010256071809309d216dc127409380ce018c1f4805f000613a44a680e3001e0464050849f12623e64139406787d20f9c1f2806700be000c071800f05b6680cb3b8177076e3ebc0c6826d0071019e0ee805f00260f94ba9800309d2253407180672c2e056408386d300d2024ca2c885f00ca0b44b8c836930d65d04afa824e81270edc36486c103ba19bc38f4067822e017e001840302ae017c1fe83e5149d017e001815709d2017c3a285071341017e00184e91422000c008840107fa04d2005c24f06f6017a001c4e9018e024c201966d00ce0044792840100063e4406688c500c1000e04980c70802100c8c687251e4a549cb3680670022078c071800f352a0334c3e84e700da026c00186e90139000e00886d52a6e0074383809507ee1a9430d800b0d32113c00140cdadb60cf446487472a660a52063c3fd0127019c00780e3012613a400783250f0a1ba40b38013098654dc3918725084e10ac1fb80cd0e0e0214cbc4093849e0392033c7bb01c6003c1f28093030e01a403383250f0a031c0738d05007206448cf40e78b5a0deccc7854a818f1eec03380c681cb0dec68240c78212003c19287850026038c0c5406787ca024c071800f2cda549c1fe9753018e0394c5784cb01ce043c033809d849e0272033c0670271039e2928527030612ec1bd40e587ca024c1fe80132e12212a063c3fd2a4e59b41f380e909ce62bc06381013209024e1f487bb01c6003c0738013020a0c943c28173012600e4072410581ce004c07187bb2cda549c0198105231a0edc3a3830514750416009884b0203100400980a72a563f4c127842b09621bca073c3cf00c6038c1f482db0f76003c1f383fd064a1e140728039049e3e048e084f081cb038c16d800f1a0a127c09683d30c4a3f32071dad300263c9206ec3e5002103660098a9a81ab173416d81410912626c036989930fa14bcab29aa8819353f4c78820304e501a63dd80c90b9a018c00980930f0a003c06a83e504da045c0348325076e0c4cb0b406987ca01a406a8063022e684c06485cd0026024c1f4826d24420a9c438907304e5035603180c90b9a069a064c01300d2028400783e50f76018c1f483e7019e01440498785031a28acbb780d50192456c990931305760e7a06ad4a9234a2dd2064c00f019208944fb40c9abbe469474c40a3a9466a2c54d40a187d20f7203dc69d1c7901a6c97807b02fa07943a283d500260fa41f282b30dd601a45158725008a1e0c10595270d4901ee1ea992f00f6598c5ba841e80f71004117406387b6018a03cc3eb06061bd42ac406582c21112031c3d100210186008801307b61baca93966d00c2018c72b80950686083c379406380220f6c009866a80c3004400983db04861b24c85405b87d2004202bc69b08250156007831507ee100411787e301520dc4190876d2d3a0bf44a495930692086c110830b2b960f7201bc3d100a2045a00cc0110772045c02881d90332178400c80a9062a00dc05e8060806f464c18e911680330e3400c8025804a0f2c1e3825c804b338c1e683528033178405e9193222e0c740cb87e331261db414b401181aa0154176801134c20e5a008c02501aa01541d880110802025406780192f466a2c00785e100ae0e8405e9193222e0c7401b405781aa00440128095019e0064bd18403230d015600880d5004a025406780192f46100c0ec800f00aa461c018c07f01fa0e7c01880fb0bc2665a02ad5272cda100cb228334806f035401280950032061400781f307221f9c1f6820d052e0d4c1949a650681009600883fd2cda0064d4584010ff2061478483ef07d60bb4108802500aa00dc6e787e3052d00de00883ef00320614784840135160ff417687f92cda0844012805501c642a40b5800f2cf6557c4a080370bc218347058a7b052100de007801103b200640b581851e120bb41f7840135160ff43fc966d0422009402a80e32cf6228c42081d12abe253c201803705220a2413f969d01f217dc1a040558092221430a8b40804b004400c8f0905da0fac1f781d902d6003c1d180572cf6228c42081d1004a0fbc1c54025802200640c283eb004a59b438695270806015202bc3ef01f90156b56830c806300c416340498b323fec3e9803280630af448982c08023004400c818501aa00c4024812f2946045a024c0130e4a006400880d51f1200c408b89d5021601240674031802206e406a800f002600640088117310a528c01881852ade0bb401780ab036207a42ce88c534c219da018c1852ade1d140184049830a55bc50b879d0063166c1254025ac160062008c29b0dd600640088105032a1c24386956f030a0fdc2848a1080230fe400c8011027e52a45664011803255bc14d8013005e003c02b928d00aa1e4c3c6878b030a004406a80492f5629f42ce88c5015600c42d68571154e09ec012824705c6) (ReplayFast.packedGroup 6 0x12c2cd809101160192018c019001d00ae007801500620e8c1fb870d01fa00cc01589f3321a0e1a01cc7b9001500ce00a803100420fda00fc033022d005601480050012004c02080310022003c1f781852a4e59b40b88061080200e43ed84e702ba3e441ce8167066a285437496bb049e0dec58e8015003e017a01cc01100520024002840107de0184b3680b11191007e00f805c80530104014403187da00441c08031070e2c0c1f58060806303f41e08039001e000c0ef956f07d601fc01885b712ae0ac201cc0fd00220e0400983030292002419e833b07d60764030811109ce0e7c03e800f070e09f40b683c10266228c31081b48067018c1fe8005000659840208387001e03f44ab818900570ac43f1886080431ba4a9b401987fa100401581bf00420064d45800280330084001801900d262341f397a307ca0d341fe8401005606fc010801307d200341c883870cce0a141e3971d039e2bbc0de402b87ce0f94bb780210032100400983e9006600acc3e9697074601b479294670a4a01c42ef80fa805700cc7c883e52d2e0f9cbb78021003201a41fe840100260fa4001966d29fa639c05180ff042600ac04c80392a5a0dec39283a30ca203240ea4039849e1bbc02740338042000c1f383e52ede00641f48069070e0e8c1cf83fd080207141c8803300420ff4200801307ce0f94a2f81a11ce60d3400683c7037a41140788347039e45ba019d66d31ce0842010c00d00320ff42008021037e033a010c021003201a400987250066639c8358046806700340678069311a167c2cc87ff10be2884295854d0cad008600680190026033c1828020803310047fe80190802004c01980a7004346340d6401987661eec31e8039081e6a2c1f383e5004259b41169527001a5e8c1a6878b07fa100400983e9006603543d4803d00a203e4c4682c3208e265c02b8019037a035c9dc9045110a0b7201ec0330072103c1d983e90f7600b415686028073549cb36802107660ff4200801307ce0fa43dd8039038a08541088051150600b4cea84cb01da022c3d487a50ca61de45ff86068043008401cc0a5351500861f383e507660ff401081f72cda63c411987770e85008601083fd002663c401c985d0092014201cd66d07fa0f9c20083e9038a004c1f280ba806f0034c02960900365774392879d007d00b62cc81aa801b003401e83dc801b01540bc80a900d6021419082fd00ce003c01e800d063e17cc0168777061619344a4959300e900b601c802d00aa05e428487bb006e07bc035802d04a2019c02a87bb02f202a4042832115da00dc1918201001e02b400983e702d20c540d7830b0442498a033c067007100b601c8055006e00b434d806f111e0c14188825720d901be037870b2afd01be035803d001a0c7c32a803905f658ec3039a1d2b06252c18588cf128a57e417c403980d6024c198800f007a003419385ed00aa1eec01b8323007201bc18a808d012a1814a0d830b0c9a252c0bd815105f10256046806b006e00e4049833102320152046c06b064e00f4006822b11d200dc01c831f0c0602344b0991305f1024e01e878b07b90236035832705f611ec007803d001a17b418f8609011a5e7a037c3e700ab01bc01ec05507d200f202ac06b00aa137c17d4055801e01541f4830e80ab01ac020832706b60bdc1f783ed062a0c8405e81e112e6094408a830a806f01ac1ad82f7006e0044187803d013e0c9c02a84df07de695c00782fb062a0784128405580de00de375806b00d200dc020889707ce0f94bcd831500ce074a01bc6eb006e0fa4009824c806f01ac03498d7001a1bac00983e707ca00dc438805505f501ae3f1806a811b05ac001406b80d60bc41f4806b87ba024c618806b02f202a42d8808d0d021a6c3518c390cc62ecc03190d91455024e1ee806707ba01ac0bc80a9010a2fcc614808d0d021a4c61f83e7001e087c18a408d80261c9203ad6b73549019e28787b90c721de47fe857d0b86070c035861d03f1001e1d799430022001c1fc833e80cb0c943fc803d14fa147407f82ea80b70314350811c80530614001401580b600a400a80750f2a0674873405fa51646440e492e280b74a5497481c9233101360268ab10262072407b404395ae46da020c01300861f6c3be83e90eea1d1c28487090022000c3fc805b00820fe40318f25008e168c075833e8083010c3a387750efa0fa400887db00b6004c0208b730c8d016e00995272cda0cd2021c0b100b614243db831710be10c43c0805f00ca019c54e98590b5600f400789e5011a0a4c4fe8525143a00241f784e7080661f4b368f9100c2034438982cb00860efc07a80930ae61f9c313825b14322b52049cff703364b4497083472489010e0148d350c4e459c9cc80432525023642f803d0a5e00cc206406780be142404680670a1254cc2fc859902c614aa046c50910be02343db84310e420c24032811f2a661edc2fc803d1d22275453c80090f4611d414f80f2811b017c284806780ce14c2032c05f0f6e1424390885f011a0cbc298852f00ca019e2cc953280cb100438487b7153a053c0ba80d30e49017e3db85090e4210c442f805f0452019c03298590b5614a4291803d012602342008009029e0e540778b54812714242d58a1d173600241a1966d34c23522032c5090f6e1c8402f885f00ca))) (q (ReplayFast.packedGroup 5 0x456c7cc80bd0719000e00083af008a0ecc54f80d901460f9c01b4001800600d40008003000a64bc0304005800a000c00086eb004e1c341748063352a3c9c0fd40058f7600e2001c003001200040d980111c461652000c005002e004c00180010dd2577412685c31589000600280170026000c00a800b07f23ff4303870b000200441fb811b00b61c92000c0150756000401183fd126200140018027002e02e400c85090002008c00280b900261c943a7919e8047001400180b9004602dc06f942b20d5008e00a83f9000a005c00180271ffa008c374828e80470014039801507f23ff403b839d0d26005c0098003305202d4011844d0472181a002c015000a000a00ec0b300550056000801d124a009c01d96950016004c200833d06860c1c00a83f70e1a011a00ac01700290076001802700765a5401e96fb30ba1ba4047801d00160fdccec89d10c0900f6001803b0166002201dc001001600440188013022e1c94c348058806b00c400840278026463200cc60510ea093a000c0270006147c00c8009007a00ec29280010c0a181c1678779006a1e92000c02700060064004803b0172010429280110f0a1e2c0059697001e16b4262870b024e138c1d388972afe1b04ac1852902061d1c1db801307f20f9c1cc8001046a010c4bc8af90256036c8b8804b03be036c8608beb2ba1012e8b88af90256077c40395d1299e13f43138a29093a3fda020c0270006147c00c8009007a00ec005839300820b54292811f1ffa1ea402d86068083002c04383f6807b02e43ba85250f4a1c8419781028077003c00596970032009c292804c8033002c001800f004e0574a938019002200ec00b839d0a4a5a7c303870b00b60fda01dc00f003200aa01cc0b9005500d63dc81290e49009e01a8f91004d00d601a803d0006002405c8638806b1edc01a97850c72002201ac0410006032c0044027806a663c01c8403004e61f201cc003158a1edc0018ac50012010431c8600806b000c01c803506da0104c2c8b7b091e123401d8bd1001204dc31e81f1002100ee01a836d30b2100c792403580165a5c0078227006a100c1fe8d310076006420090dd002201240158089131901260a9831700561e540898052807b2dec001403380225a6cb5087a9313603fc0c28e9132861fe40c082eb30ca0264c5e8606803f01ec055400b81ba00cc00f96db07ca0fb47c8803d030a000c30286030a0e19d435e86cf0016255425f403d81ba007cb6d83810f72302c4a6803d0ef601e201ec3e5005500ce00f8381022d007e1fe80c107ca00441c0801f001e0f940088003030a19cc3fc99432ade1decb6889e90106) (q (ReplayFast.packedGroup 4 0x16000800b001e000c0c2800501fe5a5c7c48e91341a2a9c0038ac3005600441c9979d251a0124288852500c9001e001800b341a000400280ff1d2229e41fb9a2b00223e24150870d032a1b94a598aa7056e0604040969732861fe40c2956f001e0024ae7859f072602ccbce864f0526181c01982cb0eee131405f88bf04622abc11b800711820b84439880f0186353c81c81db10f5001e5538007327e431457d81a92296493c0a28496800f2abc1028873101e030c6a7887b03b6446c0a2914c800b0014004878b0002000cae78011062e06140059a0d0726044c0d9979d2a42181c56681bb321e036c5a8805303490016000800300160fdcd06870d000a642c010990e800b000c008801d0016000c1fb82b7341a00140088317001e0fe45668007251a2b0c553802b0f16014a003c00b0006018c1fb870d341a00043fc8091008e001a002c00b0002577c0399521000600442bc802a8007000c03486eb00020ebc02283b50766003c06c8013014600bcd4a81430736001400f824d111e0a3a002c72503ea1e74057803e800700041d78045001e002c00180cf01b2004c05183e734265864b0f80048007000c00083af008a0eccab7800f01b2004c05183e702860014016801b321e3c9c392906b0b3e285a002c9f70156059401281a304ea) (ReplayFast.packedGroup 1 0x68001000a0fa40014005806200060008005081a00a2002c0050003004401580a50001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38329 : (runProg 6 (evenMask 217) (s38329,get4 s38329 0) p38329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5976 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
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
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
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
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h78 h79 h95 h96 h104 h106 h112 h120 h122
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38329 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3355,Z6526,(R u1 Z4 1)⟩,⟨Z882,Z4141,Z7108,Z882⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z4823 u78 78),Z7764,(R u96 (R u95 Z1638 95) 96)⟩,⟨(R (R Z2449 u79 79) u112 112),Z5395,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩⟩,⟨⟨Z175,Z3566,Z6764,Z175⟩,⟨Z1088,Z4280,Z7235,Z1088⟩,⟨(R u117 Z1903 117),(R Z4951 u79 79),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2666,Z5556,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z421 65),Z3786,Z6874,(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z4505,Z7401,(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z5077,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2820 53),Z5826,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4002 u78 78),Z6977,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1421 96),(R (R Z4734 u78 78) u79 79),Z7567,(R u96 Z1421 96)⟩,⟨Z2278,Z5227,Z2278,Z2278⟩,⟨(R u121 Z3038 121),Z6196,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,Z6562,(R u65 Z29 65)⟩,⟨Z935,Z4171,Z7150,Z935⟩,⟨Z1735,(R Z4870 u78 78),Z1735,Z1735⟩,⟨(R u64 (R u48 Z2468 48) 64),Z5425,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩⟩,⟨⟨Z248,Z3594,(R Z6787 u104 104),Z248⟩,⟨Z1118,Z4312,(R Z7272 u104 104),Z1118⟩,⟨Z1942,(R Z4978 u79 79),Z1942,Z1942⟩,⟨(R u120 Z2709 120),Z5585,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R Z487 u78 78),Z3830,Z6906,(R Z487 u78 78)⟩,⟨Z1305,Z4550,Z7431,Z1305⟩,⟨(R u106 Z2171 106),Z5104,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z5914,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩⟩,⟨⟨Z663,(R Z4042 u78 78),(R Z7010 u104 104),Z663⟩,⟨(R Z1469 u31 31),(R Z4754 u78 78),(R Z7612 u104 104),(R Z1469 u31 31)⟩,⟨Z2336,Z5279,Z2336,Z2336⟩,⟨(R (R Z3099 u122 122) u128 128),Z6278,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3465,Z6720,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),Z4197,Z7181,(R u4 Z982 4)⟩,⟨Z1802,(R Z4901 u78 78),Z1802,Z1802⟩,⟨Z2560,Z5476,Z2560,Z2560⟩⟩,⟨⟨Z303,Z3674,Z6813,Z303⟩,⟨(R Z1153 u31 31),Z4368,(R Z7301 u104 104),(R Z1153 u31 31)⟩,⟨Z1975,(R Z5027 u79 79),Z1975,Z1975⟩,⟨(R u117 Z2741 117),Z5697,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3879,(R Z6926 u104 104),(R u4 Z548 4)⟩,⟨(R Z1339 u122 122),Z4641,Z7465,(R Z1339 u122 122)⟩,⟨Z2214,Z5142,Z2214,Z2214⟩,⟨(R u121 Z2935 121),Z6014,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z709,(R Z4066 u79 79),Z7049,Z709⟩,⟨Z1508,(R Z4776 u78 78),Z7668,Z1508⟩,⟨Z2368,Z5313,Z2368,Z2368⟩,⟨(R u64 Z3171 64),Z6334,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3530,(R Z6742 u104 104),(R u68 Z159 68)⟩,⟨Z1023,Z4245,Z7200,Z1023⟩,⟨(R u4 Z1834 4),(R Z4923 u79 79),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2623,Z5523,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z351 4),Z3733,Z6840,(R u4 Z351 4)⟩,⟨(R (R Z1207 u32 32) u56 56),Z4413,Z7348,(R (R Z1207 u32 32) u56 56)⟩,⟨Z2018,(R Z5056 u79 79),Z2018,Z2018⟩,⟨(R u53 Z2762 53),Z5741,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z3977 u78 78),Z6947,(R u68 Z587 68)⟩,⟨(R u95 Z1378 95),Z4697,Z7494,(R u95 Z1378 95)⟩,⟨Z2234,Z5194,Z2234,Z2234⟩,⟨Z2999,Z6110,Z2999,Z2999⟩⟩,⟨⟨(R u48 Z765 48),(R Z4116 u79 79),Z7072,(R u48 Z765 48)⟩,⟨Z1544,(R Z4799 u78 78),(R Z7720 u104 104),Z1544⟩,⟨(R u48 Z2411 48),Z5352,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u64 Z3265 64),Z6409,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,Z6544,(R u1 Z12 1)⟩,⟨Z899,Z4147,Z7118,Z899⟩,⟨(R u96 Z1649 96),(R Z4841 u78 78),(R Z7805 u104 104),(R u96 Z1649 96)⟩,⟨(R Z2453 u79 79),Z5406,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u65 Z202 65),Z3575,Z6768,(R u65 Z202 65)⟩,⟨Z1098,Z4289,Z7243,Z1098⟩,⟨(R u117 Z1911 117),(R Z4960 u79 79),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2690,Z5561,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z428 65),Z3792,Z6879,(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),Z4510,Z7407,(R u121 Z1271 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5085,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z5831,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4016 u78 78),Z6982,(R Z650 u78 78)⟩,⟨(R u96 Z1427 96),(R (R Z4739 u78 78) u79 79),Z7576,(R u96 Z1427 96)⟩,⟨Z2295,Z5233,Z2295,Z2295⟩,⟨Z3050,Z6224,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3425,(R Z6658 u104 104),(R u65 Z33 65)⟩,⟨Z958,Z4181,(R Z7158 u104 104),Z958⟩,⟨(R u106 Z1752 106),(R Z4875 u78 78),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u48 Z2472 48),Z5430,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨Z257,Z3620,Z6791,Z257⟩,⟨Z1122,Z4328,(R Z7280 u104 104),Z1122⟩,⟨Z1949,(R Z4997 u79 79),Z1949,Z1949⟩,⟨(R u53 Z2724 53),Z5660,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z512,Z3840,(R Z6911 u104 104),Z512⟩,⟨Z1314,Z4613,Z7439,Z1314⟩,⟨(R u106 Z2180 106),Z5110,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2914 57),Z5965,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z667,(R Z4046 u78 78),Z7019,Z667⟩,⟨(R Z1473 u31 31),(R Z4760 u78 78),Z7633,(R Z1473 u31 31)⟩,⟨Z2346,Z5289,Z2346,Z2346⟩,⟨(R (R Z3104 u122 122) u128 128),Z6286,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3489,Z6726,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),Z4212,Z7185,(R u4 Z989 4)⟩,⟨Z1813,(R Z4905 u79 79),Z1813,Z1813⟩,⟨Z2582,Z5485,Z2582,Z2582⟩⟩,⟨⟨(R Z329 u79 79),Z3680,Z6821,(R Z329 u79 79)⟩,⟨Z1158,Z4380,Z7305,Z1158⟩,⟨Z1982,(R Z5033 u79 79),Z1982,Z1982⟩,⟨(R u117 Z2745 117),Z5707,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3883,Z6933,(R u4 Z557 4)⟩,⟨(R Z1363 u31 31),Z4648,Z7470,(R Z1363 u31 31)⟩,⟨Z2219,Z5159,Z2219,Z2219⟩,⟨(R u121 Z2940 121),Z6036,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z716,(R Z4080 u79 79),Z7056,Z716⟩,⟨Z1518,(R Z4782 u78 78),Z7682,Z1518⟩,⟨(R u106 Z2391 106),Z5322,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3204,Z6350,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3538,Z6746,(R u68 Z163 68)⟩,⟨(R u117 Z1053 117),Z4250,Z7205,(R u117 Z1053 117)⟩,⟨(R u68 Z1848 68),(R Z4929 u79 79),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2639,Z5529,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z365 68),Z3739,Z6844,(R u68 Z365 68)⟩,⟨(R u120 Z1212 120),Z4418,Z7358,(R u120 Z1212 120)⟩,⟨(R Z2024 u104 104),Z5061,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z5750,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z595,(R Z3982 u78 78),Z6955,Z595⟩,⟨(R u95 Z1385 95),Z4704,Z7505,(R u95 Z1385 95)⟩,⟨Z2238,Z5206,Z2238,Z2238⟩,⟨(R u57 Z3010 57),Z6129,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4120 u79 79),Z7079,(R u1 Z817 1)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z4805 u78 78),(R Z7742 u104 104),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2415,Z5360,Z2415,Z2415⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z6430,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,Z6549,(R u65 Z20 65)⟩,⟨Z911,Z4158,Z7125,Z911⟩,⟨(R u65 Z1689 65),(R Z4847 u78 78),Z7827,(R u65 Z1689 65)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z5411,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩⟩,⟨⟨(R u65 Z212 65),Z3581,Z6775,(R u65 Z212 65)⟩,⟨Z1103,Z4302,(R Z7251 u104 104),Z1103⟩,⟨Z1919,(R Z4967 u79 79),Z1919,Z1919⟩,⟨Z2694,Z5572,Z2694,Z2694⟩⟩,⟨⟨Z440,Z3800,Z6888,Z440⟩,⟨(R u121 Z1279 121),Z4524,Z7419,(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),Z5091,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2844 117),Z5855,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z655,(R Z4025 u78 78),Z6988,Z655⟩,⟨(R u96 Z1432 96),(R (R Z4745 u78 78) u79 79),Z7586,(R u96 Z1432 96)⟩,⟨Z2320,Z5250,Z2320,Z2320⟩,⟨(R u64 Z3065 64),Z6242,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3451,Z6690,(R u4 (R u1 Z37 1) 4)⟩,⟨Z967,Z4186,Z7167,Z967⟩,⟨Z1771,(R Z4882 u78 78),Z1771,Z1771⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5448,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z275 u78 78),Z3639,Z6796,(R Z275 u78 78)⟩,⟨Z1126,Z4350,Z7290,Z1126⟩,⟨Z1967,(R Z5003 u79 79),Z1967,Z1967⟩,⟨(R u53 Z2731 53),Z5678,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z518,Z3866,Z6917,Z518⟩,⟨Z1320,Z4618,Z7448,Z1320⟩,⟨(R (R u106 Z2187 106) u122 122),Z5127,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z2920 57),Z5972,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z671,(R Z4050 u79 79),Z7028,Z671⟩,⟨Z1479,(R Z4766 u78 78),Z7641,Z1479⟩,⟨(R u48 Z2351 48),Z5301,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6306,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3496,Z6733,(R u4 Z145 4)⟩,⟨(R u68 Z1004 68),Z4224,Z7191,(R u68 Z1004 68)⟩,⟨Z1817,(R Z4912 u79 79),Z1817,Z1817⟩,⟨Z2599,Z5498,Z2599,Z2599⟩⟩,⟨⟨Z334,Z3686,Z6825,Z334⟩,⟨Z1165,Z4390,Z7327,Z1165⟩,⟨Z1990,(R Z5044 u79 79),Z1990,Z1990⟩,⟨(R u117 Z2750 117),Z5723,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3892,Z6938,(R u4 Z564 4)⟩,⟨(R u95 Z1368 95),Z4682,(R Z7476 u104 104),(R u95 Z1368 95)⟩,⟨Z2223,Z5169,Z2223,Z2223⟩,⟨(R u121 Z2944 121),Z6050,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z728 u31 31),(R Z4098 u79 79),(R Z7062 u104 104),(R Z728 u31 31)⟩,⟨(R u96 Z1528 96),(R Z4787 u78 78),Z7692,(R u96 Z1528 96)⟩,⟨(R u48 Z2403 48),Z5328,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3208 u128 128),Z6361,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3543,Z6751,(R u68 Z167 68)⟩,⟨(R u117 Z1064 117),Z4256,Z7220,(R u117 Z1064 117)⟩,⟨(R u68 Z1860 68),(R Z4935 u79 79),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2649,Z5536,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z377 68),Z3763,Z6860,(R u68 Z377 68)⟩,⟨(R u120 Z1218 120),Z4482,(R Z7383 u104 104),(R u120 Z1218 120)⟩,⟨(R Z2028 u104 104),Z5067,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u117 Z2786 117),Z5793,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z607,(R Z3988 u78 78),Z6964,Z607⟩,⟨Z1394,Z4722,Z7512,Z1394⟩,⟨Z2242,Z5211,Z2242,Z2242⟩,⟨(R u57 Z3014 57),Z6170,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4125,Z7084,(R u65 Z849 65)⟩,⟨(R u95 Z1592 95),(R Z4811 u78 78),Z7749,(R u95 Z1592 95)⟩,⟨Z2419,Z5370,Z2419,Z2419⟩,⟨Z3331,Z6453,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,Z6554,(R u65 Z24 65)⟩,⟨Z916,Z4166,Z7134,Z916⟩,⟨Z1706,(R Z4856 u78 78),Z7843,Z1706⟩,⟨(R u64 (R u48 Z2464 48) 64),Z5419,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩⟩,⟨⟨(R u65 Z219 65),Z3586,Z6781,(R u65 Z219 65)⟩,⟨Z1110,Z4308,Z7255,Z1110⟩,⟨Z1933,(R Z4973 u79 79),Z1933,Z1933⟩,⟨Z2701,Z5578,Z2701,Z2701⟩⟩,⟨⟨(R Z464 u42 42),Z3806,Z6901,(R Z464 u42 42)⟩,⟨Z1291,Z4544,Z7424,Z1291⟩,⟨(R u106 Z2163 106),Z5099,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u120 Z2892 120),Z5866,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z659,(R Z4032 u78 78),Z6997,Z659⟩,⟨(R u96 Z1438 96),(R (R Z4750 u78 78) u79 79),Z7592,(R u96 Z1438 96)⟩,⟨Z2325,Z5262,Z2325,Z2325⟩,⟨Z3076,Z6254,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3458,Z6716,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),Z4190,Z7176,(R u4 Z973 4)⟩,⟨Z1789,(R Z4893 u78 78),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5461,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z281,Z3649,Z6802,Z281⟩,⟨Z1132,Z4361,Z7296,Z1132⟩,⟨(R Z1971 u104 104),(R Z5010 u79 79),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2737 117),Z5684,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z543,Z3875,Z6921,Z543⟩,⟨Z1331,Z4629,Z7461,Z1331⟩,⟨Z2204,Z5135,Z2204,Z2204⟩,⟨(R u57 Z2926 57),Z5986,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z677,(R Z4058 u79 79),Z7039,Z677⟩,⟨Z1500,(R Z4770 u78 78),Z7649,Z1500⟩,⟨Z2358,Z5306,Z2358,Z2358⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6318,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3503,Z6737,(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),Z4234,(R Z7196 u104 104),(R u68 Z1012 68)⟩,⟨(R u4 Z1827 4),(R Z4918 u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2609,Z5506,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z341 4),Z3721,(R Z6833 u104 104),(R u4 Z341 4)⟩,⟨Z1182,Z4400,Z7338,Z1182⟩,⟨Z2002,(R Z5049 u79 79),Z2002,Z2002⟩,⟨(R u53 Z2758 53),Z5730,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3966,Z6942,(R u68 Z580 68)⟩,⟨(R u95 Z1374 95),Z4688,Z7484,(R u95 Z1374 95)⟩,⟨Z2228,Z5186,Z2228,Z2228⟩,⟨(R u57 Z2950 57),Z6064,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z758,(R Z4112 u79 79),Z7068,Z758⟩,⟨Z1535,(R Z4794 u78 78),(R Z7712 u104 104),Z1535⟩,⟨(R u48 Z2407 48),Z5334,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R Z3237 u31 31),(R Z6380 u104 104),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3548,(R Z6758 u104 104),(R u68 Z171 68)⟩,⟨Z1070,Z4265,Z7228,Z1070⟩,⟨(R u53 Z1879 53),(R Z4940 u79 79),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2661,Z5541,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z392 1),Z3780,Z6866,(R u1 Z392 1)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z4491,Z7392,(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u48 Z2035 48),Z5072,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2806,Z5814,Z2806,Z2806⟩⟩,⟨⟨Z621,(R Z3993 u78 78),Z6972,Z621⟩,⟨(R Z1415 u32 32),Z4729,(R Z7525 u104 104),(R Z1415 u32 32)⟩,⟨(R Z2266 u42 42),Z5220,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3028 121),Z6182,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z864,Z4132,Z7091,Z864⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z4817 u78 78),(R Z7756 u104 104),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2439,Z5389,Z2439,Z2439⟩,⟨Z3341,Z6493,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,Z6537,(R u1 Z5 1)⟩,⟨Z885,Z4142,(R Z7112 u104 104),Z885⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z4824 u78 78),(R Z7797 u104 104),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R (R Z2450 u79 79) u112 112),Z5396,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩⟩,⟨⟨(R u1 Z176 1),Z3568,Z6765,(R u1 Z176 1)⟩,⟨Z1090,Z4281,Z7236,Z1090⟩,⟨(R u117 Z1905 117),(R Z4952 u79 79),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2668,Z5557,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z422 65),Z3787,Z6875,(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),Z4506,Z7403,(R u121 Z1265 121)⟩,⟨(R u57 Z2100 57),Z5079,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2821 53),Z5827,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4006 u78 78),Z6978,(R (R Z647 u78 78) u79 79)⟩,⟨Z1424,(R (R Z4735 u78 78) u79 79),Z7568,Z1424⟩,⟨(R u106 Z2282 106),Z5229,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z3039 121),(R Z6210 u104 104),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3420,(R Z6606 u104 104),(R u65 Z30 65)⟩,⟨Z938,Z4172,(R Z7152 u104 104),Z938⟩,⟨(R Z1736 u42 42),(R Z4871 u78 78),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u48 Z2469 48),Z5426,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z250,Z3595,Z6788,Z250⟩,⟨Z1119,Z4314,Z7274,Z1119⟩,⟨Z1945,(R Z4991 u79 79),Z1945,Z1945⟩,⟨(R u120 Z2710 120),Z5586,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨Z493,Z3833,Z6907,Z493⟩,⟨Z1309,Z4552,Z7432,Z1309⟩,⟨(R u106 Z2173 106),Z5106,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R u120 (R Z2909 u104 104) 120) u128 128),Z5954,(R (R u120 (R Z2909 u104 104) 120) u128 128),(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩⟩,⟨⟨Z664,(R Z4043 u78 78),Z7013,Z664⟩,⟨(R Z1470 u31 31),(R Z4756 u78 78),(R Z7620 u104 104),(R Z1470 u31 31)⟩,⟨Z2342,Z5282,Z2342,Z2342⟩,⟨(R (R Z3100 u122 122) u128 128),Z6280,(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3467,Z6721,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),Z4198,(R Z7182 u104 104),(R u4 Z984 4)⟩,⟨Z1803,(R Z4902 u78 78),Z1803,Z1803⟩,⟨Z2576,Z5478,Z2576,Z2576⟩⟩,⟨⟨Z304,Z3675,Z6814,Z304⟩,⟨(R Z1154 u31 31),Z4373,Z7302,(R Z1154 u31 31)⟩,⟨(R Z1976 u104 104),(R Z5028 u79 79),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2742 117),Z5700,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3880,Z6928,(R u4 Z551 4)⟩,⟨(R Z1340 u122 122),Z4642,Z7466,(R Z1340 u122 122)⟩,⟨Z2215,Z5143,Z2215,Z2215⟩,⟨(R u121 Z2936 121),Z6016,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z710,(R Z4068 u79 79),Z7050,Z710⟩,⟨Z1509,(R Z4778 u78 78),Z7669,Z1509⟩,⟨(R u106 Z2379 106),Z5315,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u64 Z3173 64),Z6336,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3531,Z6743,(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),Z4246,Z7202,(R u53 Z1027 53)⟩,⟨(R u4 Z1836 4),(R Z4925 u79 79),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2634,Z5524,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z352 4),Z3735,Z6841,(R u4 Z352 4)⟩,⟨(R (R Z1208 u32 32) u56 56),Z4414,Z7349,(R (R Z1208 u32 32) u56 56)⟩,⟨Z2021,Z5057,Z2021,Z2021⟩,⟨(R u53 Z2763 53),Z5744,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z3978 u78 78),Z6949,(R u68 Z589 68)⟩,⟨(R u95 Z1379 95),Z4700,Z7501,(R u95 Z1379 95)⟩,⟨Z2235,Z5200,Z2235,Z2235⟩,⟨(R u57 Z3000 57),Z6114,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4117 u79 79),(R Z7076 u104 104),(R Z779 u32 32)⟩,⟨(R Z1551 u78 78),(R Z4801 u78 78),Z7724,(R Z1551 u78 78)⟩,⟨Z2412,Z5354,Z2412,Z2412⟩,⟨(R u64 (R u48 Z3267 48) 64),Z6410,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3376,(R Z6545 u104 104),(R u1 Z13 1)⟩,⟨Z901,Z4154,(R Z7122 u104 104),Z901⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z4843 u78 78),Z7812,(R (R u96 Z1658 96) u128 128)⟩,⟨(R u48 Z2456 48),Z5407,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R u65 Z206 65),Z3577,Z6769,(R u65 Z206 65)⟩,⟨Z1100,Z4290,Z7244,Z1100⟩,⟨(R u117 Z1913 117),(R Z4963 u79 79),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2691 u56 56),Z5563,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u65 Z430 65),Z3793,Z6884,(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),Z4512,Z7408,(R u121 Z1274 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5086,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z5835,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4017 u78 78),Z6985,(R Z651 u79 79)⟩,⟨Z1429,(R (R Z4740 u78 78) u79 79),Z7578,Z1429⟩,⟨Z2316,Z5234,Z2316,Z2316⟩,⟨Z3052,Z6234,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3427,(R Z6662 u104 104),(R u65 Z34 65)⟩,⟨Z961,Z4182,(R Z7159 u104 104),Z961⟩,⟨(R u106 Z1755 106),(R Z4877 u78 78),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z5443,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩⟩,⟨⟨Z258,Z3632,Z6793,Z258⟩,⟨Z1123,Z4346,Z7283,Z1123⟩,⟨Z1950,(R Z4999 u79 79),Z1950,Z1950⟩,⟨(R u53 Z2725 53),Z5672,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z514,Z3854,Z6912,Z514⟩,⟨Z1315,Z4614,Z7440,Z1315⟩,⟨(R (R u106 Z2183 106) u122 122),Z5112,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 Z2916 57),Z5966,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z668,(R Z4047 u78 78),Z7020,Z668⟩,⟨(R u95 Z1474 95),(R Z4762 u78 78),Z7636,(R u95 Z1474 95)⟩,⟨Z2347,Z5290,Z2347,Z2347⟩,⟨Z3105,Z6294,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3491,Z6727,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),Z4218,Z7188,(R u4 Z990 4)⟩,⟨Z1814,(R Z4907 u79 79),Z1814,Z1814⟩,⟨Z2583,Z5486,Z2583,Z2583⟩⟩,⟨⟨Z330,Z3682,Z6822,Z330⟩,⟨(R u95 Z1160 95),Z4385,Z7309,(R u95 Z1160 95)⟩,⟨Z1983,(R Z5034 u79 79),Z1983,Z1983⟩,⟨(R u117 Z2747 117),Z5717,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3884,Z6934,(R u4 Z560 4)⟩,⟨(R Z1364 u31 31),Z4673,Z7472,(R Z1364 u31 31)⟩,⟨Z2220,Z5163,Z2220,Z2220⟩,⟨(R u121 Z2941 121),Z6040,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z718,(R Z4088 u79 79),Z7057,Z718⟩,⟨Z1519,(R Z4783 u78 78),Z7689,Z1519⟩,⟨(R (R Z2398 u78 78) u112 112),Z5324,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R (R Z3205 u122 122) u128 128),Z6351,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3539,Z6748,(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),Z4252,Z7212,(R u117 Z1056 117)⟩,⟨(R u68 Z1853 68),(R Z4931 u79 79),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2646,Z5530,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z366 68),Z3741,Z6845,(R u68 Z366 68)⟩,⟨(R u96 Z1213 96),Z4420,Z7359,(R u96 Z1213 96)⟩,⟨(R Z2025 u104 104),Z5062,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z5751,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z599,(R Z3985 u78 78),Z6959,Z599⟩,⟨(R u95 Z1386 95),Z4705,(R Z7506 u104 104),(R u95 Z1386 95)⟩,⟨Z2239,Z5207,Z2239,Z2239⟩,⟨(R u57 Z3011 57),Z6130,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4121,Z7080,(R u65 Z840 65)⟩,⟨(R u96 (R u95 Z1584 95) 96),(R Z4807 u78 78),Z7743,(R u96 (R u95 Z1584 95) 96)⟩,⟨Z2416,Z5362,Z2416,Z2416⟩,⟨Z3317,Z6434,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3385,Z6550,(R u65 Z21 65)⟩,⟨Z913,Z4159,(R Z7131 u104 104),Z913⟩,⟨(R u65 Z1692 65),(R Z4848 u78 78),(R Z7833 u104 104),(R u65 Z1692 65)⟩,⟨(R u48 Z2461 48),Z5415,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R u65 Z213 65),Z3582,Z6776,(R u65 Z213 65)⟩,⟨Z1105,Z4304,Z7252,Z1105⟩,⟨Z1924,(R Z4968 u79 79),Z1924,Z1924⟩,⟨(R u120 Z2697 120),Z5574,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z446,Z3801,Z6891,Z446⟩,⟨(R u121 Z1280 121),Z4530,Z7420,(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),Z5093,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2845 117),Z5856,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z656,(R Z4026 u78 78),Z6989,Z656⟩,⟨(R u96 Z1433 96),(R (R Z4746 u78 78) u79 79),Z7589,(R u96 Z1433 96)⟩,⟨Z2321,Z5252,Z2321,Z2321⟩,⟨(R u64 Z3070 64),Z6246,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3454,Z6692,(R u4 (R u1 Z38 1) 4)⟩,⟨Z968,Z4187,Z7168,Z968⟩,⟨Z1782,(R Z4889 u78 78),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5452,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z276 u78 78),Z3641,Z6798,(R Z276 u78 78)⟩,⟨Z1127,Z4352,Z7293,Z1127⟩,⟨Z1968,(R Z5004 u79 79),Z1968,Z1968⟩,⟨(R u53 Z2732 53),Z5679,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z535,Z3868,Z6918,Z535⟩,⟨Z1322,Z4620,Z7449,Z1322⟩,⟨(R (R u106 Z2188 106) u122 122),Z5129,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u57 Z2921 57),Z5974,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z672,(R Z4052 u79 79),Z7031,Z672⟩,⟨(R u95 Z1485 95),(R Z4767 u78 78),Z7645,(R u95 Z1485 95)⟩,⟨(R u48 Z2352 48),Z5302,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6309,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3498,Z6734,(R u4 Z149 4)⟩,⟨(R u68 Z1006 68),Z4230,Z7192,(R u68 Z1006 68)⟩,⟨Z1818,(R Z4913 u79 79),Z1818,Z1818⟩,⟨Z2602,Z5500,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z335 4),Z3691,Z6826,(R u4 Z335 4)⟩,⟨(R u95 Z1172 95),Z4392,Z7329,(R u95 Z1172 95)⟩,⟨Z1995,(R Z5045 u79 79),Z1995,Z1995⟩,⟨(R u117 Z2751 117),Z5724,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3894 u78 78),Z6939,(R u4 Z566 4)⟩,⟨Z1370,Z4684,Z7479,Z1370⟩,⟨Z2224,Z5178,Z2224,Z2224⟩,⟨(R (R u121 Z2945 121) u122 122),Z6058,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z729 u31 31),(R Z4100 u79 79),Z7063,(R Z729 u31 31)⟩,⟨(R u96 Z1530 96),(R Z4788 u78 78),Z7693,(R u96 Z1530 96)⟩,⟨(R u48 Z2404 48),Z5329,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3209 u122 122),Z6362,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3545,Z6752,(R u68 Z168 68)⟩,⟨(R u117 Z1065 117),Z4257,(R Z7221 u104 104),(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),(R Z4936 u79 79),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2658,Z5537,Z2658,Z2658⟩⟩,⟨⟨(R Z384 u104 104),Z3775,(R Z6863 u104 104),(R Z384 u104 104)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z4483,(R Z7384 u104 104),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2029,Z5068,Z2029,Z2029⟩,⟨(R u117 Z2787 117),Z5794,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z608,(R Z3989 u78 78),(R Z6965 u104 104),Z608⟩,⟨Z1396,Z4724,(R Z7516 u104 104),Z1396⟩,⟨(R u48 Z2248 48),Z5214,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u57 Z3015 57),Z6172,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4126,Z7085,(R u65 Z851 65)⟩,⟨(R u95 Z1594 95),(R Z4812 u78 78),Z7751,(R u95 Z1594 95)⟩,⟨Z2420,Z5371,Z2420,Z2420⟩,⟨Z3335,Z6454,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,Z6556,(R u65 Z25 65)⟩,⟨Z917,Z4167,Z7135,Z917⟩,⟨Z1712,(R Z4857 u78 78),Z7849,Z1712⟩,⟨(R u48 Z2465 48),Z5420,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z225,Z3589,Z6782,Z225⟩,⟨Z1113,Z4309,Z7265,Z1113⟩,⟨Z1935,(R Z4974 u79 79),Z1935,Z1935⟩,⟨(R u120 Z2703 120),Z5579,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u106 Z470 106),Z3808,Z6902,(R u106 Z470 106)⟩,⟨Z1299,Z4545,(R Z7428 u104 104),Z1299⟩,⟨(R u106 Z2164 106),Z5100,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u120 Z2898 120),Z5867,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z660,(R Z4038 u78 78),Z6998,Z660⟩,⟨(R u96 Z1439 96),(R Z4751 u78 78),Z7593,(R u96 Z1439 96)⟩,⟨Z2328,Z5266,Z2328,Z2328⟩,⟨Z3086,Z6256,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3462,Z6717,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),Z4193,Z7177,(R u4 Z976 4)⟩,⟨Z1791,(R Z4895 u78 78),Z1791,Z1791⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5462,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z289,Z3651,Z6803,Z289⟩,⟨Z1135,Z4362,Z7297,Z1135⟩,⟨(R Z1972 u104 104),(R Z5011 u79 79),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2738 117),Z5685,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z544 u79 79),Z3876,Z6922,(R Z544 u79 79)⟩,⟨(R Z1336 u122 122),Z4632,(R Z7462 u104 104),(R Z1336 u122 122)⟩,⟨Z2207,Z5137,Z2207,Z2207⟩,⟨(R u57 Z2927 57),Z5989,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z678,(R Z4060 u79 79),Z7042,Z678⟩,⟨Z1505,(R Z4772 u78 78),Z7660,Z1505⟩,⟨(R u48 Z2362 48),Z5310,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6326 u104 104),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3505,Z6738,(R u4 Z155 4)⟩,⟨(R u68 Z1013 68),Z4236,Z7197,(R u68 Z1013 68)⟩,⟨(R u4 Z1828 4),(R Z4919 u79 79),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2610 u122 122),Z5507,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u4 Z345 4),Z3722,Z6834,(R u4 Z345 4)⟩,⟨Z1185,Z4402,Z7339,Z1185⟩,⟨Z2003,(R Z5050 u79 79),Z2003,Z2003⟩,⟨(R u53 Z2759 53),Z5731,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3967,Z6943,(R u68 Z581 68)⟩,⟨Z1375,Z4689,Z7489,Z1375⟩,⟨Z2230,Z5190,Z2230,Z2230⟩,⟨(R u57 Z2951 57),(R Z6080 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z759,(R Z4113 u79 79),Z7069,Z759⟩,⟨(R u96 Z1537 96),(R Z4796 u78 78),Z7713,(R u96 Z1537 96)⟩,⟨(R u48 Z2408 48),Z5337,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u95 Z3256 95),Z6390,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3550,Z6759,(R u68 Z172 68)⟩,⟨Z1076,Z4266,Z7231,Z1076⟩,⟨(R u53 Z1885 53),(R Z4943 u79 79),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2662,Z5551,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z398 1),Z3782,(R Z6869 u104 104),(R u1 Z398 1)⟩,⟨Z1235,Z4493,Z7398,Z1235⟩,⟨(R u48 Z2041 48),Z5073,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u53 Z2817 53),Z5815,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z625,(R Z3994 u78 78),Z6974,Z625⟩,⟨(R Z1416 u32 32),Z4730,Z7527,(R Z1416 u32 32)⟩,⟨(R u106 Z2270 106),Z5223,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3029 121),Z6189,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z869,Z4133,Z7096,Z869⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z4818 u78 78),Z7759,(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2441,Z5391,Z2441,Z2441⟩,⟨Z3351,Z6494,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3359,Z6541,(R u1 Z8 1)⟩,⟨Z888,Z4143,Z7114,Z888⟩,⟨(R u96 Z1643 96),(R Z4825 u78 78),Z7798,(R u96 Z1643 96)⟩,⟨(R (R Z2451 u79 79) u112 112),Z5403,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3570,Z6766,(R u1 Z180 1)⟩,⟨Z1093,Z4282,Z7238,Z1093⟩,⟨(R u117 Z1907 117),(R Z4954 u79 79),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2669,Z5558,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z424 65),Z3789,Z6876,(R u65 Z424 65)⟩,⟨(R u121 Z1268 121),Z4508,(R Z7405 u104 104),(R u121 Z1268 121)⟩,⟨(R u57 Z2102 57),Z5080,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2822 53),Z5829,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4008 u78 78),Z6979,(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1425 96),(R (R Z4736 u78 78) u79 79),Z7571,(R u96 Z1425 96)⟩,⟨(R u106 Z2284 106),Z5230,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z3040 121),(R Z6212 u104 104),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3422,(R Z6654 u104 104),(R u65 Z31 65)⟩,⟨Z940,Z4178,Z7154,Z940⟩,⟨(R u106 Z1743 106),(R Z4873 u78 78),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u64 (R u48 Z2470 48) 64),Z5428,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩⟩,⟨⟨Z251,Z3596,Z6789,Z251⟩,⟨Z1120,Z4316,Z7275,Z1120⟩,⟨Z1946,(R Z4993 u79 79),Z1946,Z1946⟩,⟨Z2716,Z5654,Z2716,Z2716⟩⟩,⟨⟨Z499,Z3835,Z6909,Z499⟩,⟨Z1310,Z4589,Z7434,Z1310⟩,⟨(R u106 Z2175 106),Z5107,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R u120 (R Z2910 u104 104) 120) u128 128),Z5958,(R (R u120 (R Z2910 u104 104) 120) u128 128),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩⟩,⟨⟨Z665,(R Z4044 u78 78),Z7014,Z665⟩,⟨(R Z1471 u31 31),(R Z4757 u78 78),Z7624,(R Z1471 u31 31)⟩,⟨Z2344,Z5283,Z2344,Z2344⟩,⟨(R (R Z3101 u122 122) u128 128),Z6282,(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3470,Z6724,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),Z4200,Z7183,(R u4 Z986 4)⟩,⟨Z1805,(R Z4903 u78 78),Z1805,Z1805⟩,⟨Z2580,Z5479,Z2580,Z2580⟩⟩,⟨⟨Z317,Z3677,Z6818,Z317⟩,⟨(R Z1155 u31 31),Z4374,Z7303,(R Z1155 u31 31)⟩,⟨Z1977,(R Z5030 u79 79),Z1977,Z1977⟩,⟨(R u117 Z2743 117),Z5705,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3881,Z6929,(R u4 Z554 4)⟩,⟨Z1341,Z4644,(R Z7468 u104 104),Z1341⟩,⟨Z2216,Z5146,Z2216,Z2216⟩,⟨(R u121 Z2937 121),Z6020,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z712,(R Z4073 u79 79),Z7053,Z712⟩,⟨Z1510,(R Z4779 u78 78),Z7671,Z1510⟩,⟨(R u106 Z2380 106),Z5318,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u64 Z3174 64),Z6338,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3533,Z6744,(R u68 Z161 68)⟩,⟨(R u53 Z1032 53),Z4247,Z7203,(R u53 Z1032 53)⟩,⟨(R u4 Z1837 4),(R Z4926 u79 79),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2635,Z5526,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z353 4),Z3737,(R Z6842 u104 104),(R u4 Z353 4)⟩,⟨(R u96 Z1210 96),Z4416,(R Z7356 u104 104),(R u96 Z1210 96)⟩,⟨Z2022,Z5058,Z2022,Z2022⟩,⟨(R u120 (R u117 Z2780 117) 120),Z5745,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z590 68),(R Z3979 u78 78),Z6952,(R u68 Z590 68)⟩,⟨Z1381,Z4701,Z7502,Z1381⟩,⟨Z2236,Z5203,Z2236,Z2236⟩,⟨(R u57 Z3002 57),Z6118,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R Z4118 u79 79),Z7077,(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u96 (R u95 Z1580 95) 96),(R Z4802 u78 78),Z7727,(R u96 (R u95 Z1580 95) 96)⟩,⟨Z2413,Z5355,Z2413,Z2413⟩,⟨(R u64 (R u48 Z3270 48) 64),Z6412,(R u64 (R u48 Z3270 48) 64),(R u64 (R u48 Z3270 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,(R Z6546 u104 104),(R u1 Z15 1)⟩,⟨Z903,Z4156,Z7123,Z903⟩,⟨(R u1 Z1663 1),(R Z4844 u78 78),(R Z7819 u104 104),(R u1 Z1663 1)⟩,⟨(R u64 (R u48 Z2457 48) 64),Z5409,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3578,(R Z6773 u104 104),(R u65 Z207 65)⟩,⟨Z1101,Z4293,Z7245,Z1101⟩,⟨(R u117 Z1914 117),(R Z4964 u79 79),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2692 u56 56),Z5564,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u65 Z431 65),Z3794,Z6885,(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z4520,Z7412,(R u121 Z1276 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5087,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z5836,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z653,(R Z4018 u78 78),(R Z6986 u104 104),Z653⟩,⟨Z1430,(R (R Z4742 u78 78) u79 79),Z7581,Z1430⟩,⟨Z2318,Z5247,Z2318,Z2318⟩,⟨(R u64 Z3059 64),Z6236,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨Z35,Z3441,(R Z6664 u104 104),Z35⟩,⟨Z964,Z4184,(R Z7160 u104 104),Z964⟩,⟨Z1761,(R Z4880 u78 78),Z1761,Z1761⟩,⟨(R u64 (R u48 Z2474 48) 64),Z5445,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩⟩,⟨⟨Z264,Z3633,Z6794,Z264⟩,⟨Z1124,Z4348,Z7284,Z1124⟩,⟨Z1957,(R Z5000 u79 79),Z1957,Z1957⟩,⟨(R u53 Z2728 53),Z5674,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z515,Z3860,Z6913,Z515⟩,⟨Z1316,Z4615,Z7441,Z1316⟩,⟨(R (R u106 Z2185 106) u122 122),Z5113,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 Z2917 57),Z5968,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z669,(R Z4048 u78 78),(R Z7023 u104 104),Z669⟩,⟨(R u95 Z1475 95),(R Z4763 u78 78),(R Z7637 u104 104),(R u95 Z1475 95)⟩,⟨Z2348,Z5291,Z2348,Z2348⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6298,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3493,Z6728,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),Z4220,Z7189,(R u68 Z999 68)⟩,⟨Z1815,(R Z4909 u79 79),Z1815,Z1815⟩,⟨Z2585,Z5496,Z2585,Z2585⟩⟩,⟨⟨(R Z332 u79 79),Z3683,(R Z6823 u104 104),(R Z332 u79 79)⟩,⟨Z1161,Z4388,Z7310,Z1161⟩,⟨Z1984,(R Z5035 u79 79),Z1984,Z1984⟩,⟨(R u117 Z2748 117),Z5719,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3885,Z6935,(R u4 Z561 4)⟩,⟨(R Z1366 u31 31),Z4674,(R Z7474 u104 104),(R Z1366 u31 31)⟩,⟨Z2221,Z5166,Z2221,Z2221⟩,⟨(R u121 Z2942 121),Z6044,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z720,(R Z4090 u79 79),Z7058,Z720⟩,⟨Z1520,(R Z4784 u78 78),Z7690,Z1520⟩,⟨Z2401,Z5325,Z2401,Z2401⟩,⟨(R (R Z3206 u122 122) u128 128),Z6354,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3540,Z6749,(R u68 Z165 68)⟩,⟨(R u117 Z1058 117),Z4253,Z7217,(R u117 Z1058 117)⟩,⟨(R u68 Z1854 68),(R Z4932 u79 79),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2647,Z5531,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z371 68),Z3756,Z6846,(R u68 Z371 68)⟩,⟨(R u96 Z1216 96),Z4470,Z7373,(R u96 Z1216 96)⟩,⟨(R Z2026 u104 104),Z5064,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u117 Z2784 117),Z5752,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z602,(R Z3986 u78 78),Z6960,Z602⟩,⟨Z1387,Z4706,Z7508,Z1387⟩,⟨Z2240,Z5208,Z2240,Z2240⟩,⟨(R u57 Z3012 57),Z6132,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4122,Z7082,(R u65 Z843 65)⟩,⟨(R u96 (R u95 Z1586 95) 96),(R Z4808 u78 78),Z7745,(R u96 (R u95 Z1586 95) 96)⟩,⟨Z2417,Z5364,Z2417,Z2417⟩,⟨Z3319,Z6442,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3386,Z6552,(R u65 Z22 65)⟩,⟨Z914,Z4160,Z7132,Z914⟩,⟨(R u65 Z1698 65),(R Z4850 u78 78),(R Z7834 u104 104),(R u65 Z1698 65)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z5416,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩⟩,⟨⟨(R u65 Z214 65),Z3583,Z6779,(R u65 Z214 65)⟩,⟨Z1107,Z4305,Z7253,Z1107⟩,⟨Z1929,(R Z4970 u79 79),Z1929,Z1929⟩,⟨(R u120 Z2698 120),Z5575,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z461,Z3803,Z6894,Z461⟩,⟨Z1282,Z4533,Z7421,Z1282⟩,⟨(R u121 Z2126 121),Z5094,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2846 117),Z5861,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z657,(R Z4028 u78 78),Z6994,Z657⟩,⟨Z1435,(R (R Z4748 u78 78) u79 79),Z7590,Z1435⟩,⟨Z2322,Z5253,Z2322,Z2322⟩,⟨(R u64 Z3071 64),Z6250,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3455,Z6714,(R u4 (R u1 Z39 1) 4)⟩,⟨Z969,Z4188,Z7173,Z969⟩,⟨Z1787,(R Z4891 u78 78),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5453,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z279 u78 78),Z3642,Z6799,(R Z279 u78 78)⟩,⟨Z1128,Z4358,Z7294,Z1128⟩,⟨Z1969,(R Z5006 u79 79),Z1969,Z1969⟩,⟨(R u53 Z2735 53),Z5681,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z540 u79 79),Z3873,Z6919,(R Z540 u79 79)⟩,⟨Z1326,Z4625,Z7450,Z1326⟩,⟨Z2189,Z5132,Z2189,Z2189⟩,⟨(R u57 Z2922 57),Z5976,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z675,(R Z4056 u79 79),Z7037,Z675⟩,⟨(R u95 Z1487 95),(R Z4768 u78 78),(R Z7646 u104 104),(R u95 Z1487 95)⟩,⟨Z2356,Z5304,Z2356,Z2356⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6310,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3500,Z6735,(R u4 Z150 4)⟩,⟨(R u68 Z1008 68),Z4232,Z7194,(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),(R Z4915 u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2607 u122 122),Z5501,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u4 Z339 4),Z3718,Z6829,(R u4 Z339 4)⟩,⟨(R u95 Z1175 95),Z4397,Z7333,(R u95 Z1175 95)⟩,⟨Z1998,(R Z5046 u79 79),Z1998,Z1998⟩,⟨(R u117 Z2752 117),Z5726,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z574 68),(R Z3895 u78 78),(R Z6940 u104 104),(R u68 Z574 68)⟩,⟨(R u95 Z1372 95),Z4685,Z7480,(R u95 Z1372 95)⟩,⟨Z2225,Z5181,Z2225,Z2225⟩,⟨(R u57 Z2947 57),Z6061,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z730 u31 31),(R Z4101 u79 79),Z7064,(R Z730 u31 31)⟩,⟨Z1531,(R Z4790 u78 78),Z7694,Z1531⟩,⟨(R u48 Z2405 48),Z5331,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3211,Z6364,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3546,Z6754,(R u68 Z169 68)⟩,⟨(R u117 Z1067 117),Z4258,Z7224,(R u117 Z1067 117)⟩,⟨Z1871,(R Z4937 u79 79),Z1871,Z1871⟩,⟨Z2659,Z5539,Z2659,Z2659⟩⟩,⟨⟨Z387,Z3776,Z6864,Z387⟩,⟨(R u120 Z1224 120),Z4489,(R Z7385 u104 104),(R u120 Z1224 120)⟩,⟨Z2031,Z5070,Z2031,Z2031⟩,⟨(R u117 Z2788 117),Z5795,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z609,(R Z3990 u78 78),Z6968,Z609⟩,⟨Z1397,Z4726,Z7518,Z1397⟩,⟨(R u48 Z2259 48),Z5217,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u121 Z3026 121),Z6174,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4128,Z7087,(R u65 Z854 65)⟩,⟨(R u95 Z1597 95),(R Z4814 u78 78),(R Z7754 u104 104),(R u95 Z1597 95)⟩,⟨Z2421,Z5387,Z2421,Z2421⟩,⟨Z3337,Z6466,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3415,Z6557,(R u65 Z26 65)⟩,⟨Z922,Z4169,Z7145,Z922⟩,⟨Z1724,(R Z4858 u78 78),Z1724,Z1724⟩,⟨(R u64 (R u48 Z2466 48) 64),Z5422,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩⟩,⟨⟨Z228,Z3591,Z6783,Z228⟩,⟨Z1114,Z4310,(R Z7266 u104 104),Z1114⟩,⟨Z1937,(R Z4976 u79 79),Z1937,Z1937⟩,⟨(R u120 Z2704 120),Z5580,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u106 Z476 106),Z3809,Z6904,(R u106 Z476 106)⟩,⟨Z1300,Z4546,Z7429,Z1300⟩,⟨(R u106 Z2166 106),Z5101,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),Z5868,(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨Z661,(R Z4040 u78 78),Z6999,Z661⟩,⟨Z1444,(R Z4752 u78 78),Z7594,Z1444⟩,⟨Z2330,Z5267,Z2330,Z2330⟩,⟨Z3087,(R Z6272 u104 104),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3463,Z6718,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),Z4194,Z7178,(R u4 Z978 4)⟩,⟨Z1796,(R Z4896 u78 78),Z1796,Z1796⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5463,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z301,Z3671,Z6808,Z301⟩,⟨(R Z1150 u31 31),Z4364,Z7299,(R Z1150 u31 31)⟩,⟨(R Z1973 u104 104),(R Z5021 u79 79),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2739 117),Z5686,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z545 u79 79),Z3877,Z6924,(R Z545 u79 79)⟩,⟨(R Z1337 u122 122),Z4638,Z7463,(R Z1337 u122 122)⟩,⟨Z2210,Z5139,Z2210,Z2210⟩,⟨(R u57 Z2928 57),Z5990,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z706,(R Z4064 u79 79),Z7043,Z706⟩,⟨Z1506,(R Z4773 u78 78),Z7665,Z1506⟩,⟨(R u48 Z2363 48),Z5311,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3158,(R Z6328 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3506,Z6740,(R u4 Z156 4)⟩,⟨(R u68 Z1015 68),Z4242,Z7198,(R u68 Z1015 68)⟩,⟨(R u4 Z1831 4),(R Z4920 u79 79),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2611 u122 122),Z5508,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u4 Z346 4),Z3724,Z6835,(R u4 Z346 4)⟩,⟨(R Z1203 u32 32),Z4410,Z7340,(R Z1203 u32 32)⟩,⟨Z2014,(R Z5054 u79 79),Z2014,Z2014⟩,⟨(R u53 Z2760 53),Z5738,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z3974 u78 78) u79 79),Z6944,(R u68 Z583 68)⟩,⟨Z1376,Z4690,Z7490,Z1376⟩,⟨Z2232,Z5191,Z2232,Z2232⟩,⟨(R u57 Z2953 57),Z6092,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z760,(R Z4114 u79 79),Z7070,Z760⟩,⟨(R u96 Z1539 96),(R Z4797 u78 78),Z7714,(R u96 Z1539 96)⟩,⟨(R u48 Z2409 48),Z5338,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u95 Z3257 95),Z6402,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3551,Z6760,(R u68 Z173 68)⟩,⟨Z1077,Z4270,(R Z7232 u104 104),Z1077⟩,⟨(R u53 Z1891 53),(R Z4949 u79 79),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2663,Z5553,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z415 65),Z3783,(R Z6870 u104 104),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z4494,Z7399,(R u57 Z1239 57)⟩,⟨(R Z2053 u56 56),Z5074,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u53 Z2818 53),Z5816,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z644,(R Z3996 u78 78),Z6975,Z644⟩,⟨(R Z1419 u32 32),Z4732,Z7528,(R Z1419 u32 32)⟩,⟨(R u106 Z2271 106),Z5224,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3036 121),Z6193,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z877,Z4134,Z7099,Z877⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z4820 u78 78),Z7760,(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2444,Z5392,Z2444,Z2444⟩,⟨Z3352,Z6496,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3373,Z6542,(R u1 Z10 1)⟩,⟨Z895,Z4146,Z7115,Z895⟩,⟨(R u96 Z1644 96),(R Z4840 u78 78),Z7800,(R u96 Z1644 96)⟩,⟨(R (R Z2452 u79 79) u112 112),Z5405,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3574,Z6767,(R u1 Z186 1)⟩,⟨Z1097,Z4284,(R Z7242 u104 104),Z1097⟩,⟨(R u117 Z1909 117),(R Z4958 u79 79),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2689 u56 56),Z5560,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z427 65),Z3791,Z6878,(R u65 Z427 65)⟩,⟨(R u121 Z1270 121),Z4509,Z7406,(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5083,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z5830,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4014 u78 78),Z6980,(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1426 96),(R (R Z4737 u78 78) u79 79),(R Z7572 u104 104),(R u96 Z1426 96)⟩,⟨(R Z2293 u112 112),Z5232,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u121 Z3041 121),Z6222,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3424,(R Z6656 u104 104),(R u65 Z32 65)⟩,⟨Z941,Z4180,Z7155,Z941⟩,⟨(R u106 Z1749 106),(R Z4874 u78 78),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z5429,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩⟩,⟨⟨Z253,Z3613,Z6790,Z253⟩,⟨Z1121,Z4322,(R Z7278 u104 104),Z1121⟩,⟨Z1948,(R Z4996 u79 79),Z1948,Z1948⟩,⟨(R u53 Z2722 53),Z5658,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z500,Z3837,Z6910,Z500⟩,⟨Z1313,Z4612,(R Z7438 u104 104),Z1313⟩,⟨(R u106 Z2177 106),Z5109,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u120 (R Z2911 u104 104) 120) u128 128),Z5962,(R (R u120 (R Z2911 u104 104) 120) u128 128),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩⟩,⟨⟨Z666,(R Z4045 u78 78),(R Z7016 u104 104),Z666⟩,⟨Z1472,(R Z4759 u78 78),Z7627,Z1472⟩,⟨Z2345,Z5286,Z2345,Z2345⟩,⟨(R Z3102 u122 122),Z6284,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3488,(R Z6725 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),Z4206,Z7184,(R u4 Z987 4)⟩,⟨Z1808,(R Z4904 u79 79),Z1808,Z1808⟩,⟨Z2581,Z5482,Z2581,Z2581⟩⟩,⟨⟨(R Z328 u79 79),Z3679,Z6819,(R Z328 u79 79)⟩,⟨Z1156,Z4376,Z7304,Z1156⟩,⟨Z1978,(R Z5031 u79 79),Z1978,Z1978⟩,⟨(R u117 Z2744 117),Z5706,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3882,Z6932,(R u4 Z555 4)⟩,⟨Z1349,Z4646,Z7469,Z1349⟩,⟨Z2217,Z5157,Z2217,Z2217⟩,⟨(R u121 Z2938 121),Z6034,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z714,(R Z4078 u79 79),Z7055,Z714⟩,⟨Z1517,(R Z4781 u78 78),(R Z7673 u104 104),Z1517⟩,⟨Z2382,Z5319,Z2382,Z2382⟩,⟨Z3183,Z6340,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3534,Z6745,(R u68 Z162 68)⟩,⟨(R u53 Z1038 53),Z4248,Z7204,(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),(R Z4928 u79 79),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2636,Z5527,Z2636,Z2636⟩⟩,⟨⟨(R u68 Z361 68),Z3738,Z6843,(R u68 Z361 68)⟩,⟨Z1211,Z4417,Z7357,Z1211⟩,⟨Z2023,Z5059,Z2023,Z2023⟩,⟨(R u120 (R u117 Z2781 117) 120),Z5746,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z592 68),(R Z3980 u78 78),(R Z6953 u104 104),(R u68 Z592 68)⟩,⟨(R u95 Z1384 95),Z4702,Z7504,(R u95 Z1384 95)⟩,⟨Z2237,Z5205,Z2237,Z2237⟩,⟨(R u57 Z3003 57),Z6126,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4119 u79 79),Z7078,(R u1 Z814 1)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z4804 u78 78),Z7741,(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2414,Z5358,Z2414,Z2414⟩,⟨(R u64 (R u48 Z3276 48) 64),Z6422,(R u64 (R u48 Z3276 48) 64),(R u64 (R u48 Z3276 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3382,(R Z6548 u104 104),(R u1 Z18 1)⟩,⟨Z908,Z4157,Z7124,Z908⟩,⟨(R u1 Z1668 1),(R Z4846 u78 78),Z7824,(R u1 Z1668 1)⟩,⟨(R u48 Z2459 48),Z5410,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R u65 Z208 65),Z3579,Z6774,(R u65 Z208 65)⟩,⟨Z1102,Z4294,Z7250,Z1102⟩,⟨(R u117 Z1917 117),(R Z4965 u79 79),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2693 120),Z5565,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z436,Z3799,Z6886,Z436⟩,⟨(R u121 Z1277 121),Z4521,Z7418,(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),Z5088,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2843 117),Z5837,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z654,(R Z4020 u78 78),Z6987,Z654⟩,⟨(R u96 Z1431 96),(R (R Z4743 u78 78) u79 79),(R Z7582 u104 104),(R u96 Z1431 96)⟩,⟨Z2319,Z5249,Z2319,Z2319⟩,⟨(R u64 Z3063 64),Z6238,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3446,Z6680,(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,Z4185,Z7164,Z966⟩,⟨Z1765,(R Z4881 u78 78),Z1765,Z1765⟩,⟨(R u48 Z2476 48),Z5446,(R u48 Z2476 48),(R u48 Z2476 48)⟩⟩,⟨⟨Z270,Z3635,Z6795,Z270⟩,⟨Z1125,Z4349,Z7287,Z1125⟩,⟨Z1959,(R Z5001 u79 79),Z1959,Z1959⟩,⟨(R u53 Z2729 53),Z5677,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z517,Z3861,Z6914,Z517⟩,⟨Z1317,Z4616,(R Z7447 u104 104),Z1317⟩,⟨(R (R u106 Z2186 106) u122 122),Z5114,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z2918 57),Z5970,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z670,(R Z4049 u79 79),Z7027,Z670⟩,⟨(R u95 Z1476 95),(R Z4765 u78 78),Z7639,(R u95 Z1476 95)⟩,⟨(R u48 Z2350 48),Z5298,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6302,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3495,Z6732,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),Z4222,Z7190,(R u68 Z1002 68)⟩,⟨Z1816,(R Z4910 u79 79),Z1816,Z1816⟩,⟨Z2598,Z5497,Z2598,Z2598⟩⟩,⟨⟨(R Z333 u79 79),Z3684,Z6824,(R Z333 u79 79)⟩,⟨(R u95 Z1163 95),Z4389,Z7321,(R u95 Z1163 95)⟩,⟨Z1986,(R Z5042 u79 79),Z1986,Z1986⟩,⟨(R u117 Z2749 117),Z5722,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3886,Z6936,(R u4 Z563 4)⟩,⟨(R Z1367 u31 31),Z4676,(R Z7475 u104 104),(R Z1367 u31 31)⟩,⟨Z2222,Z5167,Z2222,Z2222⟩,⟨(R u121 Z2943 121),Z6046,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z723,(R Z4092 u79 79),Z7060,Z723⟩,⟨(R u96 Z1527 96),(R Z4785 u78 78),(R Z7691 u104 104),(R u96 Z1527 96)⟩,⟨(R u48 Z2402 48),Z5326,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R (R Z3207 u122 122) u128 128),Z6358,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3542,Z6750,(R u68 Z166 68)⟩,⟨(R u117 Z1059 117),Z4254,Z7219,(R u117 Z1059 117)⟩,⟨(R u68 Z1859 68),(R Z4934 u79 79),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2648,Z5533,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z372 68),Z3762,Z6859,(R u68 Z372 68)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z4481,(R Z7377 u104 104),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R Z2027 u104 104),Z5065,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u117 Z2785 117),Z5790,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z603,(R Z3987 u78 78),Z6961,Z603⟩,⟨Z1391,Z4708,Z7509,Z1391⟩,⟨Z2241,Z5210,Z2241,Z2241⟩,⟨(R u57 Z3013 57),Z6154,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4124,Z7083,(R u65 Z845 65)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z4810 u78 78),(R Z7748 u104 104),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2418,Z5365,Z2418,Z2418⟩,⟨Z3323,Z6450,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,Z6553,(R u65 Z23 65)⟩,⟨Z915,Z4165,Z7133,Z915⟩,⟨(R u65 Z1700 65),(R Z4854 u78 78),(R Z7837 u104 104),(R u65 Z1700 65)⟩,⟨(R u48 Z2463 48),Z5417,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u65 Z218 65),Z3585,Z6780,(R u65 Z218 65)⟩,⟨Z1108,Z4306,Z7254,Z1108⟩,⟨Z1931,(R Z4971 u79 79),Z1931,Z1931⟩,⟨(R u120 Z2699 120),Z5576,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z462 u42 42),Z3805,Z6898,(R Z462 u42 42)⟩,⟨Z1288,Z4536,Z7423,Z1288⟩,⟨(R u121 Z2128 121),Z5096,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2848 117),Z5862,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z658,(R Z4029 u78 78),(R Z6995 u104 104),Z658⟩,⟨Z1436,(R (R Z4749 u78 78) u79 79),(R Z7591 u104 104),Z1436⟩,⟨Z2323,Z5256,Z2323,Z2323⟩,⟨Z3072,Z6253,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3456,Z6715,(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,Z4189,Z7175,Z970⟩,⟨Z1788,(R Z4892 u78 78),Z1788,Z1788⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5459,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z280 u78 78),Z3644,(R Z6800 u104 104),(R Z280 u78 78)⟩,⟨Z1129,Z4360,Z7295,Z1129⟩,⟨Z1970,(R Z5009 u79 79),Z1970,Z1970⟩,⟨(R u53 Z2736 53),Z5682,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z541 u79 79),Z3874,Z6920,(R Z541 u79 79)⟩,⟨Z1328,Z4626,Z7451,Z1328⟩,⟨Z2198,Z5133,Z2198,Z2198⟩,⟨(R u57 Z2925 57),Z5978,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z676,(R Z4057 u79 79),Z7038,Z676⟩,⟨Z1498,(R Z4769 u78 78),Z7648,Z1498⟩,⟨Z2357,Z5305,Z2357,Z2357⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6312,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3501,Z6736,(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),Z4233,Z7195,(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),(R Z4916 u79 79),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2608 u122 122),Z5502,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u4 Z340 4),Z3719,Z6832,(R u4 Z340 4)⟩,⟨Z1178,Z4398,(R Z7337 u104 104),Z1178⟩,⟨Z2001,(R Z5048 u79 79),Z2001,Z2001⟩,⟨Z2753,Z5729,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z577 68),Z3915,Z6941,(R u68 Z577 68)⟩,⟨(R u95 Z1373 95),Z4686,Z7483,(R u95 Z1373 95)⟩,⟨Z2226,Z5182,Z2226,Z2226⟩,⟨(R u57 Z2948 57),Z6062,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z731 u31 31),(R Z4104 u79 79),Z7065,(R Z731 u31 31)⟩,⟨Z1533,(R Z4793 u78 78),Z7695,Z1533⟩,⟨(R u48 Z2406 48),Z5332,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u64 Z3216 64),Z6372,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3547,Z6757,(R u68 Z170 68)⟩,⟨(R u117 Z1069 117),Z4260,Z7225,(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),(R Z4938 u79 79),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2660,Z5540,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z389 1),Z3778,Z6865,(R u1 Z389 1)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z4490,Z7388,(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u48 Z2032 48),Z5071,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u117 Z2789 117),Z5809,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z615,(R Z3992 u78 78),Z6971,Z615⟩,⟨Z1398,Z4728,Z7524,Z1398⟩,⟨(R u48 Z2261 48),Z5219,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u121 Z3027 121),Z6176,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z859,Z4130,(R Z7089 u104 104),Z859⟩,⟨(R u95 (R Z1605 u79 79) 95),(R Z4815 u78 78),(R Z7755 u104 104),(R u95 (R Z1605 u79 79) 95)⟩,⟨Z2438,Z5388,Z2438,Z2438⟩,⟨Z3339,(R Z6470 u104 104),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,Z6561,(R u65 Z28 65)⟩,⟨Z928,Z4170,Z7148,Z928⟩,⟨(R Z1734 u42 42),(R Z4868 u78 78),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u48 Z2467 48),Z5423,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z244,Z3593,Z6785,Z244⟩,⟨Z1116,Z4311,Z7269,Z1116⟩,⟨Z1939,(R Z4977 u79 79),Z1939,Z1939⟩,⟨(R u120 Z2705 120),Z5584,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u106 Z482 106),Z3823,Z6905,(R u106 Z482 106)⟩,⟨Z1302,Z4548,Z7430,Z1302⟩,⟨(R u106 Z2169 106),Z5103,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R u120 Z2907 120) u128 128),Z5872,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z662,(R Z4041 u78 78),Z7009,Z662⟩,⟨Z1447,(R Z4753 u78 78),Z7595,Z1447⟩,⟨Z2334,Z5277,Z2334,Z2334⟩,⟨Z3098,Z6273,Z3098,Z3098⟩⟩⟩,⟨⟨⟨Z88,Z3464,Z6719,Z88⟩,⟨(R u4 Z980 4),Z4196,Z7180,(R u4 Z980 4)⟩,⟨Z1797,(R Z4897 u78 78),Z1797,Z1797⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5473,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z302,Z3672,Z6811,Z302⟩,⟨(R Z1151 u31 31),Z4366,Z7300,(R Z1151 u31 31)⟩,⟨(R Z1974 u104 104),(R Z5023 u79 79),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2740 117),Z5693,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z546,Z3878,Z6925,Z546⟩,⟨(R Z1338 u122 122),Z4640,Z7464,(R Z1338 u122 122)⟩,⟨Z2212,Z5140,Z2212,Z2212⟩,⟨(R u57 Z2929 57),Z6002,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z707,(R Z4065 u79 79),Z7046,Z707⟩,⟨Z1507,(R Z4775 u78 78),(R Z7667 u104 104),Z1507⟩,⟨(R u48 Z2364 48),Z5312,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u64 Z3170 64),Z6330,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3527,Z6741,(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),Z4244,Z7199,(R u68 Z1016 68)⟩,⟨(R u4 Z1833 4),(R Z4922 u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,Z5521,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z347 4),Z3730,Z6836,(R u4 Z347 4)⟩,⟨(R (R Z1204 u32 32) u56 56),Z4412,Z7343,(R (R Z1204 u32 32) u56 56)⟩,⟨Z2016,(R Z5055 u79 79),Z2016,Z2016⟩,⟨(R u53 Z2761 53),Z5740,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z3976 u78 78) u79 79),Z6946,(R u68 Z586 68)⟩,⟨Z1377,Z4692,Z7491,Z1377⟩,⟨Z2233,Z5192,Z2233,Z2233⟩,⟨(R u57 Z2955 57),Z6106,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u48 Z762 48),(R Z4115 u79 79),Z7071,(R u48 Z762 48)⟩,⟨(R u96 Z1541 96),(R Z4798 u78 78),(R Z7718 u104 104),(R u96 Z1541 96)⟩,⟨(R u48 Z2410 48),Z5339,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R Z3258 u128 128),Z6406,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3563,Z6761,(R u68 Z174 68)⟩,⟨Z1087,Z4272,Z7234,Z1087⟩,⟨(R u117 Z1900 117),(R Z4950 u79 79),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2665,Z5554,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z418 65),Z3784,(R Z6871 u104 104),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z4502,Z7400,(R u57 Z1242 57)⟩,⟨Z2083,Z5076,Z2083,Z2083⟩,⟨(R u53 Z2819 53),Z5823,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z645,(R Z4001 u78 78),(R Z6976 u104 104),Z645⟩,⟨(R Z1420 u32 32),(R (R Z4733 u78 78) u79 79),Z7561,(R Z1420 u32 32)⟩,⟨(R u106 Z2272 106),Z5226,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3037 121),Z6194,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z879,Z4136,Z7107,Z879⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z4821 u78 78),Z7763,(R u96 (R u95 Z1637 95) 96)⟩,⟨(R Z2448 u112 112),Z5394,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3353,(R Z6510 u104 104),Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38329 ok38329)
