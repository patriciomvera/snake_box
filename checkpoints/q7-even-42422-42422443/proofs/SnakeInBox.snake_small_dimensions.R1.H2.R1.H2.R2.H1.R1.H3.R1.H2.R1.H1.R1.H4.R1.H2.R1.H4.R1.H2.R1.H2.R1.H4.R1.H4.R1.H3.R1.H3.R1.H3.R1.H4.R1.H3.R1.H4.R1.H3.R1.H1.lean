import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s38413 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211559) (lf 8191201123528620867598) (lf 155653)) (node (lf 3825606697) (lf 102262098051079) (lf 8191345268403510935620) (lf 3825606697)) (node (lf 7047094345) (lf 837765195719196718) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394310) (lf 1022435872601735188) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1006739467) (lf 3490135) (lf 8191093041535610290198) (lf 1006739467)) (node (lf 11879702671) (lf 125353251962980) (lf 11879702671) (lf 11879702671)) (node (lf 14966907023) (lf 9298276004821570879540) (lf 14966907023) (lf 14966907023)) (node (lf 7315693645) (lf 1022438072698765348) (lf 7315693645) (lf 7315693645))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 972878684917268536) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 95665028186140) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 1135009369001164858) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566517) (lf 6789041407241773760524) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214780943) (lf 1144008871808172037) (lf 6936768496512700645414) (lf 2214780943)) (node (lf 16980091067) (lf 7896017206044386557996) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 9372063007504822370404) (lf 16980353243) (lf 16980353243)) (node (lf 8389566525) (lf 8560081960708442816524) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 1204363) (lf 3260721) (lf 828747003764080660) (lf 1204363)) (node (lf 3959791659) (lf 1026932871938015237) (lf 3959791659) (lf 3959791659)) (node (lf 1679563) (lf 1026916380069101614) (lf 1679563) (lf 1679563)) (node (lf 66528037642313) (lf 1022439171270885398) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000833945388945089052676) (lf 3391845) (lf 8560081966206000955414) (lf 81000833945388945089052676)) (node (lf 11216124826914660876304) (lf 1117019160351539302) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1712329) (lf 9298122883533751631926) (lf 1712329) (lf 1712329)) (node (lf 8523735143) (lf 1022424879364341808) (lf 8523735143) (lf 8523735143))) (node (node (lf 118209782145171) (lf 98964972404764) (lf 990910675612827736) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 981884780365135900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 1026932872743518284) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 5903633720499123699724) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476967587) (lf 1135002772669693998) (lf 8560280133385698639910) (lf 11476967587)) (node (lf 1548473) (lf 837764096207568940) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 1022399588180606988) (lf 14967070935) (lf 14967070935)) (node (lf 8523817073) (lf 8560172032700990390284) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 188423) (lf 3359035) (lf 6936768486617095995412) (lf 188423)) (node (lf 90673421184014633310388236) (lf 117655261069317) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 51132458639373) (lf 7527109350565335220276) (lf 51132458639373) (lf 51132458639373)) (node (lf 893027) (lf 124808529657936) (lf 893027) (lf 893027))) (node (node (lf 1187857) (lf 3391851) (lf 8560181045397803286550) (lf 1187857)) (node (lf 12550840499) (lf 139646903238768) (lf 12550840499) (lf 12550840499)) (node (lf 14832836819) (lf 1116992771199991862) (lf 14832836819) (lf 14832836819)) (node (lf 111225344864161882050265136) (lf 891816086956720188) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5973155865) (lf 8926396444) (lf 6789194540624220913696) (lf 5973155865)) (node (lf 12416622761) (lf 1135019264605519900) (lf 12416622761) (lf 12416622761)) (node (lf 1777865) (lf 1026938370301657174) (lf 1777865) (lf 1777865)) (node (lf 16577650871) (lf 936833394284298252) (lf 16577650871) (lf 16577650871))) (node (node (lf 125905692598437) (lf 1135006071070359604) (lf 8560181059691454447664) (lf 125905692598437)) (node (lf 8338874188302428700867) (lf 9371909854331165917228) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122060287901856) (lf 1022439170599796748) (lf 122060287901856) (lf 122060287901856)) (node (lf 3326217) (lf 7969669057857863204878) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187975) (lf 3211591) (lf 882790199426842646) (lf 1187975)) (node (lf 8707709976289488486564) (lf 119855693824090) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117504253868195217548) (lf 9371909858729212428340) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958115) (lf 1022424878290599968) (lf 1958115) (lf 1958115))) (node (node (lf 11879456909) (lf 3449251) (lf 990879889287249952) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 810742494416699420) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098999269854691524) (lf 9150548933142830039098) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007219) (lf 1022431477910601798) (lf 2007219) (lf 2007219))) (node (node (lf 119859250946194) (lf 918828887084204037) (lf 7674728328156437577760) (lf 119859250946194)) (node (lf 12550758555) (lf 1135032458745249820) (lf 12550758555) (lf 12550758555)) (node (lf 122610245066907) (lf 9150621008329054142554) (lf 122610245066907) (lf 122610245066907)) (node (lf 1121531563521933528) (lf 6493992581253686394892) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88859811120682653817520134) (lf 1135007169977434117) (lf 8560226100085774745656) (lf 88859811120682653817520134)) (node (lf 12027664485213765386246) (lf 1144008871808729132) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 130307766132933) (lf 1022435872199081998) (lf 130307766132933) (lf 130307766132933)) (node (lf 3473693) (lf 6936696425724523053070) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 8191345238716696985614) (lf 155659)) (node (lf 11879653543) (lf 1116994971229945914) (lf 8560280156475442823248) (lf 11879653543)) (node (lf 14564270279) (lf 7896125293534955274286) (lf 14564270279) (lf 14564270279)) (node (lf 1908841) (lf 1022405086409916438) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3277145) (lf 7231871356900223533078) (lf 13624254603)) (node (lf 16040452239) (lf 1117018060839911524) (lf 16040452239) (lf 16040452239)) (node (lf 999913480043151502) (lf 8486340043499488362550) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7315497005) (lf 846767996055027750) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182836929063844724740) (lf 95666571689989) (lf 936852086921494588) (lf 10182836929063844724740)) (node (lf 11437512780695877238806) (lf 819754091852234780) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881991) (lf 9372080998813587701818) (lf 122610110881991) (lf 122610110881991)) (node (lf 2040053) (lf 8559928838321111941132) (lf 2040053) (lf 2040053))) (node (node (lf 157236471267350) (lf 918829986595848197) (lf 7305739406784581795878) (lf 157236471267350)) (node (lf 16980091061) (lf 9150395803058917769260) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 1144040757645934694) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703804) (lf 7969822179145682452492) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1597587) (lf 3473717) (lf 990876590349713428) (lf 1597587)) (node (lf 11745468587) (lf 112157702848519) (lf 11745468587) (lf 11745468587)) (node (lf 1663171) (lf 9371981913024715604014) (lf 1663171) (lf 1663171)) (node (lf 128108608659657) (lf 137999447965728) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 112711552835723) (lf 3539301) (lf 7969822184643240591382) (lf 112711552835723)) (node (lf 11879686313) (lf 1135033558861054054) (lf 11879686313) (lf 11879686313)) (node (lf 1728595) (lf 9150566945342316298294) (lf 1728595) (lf 1728595)) (node (lf 1958119) (lf 1022439173015715888) (lf 1958119) (lf 1958119))) (node (node (lf 963870386017198214) (lf 102258473926661) (lf 1044956070164627548) (lf 963870386017198214)) (node (lf 11511308765289750364184) (lf 1135007169977434140) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1549287205854838808) (lf 9150621000632472748108) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 7986798679) (lf 7231799293808627335180) (lf 7986798679) (lf 7986798679))) (node (node (lf 1351717) (lf 837768490630152197) (lf 7674674293757002055728) (lf 1351717)) (node (lf 1515681) (lf 7896125292435443646508) (lf 1515681) (lf 1515681)) (node (lf 14967087265) (lf 1022407284762116108) (lf 14967087265) (lf 14967087265)) (node (lf 3162371) (lf 8117540246923703418892) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1237127) (lf 3506491) (lf 8560117993903508357140) (lf 1237127)) (node (lf 97318390292621) (lf 1117010363385823237) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 9297996781644673400884) (lf 114912724082885) (lf 114912724082885)) (node (lf 909411) (lf 124809334964316) (lf 909411) (lf 909411))) (node (node (lf 5435957263) (lf 3539307) (lf 8117540252421261557782) (lf 5435957263)) (node (lf 12282388627) (lf 1135043454465704056) (lf 12282388627) (lf 12282388627)) (node (lf 14832787605) (lf 9372062982216054931510) (lf 14832787605) (lf 14832787605)) (node (lf 958515) (lf 1022435875286089788) (lf 958515) (lf 958515))) (node (node (lf 14563877015) (lf 136348368306204) (lf 8191147090228696973344) (lf 14563877015)) (node (lf 16711622825) (lf 117655261069340) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 9298194958719975735382) (lf 16711884953) (lf 16711884953)) (node (lf 8121131097) (lf 1044919785341386764) (lf 8121131097) (lf 8121131097))) (node (node (lf 8412490009117514285188) (lf 837769595174993974) (lf 8560262124484747264048) (lf 8412490009117514285188)) (node (lf 11953832472922519257092) (lf 9298140892434703007788) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 811075) (lf 124804905680910) (lf 811075) (lf 811075)) (node (lf 3260685) (lf 720660612304338958) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1187973) (lf 3375437) (lf 990876590483931158) (lf 1187973)) (node (lf 8707709976289488437388) (lf 1117012563415990362) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 9371927873127721943092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859787) (lf 1022438072430329888) (lf 1859787) (lf 1859787))) (node (node (lf 14027202705) (lf 3391869) (lf 990882088310505508) (lf 14027202705)) (node (lf 103916265447589) (lf 1026915279751708700) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269451923604) (lf 981886980865081402) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023603) (lf 1044959921408114758) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477269) (lf 1026915279751708677) (lf 8117540257918819696672) (lf 33537319477269)) (node (lf 33539064504349) (lf 1135033558256893980) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029609626) (lf 1135026961187209306) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1121531562716496056) (lf 7969732107153134878732) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 8486285992611741450374) (lf 1144014369970962486) (lf 8560280143281303289912) (lf 8486285992611741450374)) (node (lf 14430052551) (lf 6862999539014284247086) (lf 14430052551) (lf 14430052551)) (node (lf 130307497435301) (lf 1022399588717477908) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490079) (lf 8560009904213916385294) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548883) (lf 3457325) (lf 5903633724897170210836) (lf 548883)) (node (lf 12416524453) (lf 1144016568389681157) (lf 8560289170271767347292) (lf 12416524453)) (node (lf 15638012101) (lf 963865985285799982) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498665) (lf 1022418280549646358) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476885643) (lf 3391835) (lf 8117315072439892623382) (lf 11476885643)) (node (lf 62125695688749) (lf 1135032459349426276) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071978770662473870) (lf 9371783759039157452854) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16980484301) (lf 1022431475763118118) (lf 16980484301) (lf 16980484301))) (node (node (lf 12147957909) (lf 138547525812229) (lf 1044938477978583100) (lf 12147957909)) (node (lf 101717107859607) (lf 1026919677798285340) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 9150548943038434689100) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 6493920523659648335884) (lf 16980549813) (lf 16980549813))) (node (node (lf 1318945) (lf 1035923580867362862) (lf 8560118003799113007142) (lf 1318945)) (node (lf 1532087) (lf 8043600165833586163756) (lf 1532087) (lf 1532087)) (node (lf 8523604059) (lf 1135043453861691504) (lf 8523604059) (lf 8523604059)) (node (lf 2089087) (lf 7674692288364302270476) (lf 2089087) (lf 2089087)))) (node (node (node (lf 172037) (lf 3424567) (lf 6493974571253223391252) (lf 172037)) (node (lf 12550758563) (lf 1135019265209892940) (lf 12550758563) (lf 12550758563)) (node (lf 14698504331) (lf 9298276001523035996206) (lf 14698504331) (lf 14698504331)) (node (lf 136904835899561) (lf 138000521707568) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918828891447050372) (lf 3457383) (lf 7674692293861860409366) (lf 918828891447050372)) (node (lf 3691421747) (lf 1144040758250029158) (lf 3691421747) (lf 3691421747)) (node (lf 1761491) (lf 1026920778115612726) (lf 1761491) (lf 1761491)) (node (lf 1958063) (lf 1022424879901212728) (lf 1958063) (lf 1958063))) (node (node (lf 2214797335) (lf 117656804573212) (lf 6936714450018637217824) (lf 2214797335)) (node (lf 12416639157) (lf 102262098051100) (lf 12416639157) (lf 12416639157)) (node (lf 1777879) (lf 1144026463994773580) (lf 1777879) (lf 1777879)) (node (lf 16712130791) (lf 8117243009348296425484) (lf 16712130791) (lf 16712130791))) (node (node (lf 88255274414891845003001860) (lf 1026919677798285317) (lf 7674692308155511570480) (lf 88255274414891845003001860)) (node (lf 12685025441) (lf 918828889500385324) (lf 12685025441) (lf 12685025441)) (node (lf 14832836817) (lf 1022418279878557708) (lf 14832836817) (lf 14832836817)) (node (lf 3449251) (lf 693635716005134350) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598021) (lf 3547567) (lf 8560136008302017871892) (lf 598021)) (node (lf 97318390243469) (lf 1135024762902249558) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 8412634130898297126964) (lf 121510062301381) (lf 121510062301381)) (node (lf 811051) (lf 138003608715358) (lf 811051) (lf 811051))) (node (node (lf 3288604689) (lf 3359091) (lf 8560289131788860375062) (lf 3288604689)) (node (lf 1482805) (lf 1144050653720461432) (lf 1482805) (lf 1482805)) (node (lf 14832836757) (lf 8412634134196832010298) (lf 14832836757) (lf 14832836757)) (node (lf 811091) (lf 1044938474623098940) (lf 811091) (lf 811091))) (node (node (lf 12416458905) (lf 138547525812252) (lf 7674674284960909033504) (lf 12416458905)) (node (lf 11585104750433446281258) (lf 1035947767908483100) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 52233044189259) (lf 1144031961552912470) (lf 52233044189259) (lf 52233044189259)) (node (lf 8120901689) (lf 6936696424625011425292) (lf 8120901689) (lf 8120901689))) (node (node (lf 1368103) (lf 100063074762757) (lf 8191201146618365050936) (lf 1368103)) (node (lf 15369543875) (lf 9150611975841031946284) (lf 15369543875) (lf 15369543875)) (node (lf 1859779) (lf 1022408384407977998) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 882790198889971726) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1253521) (lf 3211601) (lf 6493974572352735019030) (lf 1253521)) (node (lf 25841409253391) (lf 1144034160575987717) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040730823) (lf 9371972909123995729972) (lf 16040730823) (lf 16040730823)) (node (lf 1663147) (lf 1022413883442593828) (lf 1663147) (lf 1663147))) (node (node (lf 10403094675) (lf 3506557) (lf 999890387076890662) (lf 10403094675)) (node (lf 103915996881045) (lf 1135001672419213340) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775721031) (lf 1026922977138868282) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 1022438076188426328) (lf 1859763) (lf 1859763))) (node (node (lf 51131384602653) (lf 94566926385196) (lf 8560289137286418513952) (lf 51131384602653)) (node (lf 68723570860061) (lf 139646433361948) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605901) (lf 9372081016405773746266) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007707) (lf 7969741114352389636108) (lf 1007707) (lf 1007707))) (node (node (lf 1384489) (lf 981886979388424197) (lf 8117504244514963456060) (lf 1384489)) (node (lf 4899528773) (lf 9371756733043346669614) (lf 4899528773) (lf 4899528773)) (node (lf 9003074083391570215076) (lf 1022408384810631188) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277089) (lf 8117360104038119899150) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 8117243013746342936596) (lf 1335429)) (node (lf 15637881001) (lf 963882476215304197) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 981880383795314734) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 1022425977131155478) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 42333143932939) (lf 3539291) (lf 6936768487716607623190) (lf 42333143932939)) (node (lf 11215841098488869093392) (lf 126451354222597) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1513271052884049936) (lf 9371864823832450269238) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1957999) (lf 1044959919260631078) (lf 1957999) (lf 1957999))) (node (node (lf 5838659603) (lf 94567060045852) (lf 999907979262935110) (lf 5838659603)) (node (lf 100617327796375) (lf 1135006070465789980) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 9150566957436944203852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 8117234002149041668108) (lf 2023543) (lf 2023543))) (node (node (lf 1319065) (lf 1116988373152940037) (lf 8560226090190170095654) (lf 1319065)) (node (lf 2089143) (lf 9371765739143089799212) (lf 2089143) (lf 2089143)) (node (lf 17114587355) (lf 138001326563388) (lf 17114587355) (lf 17114587355)) (node (lf 17114783967) (lf 8560136003903971360780) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1220741) (lf 3227961) (lf 8117288049742616723476) (lf 1220741)) (node (lf 26941055082509) (lf 981902375571374166) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 819754095744565300) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150634525732254580904) (lf 124807187480636) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9961448974183116652550) (lf 3260777) (lf 8117450180428713984022) (lf 9961448974183116652550)) (node (lf 3691405331) (lf 138547391594608) (lf 3691405331) (lf 3691405331)) (node (lf 14698602707) (lf 1035927977370370102) (lf 14698602707) (lf 14698602707)) (node (lf 7584161873) (lf 1022438074040942648) (lf 7584161873) (lf 7584161873))) (node (node (lf 3825410069) (lf 126450682527749) (lf 6789149504627947126816) (lf 3825410069)) (node (lf 12416639129) (lf 963882476215304220) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 981902374027870294) (lf 16711885015) (lf 16711885015)) (node (lf 17114783959) (lf 738675010679635980) (lf 17114783959) (lf 17114783959))) (node (node (lf 99517145063587) (lf 1116991671687872517) (lf 7674728336952530599984) (lf 99517145063587)) (node (lf 13356277955) (lf 8412679162496524402732) (lf 13356277955) (lf 13356277955)) (node (lf 122060556402896) (lf 1022425976460066828) (lf 122060556402896) (lf 122060556402896)) (node (lf 3211529) (lf 6493929531958414721038) (lf 3211529) (lf 3211529)))) (node (node (node (lf 335897) (lf 3260741) (lf 720660612841209878) (lf 335897)) (node (lf 103915460010125) (lf 1026940568519524357) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 8043744285419708792884) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941731) (lf 1022413883174158368) (lf 1941731) (lf 1941731))) (node (node (lf 10805715087) (lf 3506547) (lf 882793498230161440) (lf 10805715087)) (node (lf 33538661720085) (lf 1144052852743716988) (lf 33538661720085) (lf 33538661720085)) (node (lf 16443482309) (lf 9298077849736501100602) (lf 16443482309) (lf 16443482309)) (node (lf 2023669) (lf 1022435875822960708) (lf 2023669) (lf 2023669))) (node (node (lf 120409073868947) (lf 783720902088310828) (lf 7674692299359418548256) (lf 120409073868947)) (node (lf 1414197357163462698) (lf 1144034160575987740) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 12765696388745191374922) (lf 1026940569324912730) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 136905775456441) (lf 7969714092754625363980) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 56628003266595) (lf 1116992771199516677) (lf 7969885253729721565240) (lf 56628003266595)) (node (lf 8412634141899923931268) (lf 9298194935630231552044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280644) (lf 1022420479036063758) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326229) (lf 999883789201817614) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646745) (lf 3342673) (lf 8117288050842128351254) (lf 1646745)) (node (lf 11142328842871013425166) (lf 1035953265466703877) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16040730767) (lf 9371981916323250487348) (lf 16040730767) (lf 16040730767)) (node (lf 8389533805) (lf 1022424878559035428) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013723795) (lf 3408255) (lf 990888685380272176) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 837765192095219740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641470535) (lf 9150620990736868098106) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389599349) (lf 1044959923018727518) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384569869) (lf 1116987274648551468) (lf 6936804524210208047140) (lf 51131384569869)) (node (lf 68723570745373) (lf 7527055302971760164908) (lf 68723570745373) (lf 68723570745373)) (node (lf 1810651) (lf 1117018059967430756) (lf 1810651) (lf 1810651)) (node (lf 2056411) (lf 7231916387398939181068) (lf 2056411) (lf 2056411))) (node (node (lf 7046766631) (lf 1035930177802911802) (lf 8560280145480326545468) (lf 7046766631)) (node (lf 5436416069) (lf 9297978763947629002798) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798886) (lf 1022420479438716948) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260709) (lf 7674674275065304383502) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 7969930266636251168782) (lf 286725)) (node (lf 7046832169) (lf 102263641997370) (lf 8560226107782356140102) (lf 7046832169)) (node (lf 7047159881) (lf 9150422825756193669166) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394278) (lf 1022438071625023508) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9597722763) (lf 3178841) (lf 6494001593950499291158) (lf 9597722763)) (node (lf 16040468655) (lf 125351842578439) (lf 16040468655) (lf 16040468655)) (node (lf 16040648847) (lf 9372062981116543303732) (lf 16040648847) (lf 16040648847)) (node (lf 7315693613) (lf 1044959919126413348) (lf 7315693613) (lf 7315693613))) (node (node (lf 1220629) (lf 3211649) (lf 990893083426783288) (lf 1220629)) (node (lf 11437512781245968695334) (lf 1116988373152940060) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 103367511432038389123694614) (lf 1144016568390123578) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852564533) (lf 7305550241306580729868) (lf 7852564533) (lf 7852564533))) (node (node (lf 6375612439) (lf 1144008872278605868) (lf 7674638259462424887334) (lf 6375612439)) (node (lf 103916399665325) (lf 8043591158634331406380) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810637) (lf 9372081021903331885156) (lf 1810637) (lf 1810637)) (node (lf 8389369917) (lf 6936804511016068513804) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1335435) (lf 3309873) (lf 846761402273595412) (lf 1335435)) (node (lf 3959808043) (lf 1035940071326973957) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 9371972905825460846638) (lf 13758980291) (lf 13758980291)) (node (lf 108807751456828358694338600) (lf 1130525562327777302) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 6936804516513626652694) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 1117019159478976519) (lf 11879702701) (lf 11879702701)) (node (lf 1712273) (lf 9371909859828724056118) (lf 1712273) (lf 1712273)) (node (lf 7449927727) (lf 1022431476434206768) (lf 7449927727) (lf 7449927727))) (node (node (lf 819738705199775878) (lf 98959536390151) (lf 999917874867585112) (lf 819738705199775878)) (node (lf 1515577) (lf 1035927976698888220) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 9150611993433217990732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800679) (lf 6124994649384040972300) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013838499) (lf 1144009971319816197) (lf 8560289140584953397286) (lf 12013838499)) (node (lf 1548465) (lf 9150422824656682041388) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 124804905664524) (lf 17114587355) (lf 17114587355)) (node (lf 8389599345) (lf 8117504218126684389388) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 319495) (lf 3391803) (lf 7674638249566820237332) (lf 319495)) (node (lf 90673421238059478307651596) (lf 117656670568534) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947140) (lf 8486340042399976734772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007725) (lf 138002669191248) (lf 1007725) (lf 1007725))) (node (node (lf 1140973581) (lf 3441003) (lf 8117504223624242528278) (lf 1140973581)) (node (lf 12148170915) (lf 139646433361927) (lf 12148170915) (lf 12148170915)) (node (lf 14564352197) (lf 1135007169977909302) (lf 14564352197) (lf 14564352197)) (node (lf 974965) (lf 936852083230507068) (lf 974965) (lf 974965))) (node (node (lf 10268893333) (lf 7516422151) (lf 6936768493214165762080) (lf 10268893333)) (node (lf 12416622745) (lf 1144026463994478620) (lf 12416622745) (lf 12416622745)) (node (lf 2040025) (lf 9150611998930776129622) (lf 2040025) (lf 2040025)) (node (lf 9372063017957162926262) (lf 972862191303327756) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 125906229469349) (lf 1144013269854748677) (lf 8117504237917893689392) (lf 125906229469349)) (node (lf 1613893) (lf 8412697176895033917484) (lf 1613893) (lf 1613893)) (node (lf 120960776274080) (lf 1044959917515800588) (lf 120960776274080) (lf 120960776274080)) (node (lf 3178765) (lf 8117243010447808053262) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253511) (lf 3260743) (lf 891797398681600022) (lf 1253511)) (node (lf 8707655931444491223180) (lf 119855828041818) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707800064226900869260) (lf 981883682330198068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056431) (lf 1022425977802244128) (lf 2056431) (lf 2056431))) (node (node (lf 14026940557) (lf 3187075) (lf 999887088542007328) (lf 14026940557)) (node (lf 101716973740197) (lf 819749693805658140) (lf 101716973740197) (lf 101716973740197)) (node (lf 990910679371776148) (lf 9298122885732774887482) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2056439) (lf 1022435875957178438) (lf 2056439) (lf 2056439))) (node (node (lf 119859250946186) (lf 918828887084204039) (lf 8117450185926272122912) (lf 119859250946186)) (node (lf 9224218816401005428890) (lf 1144039658134208540) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245001371) (lf 9298194960918998990938) (lf 122610245001371) (lf 122610245001371)) (node (lf 1121531563521933496) (lf 6936714439023520940044) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 127005875298467) (lf 1135007170581987382) (lf 8117540271112959230008) (lf 127005875298467)) (node (lf 12027736542807803314182) (lf 9298276000423524368428) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307766132901) (lf 1022438071222370318) (lf 130307766132901) (lf 130307766132901)) (node (lf 3490077) (lf 7674566188674247294990) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286731) (lf 3375405) (lf 8560280120191559106574) (lf 286731)) (node (lf 12416524455) (lf 1135009369000722437) (lf 8560289163674697580624) (lf 12416524455)) (node (lf 15638012103) (lf 918829989012013102) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243941) (lf 1022407285433204758) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403045515) (lf 3293529) (lf 7305658333195195957270) (lf 10403045515)) (node (lf 8781442908838841073806) (lf 1117018059967332359) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074081079438) (lf 837769593765707830) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16980484325) (lf 1022420480646676518) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182836931263069331460) (lf 98965106622469) (lf 972880883940524092) (lf 10182836931263069331460)) (node (lf 101717107957911) (lf 837768490630152220) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653084887) (lf 8412679180088710447180) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712114357) (lf 693635715870916620) (lf 16712114357) (lf 16712114357))) (node (node (lf 157236471267342) (lf 918829990421299246) (lf 7674674288259443916838) (lf 157236471267342)) (node (lf 16980091053) (lf 9297969755648862617644) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 9298276032309361573990) (lf 1826911) (lf 1826911)) (node (lf 1139548161054572732) (lf 8117396131735627300876) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1597603) (lf 3522869) (lf 999883789604470804) (lf 1597603)) (node (lf 11611234467) (lf 1117004865827602437) (lf 11611234467) (lf 11611234467)) (node (lf 1794251) (lf 1116988373153480750) (lf 1794251) (lf 1794251)) (node (lf 136904835915977) (lf 124805576867876) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552868493) (lf 3359079) (lf 8117396137233185439766) (lf 112711552868493)) (node (lf 11879686289) (lf 1135033558995271782) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 9298140897932261146678) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 1044959919931719728) (lf 16040911023) (lf 16040911023))) (node (node (lf 963870385950048390) (lf 102263507337244) (lf 1044957169676255326) (lf 963870385950048390)) (node (lf 94300641405253634983526424) (lf 1144014369366392860) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1549304248486510616) (lf 9371981929517390020684) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 7986798647) (lf 7305586270103599759372) (lf 7986798647) (lf 7986798647))) (node (node (lf 55528894341157) (lf 918833285130780677) (lf 8117396151526836600880) (lf 55528894341157)) (node (lf 1450145) (lf 8043699245025388494892) (lf 1450145) (lf 1450145)) (node (lf 14967054545) (lf 1022408384273760268) (lf 14967054545) (lf 14967054545)) (node (lf 3195139) (lf 8560262104693537964044) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1368199) (lf 3522875) (lf 7674692292762348781588) (lf 1368199)) (node (lf 95119232770189) (lf 1117010364392734806) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 9371783757939645825076) (lf 114912724082829) (lf 114912724082829)) (node (lf 909387) (lf 138003474497628) (lf 909387) (lf 909387))) (node (node (lf 2214731789) (lf 3285391) (lf 8191327228716233981974) (lf 2214731789)) (node (lf 12550824099) (lf 1135043453861691399) (lf 12550824099) (lf 12550824099)) (node (lf 14161584277) (lf 9372080996614564446262) (lf 14161584277) (lf 14161584277)) (node (lf 974947) (lf 990895278759051324) (lf 974947) (lf 974947))) (node (node (lf 10805780629) (lf 136347495137287) (lf 8560081971703559094304) (lf 10805780629)) (node (lf 16711622809) (lf 1117010363385823260) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 9371981935014948159574) (lf 16711885001) (lf 16711885001)) (node (lf 8121131065) (lf 6125039685380314759180) (lf 8121131065) (lf 8121131065))) (node (node (lf 8412526037914533249156) (lf 918834384642424837) (lf 8560289146082511536176) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 9371927868729675431980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811043) (lf 137999045214222) (lf 811043) (lf 811043)) (node (lf 3162383) (lf 792718206342397966) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253509) (lf 3440973) (lf 999883789738688534) (lf 1253509)) (node (lf 1433647) (lf 1135026961187028997) (lf 1433647) (lf 1433647)) (node (lf 14966989003) (lf 8486529193584326639668) (lf 14966989003) (lf 14966989003)) (node (lf 1859755) (lf 1022439171941974048) (lf 1859755) (lf 1859755))) (node (node (lf 1204243) (lf 3416479) (lf 999889287565262884) (lf 1204243)) (node (lf 103916265447573) (lf 1035922479140667420) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269854576788) (lf 9150566947541339553850) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2056419) (lf 1022435876628267088) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521685) (lf 1026915281966759980) (lf 8191327234213792120864) (lf 51129505521685)) (node (lf 68723570860085) (lf 1144040757645852700) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224362949183415074970) (lf 1144034160576168026) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1121530463204868280) (lf 8117306059743079727116) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8486322021408760414342) (lf 918836583665713157) (lf 8560289150480558047288) (lf 8486322021408760414342)) (node (lf 15503909063) (lf 810743597954924590) (lf 15503909063) (lf 15503909063)) (node (lf 9003074085041039229124) (lf 124804905730068) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522847) (lf 8117306060842591354894) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522861) (lf 6789077440436839301140) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 1144016568860000314) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 9150548926545760272430) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642343) (lf 846759199962005526) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624369291) (lf 3440987) (lf 8191102048734865047574) (lf 13624369291)) (node (lf 62125695688745) (lf 1144039658134208517) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712209) (lf 7896125297933001785398) (lf 1712209) (lf 1712209)) (node (lf 16980484269) (lf 1022435873809694758) (lf 16980484269) (lf 16980484269))) (node (node (lf 810731505810817156) (lf 139647037456389) (lf 990899680496549956) (lf 810731505810817156)) (node (lf 135802102669479) (lf 1035926877187244060) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631447) (lf 9298122895628379537484) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007269) (lf 6789068428839538032652) (lf 2007269) (lf 2007269))) (node (node (lf 2214830105) (lf 95665028186117) (lf 7969840207837843128358) (lf 2214830105)) (node (lf 1532079) (lf 8412535047308448284716) (lf 1532079) (lf 1532079)) (node (lf 8523604055) (lf 1144050653250650224) (lf 8523604055) (lf 8523604055)) (node (lf 8523735135) (lf 7969840193544191967244) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 303109) (lf 3473719) (lf 6789122476433113088020) (lf 303109)) (node (lf 12550758539) (lf 1135019265344110668) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 9372062977818008420398) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 124806919045176) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918828891648401540) (lf 3539303) (lf 7969840199041750106134) (lf 918828891648401540)) (node (lf 3959857203) (lf 136347495825413) (lf 3959857203) (lf 3959857203)) (node (lf 1794259) (lf 9150611981338590085174) (lf 1794259) (lf 1794259)) (node (lf 7584211025) (lf 1022425979412856888) (lf 7584211025) (lf 7584211025))) (node (node (lf 3825410071) (lf 125351036682245) (lf 7305649331493499338784) (lf 3825410071)) (node (lf 101717107974313) (lf 1116994970222805020) (lf 101717107974313) (lf 101717107974313)) (node (lf 16711885015) (lf 9298276018015710412876) (lf 16711885015) (lf 16711885015)) (node (lf 16712130775) (lf 8191029985643268849676) (lf 16712130775) (lf 16712130775))) (node (node (lf 88255274414894044026257412) (lf 98963563118597) (lf 8117414165925346115632) (lf 88255274414894044026257412)) (node (lf 12416589985) (lf 9150503889449974857772) (lf 12416589985) (lf 12416589985)) (node (lf 14832836769) (lf 846753702403866636) (lf 14832836769) (lf 14832836769)) (node (lf 3514795) (lf 6936642382528994508814) (lf 3514795) (lf 3514795)))) (node (node (node (lf 204817) (lf 3178821) (lf 8117450179329202356244) (lf 204817)) (node (lf 130304007577765) (lf 1144031961552699397) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 918833287546896436) (lf 130306155323589) (lf 130306155323589)) (node (lf 614443) (lf 127558583795816) (lf 614443) (lf 614443))) (node (node (lf 5436088337) (lf 3391859) (lf 792721505682587680) (lf 5436088337)) (node (lf 33538930286629) (lf 1144050653250650119) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443449541) (lf 8486421110491804434490) (lf 16443449541) (lf 16443449541)) (node (lf 811059) (lf 1044959920737026108) (lf 811059) (lf 811059))) (node (node (lf 14563942553) (lf 139646432673797) (lf 7969822190140798730272) (lf 14563942553)) (node (lf 1414197357230645298) (lf 119854284357660) (lf 1414197357230645298) (lf 1414197357230645298)) (node (lf 104576584825608357357961290) (lf 9298276023513268551766) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66527500640313) (lf 7231844329804901122060) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 30239724216359) (lf 100064484524086) (lf 8560136028093227171896) (lf 30239724216359)) (node (lf 13758963909) (lf 9298185928430976794668) (lf 13758963909) (lf 13758963909)) (node (lf 1859747) (lf 1022413881966198798) (lf 1859747) (lf 1859747)) (node (lf 3227925) (lf 891797398144729102) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384593) (lf 3244369) (lf 6789122477532624715798) (lf 1384593)) (node (lf 61026049777679) (lf 1144034161046044762) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027382927) (lf 1035926877858742324) (lf 14027382927) (lf 14027382927)) (node (lf 9224444023323630321834) (lf 1022418281489170468) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12013707411) (lf 3539325) (lf 846773497304154160) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 1144008871808172060) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65427317923927) (lf 9150611983537613340730) (lf 65427317923927) (lf 65427317923927)) (node (lf 1728691) (lf 1022439175700070488) (lf 1728691) (lf 1728691))) (node (node (lf 33537050976269) (lf 94565516541959) (lf 6789149506826970382372) (lf 33537050976269)) (node (lf 33538661785629) (lf 1135043453861691420) (lf 33538661785629) (lf 33538661785629)) (node (lf 51133398229021) (lf 9150621013826612281444) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007675) (lf 8560036924712169029644) (lf 1007675) (lf 1007675))) (node (node (lf 2751782949) (lf 981886982274367546) (lf 8560226102284798001212) (lf 2751782949)) (node (lf 5436416071) (lf 7527091332868290822190) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 1022413882368851988) (lf 1892455) (lf 1892455)) (node (lf 3326241) (lf 8191147080333092323342) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 720660612706992148) (lf 1138823)) (node (lf 8560118009301034123428) (lf 963882479503720524) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107537483) (lf 9150566940944269787182) (lf 6107537483) (lf 6107537483)) (node (lf 66527500754985) (lf 1022431474689376278) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 42333143965709) (lf 3318163) (lf 7674638250666331865110) (lf 42333143965709)) (node (lf 91882494582086001678942224) (lf 126452763590758) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396716465226405969936) (lf 8412679167994082541622) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584211047) (lf 1022418282294476848) (lf 7584211047) (lf 7584211047))) (node (node (lf 5838921751) (lf 95666437472284) (lf 990906277566316624) (lf 5838921751)) (node (lf 12282290327) (lf 1144013269854748700) (lf 12282290327) (lf 12282290327)) (node (lf 8191327264458147414166) (lf 9298140910026889052236) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523817079) (lf 8191020978444014092300) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319057) (lf 1116988374025961518) (lf 8191327237512327004198) (lf 1319057)) (node (lf 2089135) (lf 8043618180232095678508) (lf 2089135) (lf 2089135)) (node (lf 1827031) (lf 1022395190134030348) (lf 1827031) (lf 1827031)) (node (lf 1148555360443678942) (lf 7969876222341210996748) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1351813) (lf 3277113) (lf 8191075026037589147668) (lf 1351813)) (node (lf 33538393350157) (lf 1026938369496236037) (lf 33538393350157) (lf 33538393350157)) (node (lf 51132727140421) (lf 9150404814656219037748) (lf 51132727140421) (lf 51132727140421)) (node (lf 1117020816129196200) (lf 138001327013948) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11745239183) (lf 3309929) (lf 8191237156723686408214) (lf 11745239183)) (node (lf 3959840803) (lf 138546787516423) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 9150620988537844842550) (lf 14430134419) (lf 14430134419)) (node (lf 7584161841) (lf 1044959920468590648) (lf 7584161841) (lf 7584161841))) (node (node (lf 5972893717) (lf 126450682527751) (lf 6936723457217891975200) (lf 5972893717)) (node (lf 16711622839) (lf 1035940071326973980) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 9150566962934502342742) (lf 14564384921) (lf 14564384921)) (node (lf 17114783927) (lf 792718206208180236) (lf 17114783927) (lf 17114783927))) (node (node (lf 99517413499043) (lf 1116991672560844852) (lf 8117450194722365145136) (lf 99517413499043)) (node (lf 14161584323) (lf 963864885774172204) (lf 14161584323) (lf 14161584323)) (node (lf 999920078052524192) (lf 1022431474018287628) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3227913) (lf 6789077437138304417806) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598041) (lf 3293509) (lf 792718206879268886) (lf 598041)) (node (lf 130303739076749) (lf 1026940570734198874) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 963869283820683316) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056429) (lf 1022418281220735008) (lf 2056429) (lf 2056429))) (node (node (lf 11879456911) (lf 3539315) (lf 891800697484918816) (lf 11879456911)) (node (lf 93091568025198314593337380) (lf 1144052852273938439) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832672917) (lf 9371864826031473524794) (lf 14832672917) (lf 14832672917)) (node (lf 2056437) (lf 1022438074846249028) (lf 2056437) (lf 2056437))) (node (node (lf 120409073868939) (lf 810742499852582956) (lf 8117414157129253093408) (lf 120409073868939)) (node (lf 12685107371) (lf 1035953265466703900) (lf 12685107371) (lf 12685107371)) (node (lf 12765696389844703002698) (lf 9150612001129799385178) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 136905641238745) (lf 8117288045344570212364) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 56628540203047) (lf 1116992772072472630) (lf 8191246182614638837816) (lf 56628540203047)) (node (lf 1630279) (lf 9371981911925203976236) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 1022424877082640398) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 1044919785475604494) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646761) (lf 3408215) (lf 8191075027137100775446) (lf 1646761)) (node (lf 11142328842320922066958) (lf 1035953267547095140) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14966939847) (lf 1116991671688364084) (lf 14966939847) (lf 14966939847)) (node (lf 7584194637) (lf 1022425978070679588) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161207443) (lf 3441023) (lf 999895884635029552) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 918829986595848220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 47834326425623) (lf 9298194943326812946490) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131109) (lf 693632417335984140) (lf 8121131109) (lf 8121131109))) (node (node (lf 10478164998020239958036) (lf 1135001672419213317) (lf 7674692301558441803812) (lf 10478164998020239958036)) (node (lf 11658900734477227950124) (lf 8412499018511429255212) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 14832853197) (lf 1135032458745348196) (lf 14832853197) (lf 14832853197)) (node (lf 2056379) (lf 7674638245168773726220) (lf 2056379) (lf 2056379))) (node (node (lf 3288670245) (lf 1035930177937129530) (lf 8560289152679581302844) (lf 3288670245)) (node (lf 5973286981) (lf 9371765740242601426990) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563297027211302) (lf 1022424877485293588) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309861) (lf 8117396132835138928654) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3260711) (lf 8560226076996030562318) (lf 548869)) (node (lf 7046897705) (lf 1116994970222804997) (lf 8560262142076933308496) (lf 7046897705)) (node (lf 13490512069) (lf 9297996778346138517550) (lf 13490512069) (lf 13490512069)) (node (lf 9076843046387410583718) (lf 1044959918052671508) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403029131) (lf 3211609) (lf 6789149499130388987926) (lf 10403029131)) (node (lf 11745452175) (lf 125353386180708) (lf 11745452175) (lf 11745452175)) (node (lf 16040845455) (lf 9372080995515052818484) (lf 16040845455) (lf 16040845455)) (node (lf 8389501005) (lf 1022413883576811558) (lf 8389501005) (lf 8389501005))) (node (node (lf 83417800140907063963435012) (lf 3244417) (lf 999900282681540664) (lf 83417800140907063963435012)) (node (lf 11437512781245968695318) (lf 1135002771930857500) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122610110882003) (lf 9298276008120105762874) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980582645) (lf 7674485122781442850828) (lf 16980582645) (lf 16980582645))) (node (node (lf 6375612431) (lf 819750798618968110) (lf 8560081975002093977638) (lf 6375612431)) (node (lf 139100906021037) (lf 8412526040109193527340) (lf 139100906021037) (lf 139100906021037)) (node (lf 2072797) (lf 1117019159479058534) (lf 2072797) (lf 2072797)) (node (lf 114852565098911132447113276) (lf 7231952416195958210572) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597579) (lf 3375413) (lf 936833394821169172) (lf 1597579)) (node (lf 3959775267) (lf 112157702848517) (lf 3959775267) (lf 3959775267)) (node (lf 14698520779) (lf 1035923579323858990) (lf 14698520779) (lf 14698520779)) (node (lf 108807751488355205353373736) (lf 1044959918186889238) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81000834017453136196747268) (lf 3457381) (lf 7305739397988488773654) (lf 81000834017453136196747268)) (node (lf 11879702697) (lf 1117019160485757030) (lf 11879702697) (lf 11879702697)) (node (lf 14027432137) (lf 8412697182392592056374) (lf 14027432137) (lf 14027432137)) (node (lf 8523735087) (lf 1022435874480783408) (lf 8523735087) (lf 8523735087))) (node (node (lf 963853893275631750) (lf 98965106622492) (lf 1044953871141371992) (lf 963853893275631750)) (node (lf 66524279136309) (lf 100063074762780) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 9371972922318135263308) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 6493929530858903093260) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476983971) (lf 1144009971790233646) (lf 6936804530807277813808) (lf 11476983971)) (node (lf 1548449) (lf 9297996777246626889772) (lf 1548449) (lf 1548449)) (node (lf 14967087321) (lf 137999045197836) (lf 14967087321) (lf 14967087321)) (node (lf 211114689265784) (lf 8191291194421656813580) (lf 211114689265784) (lf 211114689265784)))) (node (node (node (lf 581639) (lf 3440955) (lf 8560081965106489327636) (lf 581639)) (node (lf 90673421238057828838834188) (lf 117655261069319) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947084) (lf 837768494254080052) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893003) (lf 124809066528856) (lf 893003) (lf 893003))) (node (node (lf 2214731791) (lf 3457387) (lf 8191291199919214952470) (lf 2214731791)) (node (lf 12148170899) (lf 139647037456496) (lf 12148170899) (lf 12148170899)) (node (lf 14564352149) (lf 1144014369366868022) (lf 14564352149) (lf 14564352149)) (node (lf 958563) (lf 1022431477239513148) (lf 958563) (lf 958563))) (node (node (lf 10805780631) (lf 9060614172) (lf 7674638256163890004000) (lf 10805780631)) (node (lf 16711622837) (lf 981902372551442460) (lf 16711622837) (lf 16711622837)) (node (lf 1777817) (lf 1035945569556414550) (lf 1777817) (lf 1777817)) (node (lf 2039929) (lf 990876589812842508) (lf 2039929) (lf 2039929))) (node (node (lf 125906229502117) (lf 1144013270325116980) (lf 8191291214212866113584) (lf 125906229502117)) (node (lf 55530505150531) (lf 981879284283686956) (lf 55530505150531) (lf 55530505150531)) (node (lf 827491) (lf 1022398488803180558) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 8191029986742780477454) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384583) (lf 3293511) (lf 936833394955386902) (lf 1384583)) (node (lf 8707709976289488486540) (lf 1117012562409111557) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 9150566944242804670516) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958091) (lf 1022431475360464928) (lf 1958091) (lf 1958091))) (node (node (lf 11879587985) (lf 3219847) (lf 1044923084815794208) (lf 11879587985)) (node (lf 101716973740181) (lf 837764092583575580) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854691476) (lf 9371909862027747311674) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2023651) (lf 1022438074980466758) (lf 2023651) (lf 2023651))) (node (node (lf 981886983751221386) (lf 963864887317676076) (lf 8117504229121800667168) (lf 981886983751221386)) (node (lf 1548349) (lf 126451354222620) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675210) (lf 9371981937213971415130) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531563521802424) (lf 7231862344203410636812) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 127005875364007) (lf 1135007170716205110) (lf 8191327247407931654200) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 9372062976718496792620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705812644005) (lf 1022439170734014478) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522845) (lf 7969714093854136991758) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548875) (lf 3391789) (lf 8560289127390813863950) (lf 548875)) (node (lf 15637749927) (lf 1135009369605242938) (lf 8560280160873489334360) (lf 15637749927)) (node (lf 14027399365) (lf 9150503890549486485550) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 1022408384944848918) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476787339) (lf 3342681) (lf 7674593214670058078230) (lf 11476787339)) (node (lf 1450033) (lf 1117018060974129252) (lf 1450033) (lf 1450033)) (node (lf 1071978771065159822) (lf 9150422830154240180278) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 15906676941) (lf 1022424878693253158) (lf 15906676941) (lf 15906676941))) (node (node (lf 99516071190675) (lf 100064618266629) (lf 990895282450038844) (lf 99516071190675)) (node (lf 12416639143) (lf 963869282075574300) (lf 12416639143) (lf 12416639143)) (node (lf 122610110881943) (lf 8486466156383682871372) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980549861) (lf 5903624713299868942348) (lf 16980549861) (lf 16980549861))) (node (node (lf 1288081172622131214) (lf 981880385204600878) (lf 7969822193439333613606) (lf 1288081172622131214)) (node (lf 139100905971885) (lf 9371756731943835041836) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451415) (lf 9372063008604333998182) (lf 69825364451415) (lf 69825364451415)) (node (lf 1139548160517701820) (lf 8560117989505461846028) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 1044919785878257684) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 1117004866700378188) (lf 12550774955) (lf 12550774955)) (node (lf 1663115) (lf 1135002771931398190) (lf 1663115) (lf 1663115)) (node (lf 136904835915945) (lf 124805711085606) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 774698310208405636) (lf 3408231) (lf 8191183113528157863958) (lf 774698310208405636)) (node (lf 797232803100295312) (lf 1144040757645852677) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107586627) (lf 9371927874227233570870) (lf 6107586627) (lf 6107586627)) (node (lf 2089199) (lf 846777891659677752) (lf 2089199) (lf 2089199))) (node (node (lf 1253401) (lf 102263641554972) (lf 6493992592248802672672) (lf 1253401)) (node (lf 11511308765289750265880) (lf 1026922976333217820) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12691900403601495359512) (lf 1117004865827897420) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7986667575) (lf 7674521151578461880332) (lf 7986667575) (lf 7986667575))) (node (node (lf 88253503491431971867082756) (lf 981883680853491717) (lf 8560118009296671146032) (lf 88253503491431971867082756)) (node (lf 12685090993) (lf 8412634126500250615852) (lf 12685090993) (lf 12685090993)) (node (lf 14967054497) (lf 792710506875322380) (lf 14967054497) (lf 14967054497)) (node (lf 3260675) (lf 8191345237617185357836) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1630343) (lf 3244349) (lf 8117414150532183326740) (lf 1630343)) (node (lf 103915460059277) (lf 1135024762163740677) (lf 103915460059277) (lf 103915460059277)) (node (lf 112713566560397) (lf 7896125296833490157620) (lf 112713566560397) (lf 112713566560397)) (node (lf 909355) (lf 122056126259294) (lf 909355) (lf 909355))) (node (node (lf 3288473613) (lf 3482023) (lf 8191345243114743496726) (lf 3288473613)) (node (lf 12550824083) (lf 1135043454599921784) (lf 12550824083) (lf 12550824083)) (node (lf 14832836805) (lf 7896125300132025040954) (lf 14832836805) (lf 14832836805)) (node (lf 974931) (lf 1022438074309378108) (lf 974931) (lf 974931))) (node (node (lf 12416393365) (lf 136348502523932) (lf 6936804522011184791584) (lf 12416393365)) (node (lf 9150418326558640242840) (lf 1135024762163740700) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711884953) (lf 1117010363386036310) (lf 16711884953) (lf 16711884953)) (node (lf 8121032793) (lf 6493974566855176880140) (lf 8121032793) (lf 8121032793))) (node (node (lf 8412526040113556504708) (lf 1026920777309929477) (lf 7305757431078695960632) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 8486529189186280128556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876195) (lf 1022405085873045518) (lf 1876195) (lf 1876195)) (node (lf 3244303) (lf 828747003361427470) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384581) (lf 3457357) (lf 1044919786012475414) (lf 1384581)) (node (lf 26941189349415) (lf 1135026961791287386) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027415695) (lf 1026919678603984948) (lf 14027415695) (lf 14027415695)) (node (lf 2056395) (lf 1044959918857977888) (lf 2056395) (lf 2056395))) (node (node (lf 1543675923) (lf 3441021) (lf 828753601236500518) (lf 1543675923)) (node (lf 101716973625493) (lf 94565516541980) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 9298140900131284402234) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 1022438075651555408) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477261) (lf 1035922479140667397) (lf 8191345248612301635616) (lf 33537319477261)) (node (lf 33539064438813) (lf 136347495825436) (lf 33539064438813) (lf 33539064438813)) (node (lf 9224371956382669815962) (lf 9298276025712291807322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1024123) (lf 8191093036038052151308) (lf 1024123) (lf 1024123))) (node (node (lf 8486322024707362447494) (lf 918836587491065914) (lf 7674728343549600366652) (lf 8486322024707362447494)) (node (lf 8486466154191170060422) (lf 9150395804158429397038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229092) (lf 1022405086275698708) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211553) (lf 6789149494732342476814) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 6936651393026784149524) (lf 1138821)) (node (lf 12416589993) (lf 1144016568389681159) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 9298122879135705120814) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243913) (lf 1022420479572934678) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1155085) (lf 3473755) (lf 8560036930209727168534) (lf 1155085)) (node (lf 62125695688721) (lf 1144039658604183652) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843418129) (lf 918834387058524214) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906480301) (lf 1022438072832983078) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 94560953008133) (lf 999906879751307332) (lf 1237015)) (node (lf 135802102669463) (lf 98963563118620) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 9371909871923351961676) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 6936642381429482881036) (lf 16443547829) (lf 16443547829))) (node (node (lf 2214830097) (lf 95666438012974) (lf 8191201136722760400934) (lf 2214830097)) (node (lf 2089147) (lf 819749697698054188) (lf 2089147) (lf 2089147)) (node (lf 14967070935) (lf 1144052852273938544) (lf 14967070935) (lf 14967070935)) (node (lf 14093884496544902529118) (lf 8117414146134136815628) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 565253) (lf 3522871) (lf 6936696429023057936404) (lf 565253)) (node (lf 1417261) (lf 1144026463994478597) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 9372080992216517935150) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129425576) (lf 138001058578488) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1171471) (lf 3178857) (lf 8117414151631694954518) (lf 1171471)) (node (lf 3959873587) (lf 136347495825415) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 9298185933928534933558) (lf 1728707) (lf 1728707)) (node (lf 7584210993) (lf 1022431476971077688) (lf 7584210993) (lf 7584210993))) (node (node (lf 5972893719) (lf 125351036682247) (lf 7969732118148251156512) (lf 5972893719)) (node (lf 136901614297269) (lf 1135009369000722460) (lf 136901614297269) (lf 136901614297269)) (node (lf 14564384921) (lf 9372062994310682837068) (lf 14564384921) (lf 14564384921)) (node (lf 16712130743) (lf 8559964867118130970636) (lf 16712130743) (lf 16712130743))) (node (node (lf 88255274414894044227608580) (lf 98964972896308) (lf 8191201142220318539824) (lf 88255274414894044227608580)) (node (lf 103366442483872) (lf 9371864818334892130348) (lf 103366442483872) (lf 103366442483872)) (node (lf 14832771233) (lf 1022420478901846028) (lf 14832771233) (lf 14832771233)) (node (lf 3383707) (lf 693636815516778510) (lf 3383707) (lf 3383707)))) (node (node (node (lf 335889) (lf 3195205) (lf 8560226080294565445652) (lf 335889)) (node (lf 103915728511117) (lf 1144031962022789206) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 9150503893848021368884) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133264657432618) (lf 1022407286104293408) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436219409) (lf 3424627) (lf 828750302701617184) (lf 5436219409)) (node (lf 33538930286613) (lf 1144050653854679160) (lf 33538930286613) (lf 33538930286613)) (node (lf 14564237461) (lf 918836586081779770) (lf 14564237461) (lf 14564237461)) (node (lf 679987) (lf 1022425980218163268) (lf 679987) (lf 679987))) (node (node (lf 14564139161) (lf 139646903238684) (lf 8117396142730743578656) (lf 14564139161)) (node (lf 1414197357230645290) (lf 1117012562409111580) (lf 1414197357230645290) (lf 1414197357230645290)) (node (lf 12765696389844770185298) (lf 9372062999808240975958) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 113643491687329514818043960) (lf 7305631306099873546252) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 56628003282983) (lf 100063074762759) (lf 7674728341350577111096) (lf 56628003282983)) (node (lf 15369576645) (lf 9371972904725949218860) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 1022418280012775438) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 936833394418515982) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1646737) (lf 3260753) (lf 6936696430122569564182) (lf 1646737)) (node (lf 11142328842871013457958) (lf 1144034160575987719) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 16040845521) (lf 9150620987438333214772) (lf 16040845521) (lf 16040845521)) (node (lf 1941613) (lf 846766896543399972) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3359103) (lf 882802294323183664) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 810743593928343580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775720983) (lf 9298185936127558189114) (lf 52232775720983) (lf 52232775720983)) (node (lf 9224480056518695862450) (lf 1044959922616074328) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129237020685) (lf 1116987273641295877) (lf 6936768495413189017636) (lf 51129237020685)) (node (lf 68723570810925) (lf 1144050653250650140) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605853) (lf 9298194966416557129828) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072827) (lf 6789194529629104635916) (lf 2072827) (lf 2072827))) (node (node (lf 3288670247) (lf 1026922976333217797) (lf 8560262131081817030716) (lf 3288670247)) (node (lf 5973286983) (lf 819750797209681966) (lf 5973286983) (lf 5973286983)) (node (lf 57731273252903) (lf 1022418280415428628) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195173) (lf 8560081961807954444302) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 747682210471264276) (lf 1204359)) (node (lf 1400875) (lf 981896877879017548) (lf 1400875) (lf 1400875)) (node (lf 6107521091) (lf 9298140893534214635566) (lf 6107521091) (lf 6107521091)) (node (lf 66528037642341) (lf 1022435872735952918) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42334217805837) (lf 3514795) (lf 8117360108436166410262) (lf 42334217805837)) (node (lf 11216124826914795126800) (lf 126452897808486) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1712333) (lf 963870383332311094) (lf 1712333) (lf 1712333)) (node (lf 8523751535) (lf 846773493613166640) (lf 8523751535) (lf 8523751535))) (node (node (lf 84023517546404981246148614) (lf 95666571690012) (lf 999913476821074000) (lf 84023517546404981246148614)) (node (lf 16577388695) (lf 837769590141796380) (lf 16577388695) (lf 16577388695)) (node (lf 9076798002144061571222) (lf 9371927886321861476428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 8559955859918876213260) (lf 8121147495) (lf 8121147495))) (node (node (lf 2617548835) (lf 1135002771930857477) (lf 8560262118987189125158) (lf 2617548835)) (node (lf 17114259631) (lf 8412553061706957799468) (lf 17114259631) (lf 17114259631)) (node (lf 17114587351) (lf 1022398488668962828) (lf 17114587351) (lf 17114587351)) (node (lf 8523849849) (lf 8117450174931155845132) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 1613957) (lf 3309881) (lf 8560009907512451268628) (lf 1613957)) (node (lf 33538124849165) (lf 1035945568885194757) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388872717) (lf 9297978767246163886132) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020815994978472) (lf 124807724351556) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 11745222795) (lf 3342697) (lf 8117459187627968741398) (lf 11745222795)) (node (lf 3959840787) (lf 138547525812336) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 9298194941127789690934) (lf 14698569923) (lf 14698569923)) (node (lf 62129454063665) (lf 882808887701962812) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825475609) (lf 126452897726492) (lf 7969741125347505913888) (lf 3825475609)) (node (lf 136901614297257) (lf 112157702848540) (lf 136901614297257) (lf 136901614297257)) (node (lf 136903762043081) (lf 9298140915524447191126) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577781975) (lf 828747003227209740) (lf 16577781975) (lf 16577781975))) (node (node (lf 125906229436579) (lf 1116991672695062580) (lf 8560172052492199690288) (lf 125906229436579)) (node (lf 13624729795) (lf 9150548925446248644652) (lf 13624729795) (lf 13624729795)) (node (lf 122060556402848) (lf 1022435872064864268) (lf 122060556402848) (lf 122060556402848)) (node (lf 3260681) (lf 6936651389728249266190) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598057) (lf 3342661) (lf 828747003898298390) (lf 598057)) (node (lf 130304812884109) (lf 1035947767908483077) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629901) (lf 9150548929844295155764) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941707) (lf 846764697520144416) (lf 1941707) (lf 1941707))) (node (node (lf 14026940559) (lf 3252619) (lf 936836693758705696) (lf 14026940559)) (node (lf 93091568025198314593337364) (lf 1144052852877934716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443482261) (lf 8486466146488078221370) (lf 16443482261) (lf 16443482261)) (node (lf 2007267) (lf 1022439174357893188) (lf 2007267) (lf 2007267))) (node (node (lf 102264984453258) (lf 819749699107340332) (lf 8191201133424225517600) (lf 102264984453258)) (node (lf 12685107355) (lf 125351842578460) (lf 12685107355) (lf 12685107355)) (node (lf 122610379350171) (lf 9371972930014716657754) (lf 122610379350171) (lf 122610379350171)) (node (lf 136905641238713) (lf 8191075021639542636556) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88858040197222780681601030) (lf 1116992771199516679) (lf 8117504242315940200504) (lf 88858040197222780681601030)) (node (lf 56630687899719) (lf 1116987273641852972) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598382910851810972958756) (lf 1022425976594284558) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3277079) (lf 6493974567954688507918) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7379454317793767374980) (lf 3424599) (lf 8560009908611962896406) (lf 7379454317793767374980)) (node (lf 11879702695) (lf 1035953267681312868) (lf 11879702695) (lf 11879702695)) (node (lf 13624729743) (lf 1135006070466281524) (lf 13624729743) (lf 13624729743)) (node (lf 7584194605) (lf 1022431475628900388) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013756563) (lf 3473791) (lf 1044931880908816432) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 1026916379263352860) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641372183) (lf 9371981919621785370682) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131061) (lf 5903597691702104670220) (lf 8121131061) (lf 8121131061))) (node (node (lf 10478164998020239958028) (lf 1135001673023848492) (lf 8191201135623248773156) (lf 10478164998020239958028)) (node (lf 12685107381) (lf 9371729710346070769708) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 1144039658134306916) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 8117360102938608271372) (lf 2072701) (lf 2072701))) (node (node (lf 3825541157) (lf 102262098051077) (lf 7674737355146901635140) (lf 3825541157)) (node (lf 7047028805) (lf 7896044228741662457902) (lf 7047028805) (lf 7047028805)) (node (lf 135805726957799) (lf 1022425976996937748) (lf 135805726957799) (lf 135805726957799)) (node (lf 3326245) (lf 8191183109130111352846) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155655) (lf 3309863) (lf 8191327224318187470862) (lf 155655)) (node (lf 11342766245) (lf 1116994971095728186) (lf 8191345275000580702288) (lf 11342766245)) (node (lf 14027399367) (lf 9371783754641110941742) (lf 14027399367) (lf 14027399367)) (node (lf 9076870067985174806694) (lf 124804905746454) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476770955) (lf 3227993) (lf 6936723451720333836310) (lf 11476770955)) (node (lf 11745419407) (lf 1117018059967332357) (lf 11745419407) (lf 11745419407)) (node (lf 1071978771065159878) (lf 7527109351664846848054) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8389500973) (lf 1022418281623388198) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182728842672787832836) (lf 3309953) (lf 1044936278955327544) (lf 10182728842672787832836)) (node (lf 11437512781245968597014) (lf 1144009971319816220) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 119311441748119) (lf 9372062984415078187066) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114405) (lf 8117206980551277395980) (lf 16712114405) (lf 16712114405))) (node (node (lf 6375530511) (lf 837765197128482862) (lf 6936804525309719674918) (lf 6375530511)) (node (lf 12685058221) (lf 810742498443296812) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 1135033558256975974) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703836) (lf 7674674273965792755724) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1335443) (lf 3424565) (lf 972862191840198676) (lf 1335443)) (node (lf 3959775243) (lf 112159112429644) (lf 3959775243) (lf 3959775243)) (node (lf 13758980235) (lf 9298194936729743179822) (lf 13758980235) (lf 13758980235)) (node (lf 136904835916005) (lf 124805308432416) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000834017453136398098436) (lf 3506533) (lf 7674674279463350894614) (lf 81000834017453136398098436)) (node (lf 11879702673) (lf 1135033558256893957) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 981884781841825846) (lf 14027432081) (lf 14027432081)) (node (lf 17114718439) (lf 1022438073504071728) (lf 17114718439) (lf 17114718439))) (node (node (lf 7896026202252887867526) (lf 100064618266652) (lf 999920073890840668) (lf 7896026202252887867526)) (node (lf 11511025036863824265240) (lf 1116992771199516700) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1549304248486510664) (lf 1035940071998275660) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8523800631) (lf 6789077436038792790028) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013854883) (lf 1144009971924451374) (lf 7305739412282139934768) (lf 12013854883)) (node (lf 1515697) (lf 9371783753541599313964) (lf 1515697) (lf 1515697)) (node (lf 14967087313) (lf 1022405085738827788) (lf 14967087313) (lf 14967087313)) (node (lf 211114689233008) (lf 8560226075896518934540) (lf 211114689233008) (lf 211114689233008)))) (node (node (node (lf 1171591) (lf 3473723) (lf 6936804515414115024916) (lf 1171591)) (node (lf 97318390292645) (lf 117656804786262) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 9150422829054728552500) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 892971) (lf 138003206062168) (lf 892971) (lf 892971))) (node (node (lf 3288473615) (lf 3506539) (lf 8560226081394077073430) (lf 3288473615)) (node (lf 12550856883) (lf 1135043453861691397) (lf 12550856883) (lf 12550856883)) (node (lf 14832787653) (lf 9298276005921082507318) (lf 14832787653) (lf 14832787653)) (node (lf 958547) (lf 972880880249536572) (lf 958547) (lf 958547))) (node (node (lf 12416393367) (lf 136347495137285) (lf 8117360113933724549152) (lf 12416393367)) (node (lf 136901614280873) (lf 1035945568885194780) (lf 136901614280873) (lf 136901614280873)) (node (lf 16711885001) (lf 9150621006130030886998) (lf 16711885001) (lf 16711885001)) (node (lf 8121147449) (lf 999883789067599884) (lf 8121147449) (lf 8121147449))) (node (node (lf 6641602578041397330052) (lf 1144013269854748679) (lf 8560226095687728234544) (lf 6641602578041397330052)) (node (lf 55530505183301) (lf 9150566939844758159404) (lf 55530505183301) (lf 55530505183301)) (node (lf 843875) (lf 1022399588314824718) (lf 843875) (lf 843875)) (node (lf 3244301) (lf 8559964868217642598414) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646727) (lf 3342663) (lf 972862191974416406) (lf 1646727)) (node (lf 8707709974640019669132) (lf 1117012563281772634) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 9298140896832749518900) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958059) (lf 1022435873407041568) (lf 1958059) (lf 1958059))) (node (node (lf 14027071633) (lf 3375485) (lf 846766900234387492) (lf 14027071633)) (node (lf 99517816152213) (lf 918828887084204060) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098997070428668052) (lf 8486484160886587736122) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2023635) (lf 1022439174492110918) (lf 2023635) (lf 2023635))) (node (node (lf 18143888187405) (lf 981879282806915077) (lf 8560226086891635212320) (lf 18143888187405)) (node (lf 33539064504365) (lf 1117019159478976540) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029675162) (lf 1117012562409291866) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9187586568371679461560) (lf 7674584201973245181964) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6715398561535624495238) (lf 1144014369366392837) (lf 8191345261806441168952) (lf 6715398561535624495238)) (node (lf 12027736550504451858438) (lf 9372080991117006307372) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 128108474179749) (lf 1044959917650018318) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408159) (lf 8117288046444081840142) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 286739) (lf 3440941) (lf 693636815919431700) (lf 286739)) (node (lf 11879653541) (lf 1135009369739460666) (lf 8560289168072744091736) (lf 11879653541)) (node (lf 14564270277) (lf 9371864819434403758126) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498697) (lf 1022413882503069718) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13624270987) (lf 3359067) (lf 7969741119849947774998) (lf 13624270987)) (node (lf 26941189365777) (lf 1135032458745249797) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071978771065127054) (lf 9297996782744185028662) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 15906676909) (lf 1022425978204897318) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147925139) (lf 9060614149) (lf 999902481704796220) (lf 12147925139)) (node (lf 12416639127) (lf 981883680853491740) (lf 12416639127) (lf 12416639127)) (node (lf 119311441649815) (lf 963882477960216652) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072821) (lf 6051198665889813790732) (lf 2072821) (lf 2072821))) (node (node (lf 157236471185422) (lf 1026916379263352837) (lf 8191183122324250886182) (lf 157236471185422)) (node (lf 1135011022429913260) (lf 7527091331768779194412) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6376087639) (lf 9372081023002843512934) (lf 6376087639) (lf 6376087639)) (node (lf 9335178535360133824700) (lf 7231970430594467725324) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 106501) (lf 3408183) (lf 6051252713483388846100) (lf 106501)) (node (lf 11611234443) (lf 1135019264605519877) (lf 11611234443) (lf 11611234443)) (node (lf 14698504387) (lf 1144009971320356910) (lf 14698504387) (lf 14698504387)) (node (lf 136904835899593) (lf 124806382174256) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 918813498284261508) (lf 3424615) (lf 8560117995003019984918) (lf 918813498284261508)) (node (lf 1466419) (lf 1144040758115811430) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 8486529194683838267446) (lf 6107586579) (lf 6107586579)) (node (lf 17114718383) (lf 1022420481854636088) (lf 17114718383) (lf 17114718383))) (node (node (lf 1677910037) (lf 112155286536197) (lf 6789140497428692369440) (lf 1677910037)) (node (lf 11511308765289616048152) (lf 1035930175722176540) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1549304248486395928) (lf 1135019264605814860) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 17114800375) (lf 7969669056758351577100) (lf 17114800375) (lf 17114800375))) (node (node (lf 88255274378863047984037892) (lf 981883683739484212) (lf 7231970450385677025328) (lf 88255274378863047984037892)) (node (lf 12685090977) (lf 8486421102795223040044) (lf 12685090977) (lf 12685090977)) (node (lf 14966988961) (lf 1022413881831981068) (lf 14966988961) (lf 14966988961)) (node (lf 3416479) (lf 8560280119092047478796) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335877) (lf 3350935) (lf 8191201126827155750932) (lf 335877)) (node (lf 103915728511141) (lf 1135024762768031830) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849485) (lf 8043699249423435006004) (lf 121509793849485) (lf 121509793849485)) (node (lf 811083) (lf 124809469182046) (lf 811083) (lf 811083))) (node (node (lf 5435957261) (lf 3539313) (lf 8560280124589605617686) (lf 5435957261)) (node (lf 6863008549520194945170) (lf 1144050653250650117) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443482329) (lf 8043699252721969889338) (lf 16443482329) (lf 16443482329)) (node (lf 974899) (lf 999902478013808700) (lf 974899) (lf 974899))) (node (node (lf 14563877013) (lf 138547391594524) (lf 7305739403486046912544) (lf 14563877013)) (node (lf 1531963) (lf 1144031961552699420) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1135024762163953750) (lf 1794139) (lf 1794139)) (node (lf 8121032761) (lf 6789122472035066576908) (lf 8121032761) (lf 8121032761))) (node (node (lf 8412526040113757855876) (lf 1026920779524898870) (lf 7969840217733447778360) (lf 8412526040113757855876)) (node (lf 13758931139) (lf 1026915280557473836) (lf 13758931139) (lf 13758931139)) (node (lf 1892579) (lf 1022407284896333838) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 846761401870942222) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646725) (lf 3490125) (lf 6125039690877872898070) (lf 1646725)) (node (lf 26941189316623) (lf 1135026961925505114) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966988999) (lf 9150611980239078457396) (lf 14966988999) (lf 14966988999)) (node (lf 2056363) (lf 1022408385884373028) (lf 2056363) (lf 2056363))) (node (node (lf 10134659219) (lf 3473789) (lf 990883187822133286) (lf 10134659219)) (node (lf 134702591025317) (lf 1116987273641295900) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775721043) (lf 9371927876426256826426) (lf 52232775721043) (lf 52232775721043)) (node (lf 1859795) (lf 1044959922079203408) (lf 1859795) (lf 1859795))) (node (node (lf 51129505521677) (lf 1035922481221517356) (lf 8560280130087163756576) (lf 51129505521677)) (node (lf 68723570860077) (lf 138546787516444) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 9372063002007264231514) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 6494001588452941152268) (lf 1040507) (lf 1040507))) (node (node (lf 8486322024707295297670) (lf 963872583899070522) (lf 8560172059089269456956) (lf 8486322024707295297670)) (node (lf 1646665) (lf 9297969756748374245422) (lf 1646665) (lf 1646665)) (node (lf 9003056068993060733092) (lf 1022407285298987028) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244321) (lf 7674638246268285353998) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 7969669061156398088212) (lf 1204357)) (node (lf 15637815465) (lf 1144016568994218042) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 9371909855430677545006) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243881) (lf 1022424877619511318) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 15944059559947) (lf 3490139) (lf 6789194535126662774806) (lf 15944059559947)) (node (lf 62125695672361) (lf 1144039658738401380) (lf 62125695672361) (lf 62125695672361)) (node (lf 1513254010118275088) (lf 9298077847537477845046) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1135037413527748780) (lf 1044926379995193382) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5838675991) (lf 94566925828124) (lf 990900780008177734) (lf 5838675991)) (node (lf 12282388631) (lf 1116991671687872540) (lf 12282388631) (lf 12282388631)) (node (lf 135804653068439) (lf 981896876469731404) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007221) (lf 7231790286609372577804) (lf 2007221) (lf 2007221))) (node (node (lf 1297054836503805968) (lf 95665028186119) (lf 8560136018197622521894) (lf 1297054836503805968)) (node (lf 1499311) (lf 9297978762848117375020) (lf 1499311) (lf 1499311)) (node (lf 1827035) (lf 9372081032898448162936) (lf 1827035) (lf 1827035)) (node (lf 17114783983) (lf 8191201122429109239820) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1155205) (lf 3178809) (lf 7969714097152671875092) (lf 1155205)) (node (lf 33538393350181) (lf 1144026464464650316) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458688581) (lf 7527091336166825705524) (lf 51132458688581) (lf 51132458688581)) (node (lf 1049465172316979368) (lf 103364428587068) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3154255887) (lf 3211625) (lf 8191201127926667378710) (lf 3154255887)) (node (lf 3691405347) (lf 138546787516421) (lf 3691405347) (lf 3691405347)) (node (lf 1728659) (lf 9371972910223507357750) (lf 1728659) (lf 1728659)) (node (lf 62129856716849) (lf 1022435875017654328) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214797333) (lf 125353386082332) (lf 6494001599448057430048) (lf 2214797333)) (node (lf 12416639145) (lf 1144016568389681180) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 9372081008709192351820) (lf 14564384969) (lf 14564384969)) (node (lf 17114783975) (lf 720660612170121228) (lf 17114783975) (lf 17114783975))) (node (node (lf 95119098552483) (lf 98965107114036) (lf 8560136023695180660784) (lf 95119098552483)) (node (lf 4765294659) (lf 8043744281021662281772) (lf 4765294659) (lf 4765294659)) (node (lf 14564335777) (lf 1022424876948422668) (lf 14564335777) (lf 14564335777)) (node (lf 3178761) (lf 5903633721598635327502) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598033) (lf 3227973) (lf 8191345242015231868948) (lf 598033)) (node (lf 130304007577741) (lf 1144031962157006934) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301325) (lf 9371864822732938641460) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958125) (lf 1022408385615937568) (lf 1958125) (lf 1958125))) (node (node (lf 9731956877) (lf 3473779) (lf 846764701211131936) (lf 9731956877)) (node (lf 31339638464533) (lf 1144052852273938437) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443449493) (lf 9150503897146556252218) (lf 16443449493) (lf 16443449493)) (node (lf 111830139851395718072385586) (lf 1022431477776384068) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7969822190145161576596) (lf 139647037456412) (lf 8191183119025716002848) (lf 7969822190145161576596)) (node (lf 11585104750433446281258) (lf 1135026961187029020) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 12765696389844770185290) (lf 9372081014206750490710) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 136905775456473) (lf 7674566187574735667212) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 56628540153895) (lf 100064618741814) (lf 8117450199120411656248) (lf 56628540153895)) (node (lf 15369609413) (lf 1035922479812231212) (lf 15369609413) (lf 15369609413)) (node (lf 57731139018789) (lf 846754801915494414) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293461) (lf 990876589947060238) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384601) (lf 3293521) (lf 7969714098252183502870) (lf 1384601)) (node (lf 11142328842871013457934) (lf 1144034161180262490) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14966988943) (lf 9298194940028278063156) (lf 14966988943) (lf 14966988943)) (node (lf 7584194661) (lf 1022420480512458788) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403111059) (lf 3383707) (lf 936845489851727920) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 819750793317302300) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 1035930176393625658) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 1044959922884509788) (lf 2007157) (lf 2007157))) (node (node (lf 51131384569877) (lf 1116987274514333740) (lf 8191147092427720228900) (lf 51131384569877)) (node (lf 68723570810909) (lf 1144052852273938460) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718491165) (lf 9371981942711529554020) (lf 68725718491165) (lf 68725718491165)) (node (lf 2089211) (lf 6936768482219049484300) (lf 2089211) (lf 2089211))) (node (node (lf 3825541159) (lf 1026922978548154426) (lf 8191345264005464424508) (lf 3825541159)) (node (lf 7047028807) (lf 9150404811357684154414) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798918) (lf 846758100450377748) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227941) (lf 6936804512115580141582) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 792718206745051156) (lf 1597575)) (node (lf 3154485291) (lf 981896878013235276) (lf 3154485291) (lf 3154485291)) (node (lf 6107521035) (lf 9371927869829187059758) (lf 6107521035) (lf 6107521035)) (node (lf 66527500738633) (lf 1022438071759241238) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 80999653353768227677749252) (lf 3375461) (lf 8191147084731138834454) (lf 80999653353768227677749252)) (node (lf 11216124826914795094032) (lf 1117019159478976517) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14027432081) (lf 9150548930943806783542) (lf 14027432081) (lf 14027432081)) (node (lf 7584210991) (lf 1022420481317765168) (lf 7584210991) (lf 7584210991))) (node (node (lf 118209782161559) (lf 98959536390149) (lf 1044949473094860880) (lf 118209782161559)) (node (lf 135801968320663) (lf 963870381587218460) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 8486529206778466173004) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 693636815382560780) (lf 8121147479) (lf 8121147479))) (node (node (lf 11208532131) (lf 1135002772535476270) (lf 8191345251910836518950) (lf 11208532131)) (node (lf 139650460467374) (lf 8486340038001930223660) (lf 139650460467374) (lf 139650460467374)) (node (lf 2089183) (lf 675616916563476492) (lf 2089183) (lf 2089183)) (node (lf 8523849841) (lf 8191237151226128269324) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 122887) (lf 3326265) (lf 8560036929110215540756) (lf 122887)) (node (lf 90673421238059478307651620) (lf 1035945571099918422) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140365) (lf 9371765743541136310324) (lf 51132727140365) (lf 51132727140365)) (node (lf 909421) (lf 124807858569286) (lf 909421) (lf 909421))) (node (node (lf 783705509597364358) (lf 3359083) (lf 8191246163922941165590) (lf 783705509597364358)) (node (lf 12282405043) (lf 139646433361925) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 9371981917422762115126) (lf 14698569875) (lf 14698569875)) (node (lf 7583965233) (lf 1022424880169648188) (lf 7583965233) (lf 7583965233))) (node (node (lf 5972959257) (lf 7516422149) (lf 8560036935707285307424) (lf 5972959257)) (node (lf 136901614297241) (lf 1117004865827602460) (lf 136901614297241) (lf 136901614297241)) (node (lf 136903762043033) (lf 9371927891819419615318) (lf 136903762043033) (lf 136903762043033)) (node (lf 16577781943) (lf 846761401736724492) (lf 16577781943) (lf 16577781943))) (node (node (lf 99517413531813) (lf 1135006070465789957) (lf 7674737344151785357360) (lf 99517413531813)) (node (lf 14161600707) (lf 9298122878036193493036) (lf 14161600707) (lf 14161600707)) (node (lf 122060556337312) (lf 1022438071088152588) (lf 122060556337312) (lf 122060556337312)) (node (lf 3293449) (lf 7305586271203111387150) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605869320014184452) (lf 3162439) (lf 846761402407813142) (lf 79791760605869320014184452)) (node (lf 6936768500368374268044) (lf 119854284357637) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132676) (lf 9298122882434240004148) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941675) (lf 1022420480244023328) (lf 1941675) (lf 1941675))) (node (node (lf 10805715085) (lf 3408249) (lf 972865490777735200) (lf 10805715085)) (node (lf 93091568007182266614972436) (lf 783720896249823260) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443285653) (lf 963872582355566650) (lf 16443285653) (lf 16443285653)) (node (lf 2007251) (lf 1044959921273897028) (lf 2007251) (lf 2007251))) (node (node (lf 119857170497674) (lf 837764097616855084) (lf 8560136014899087638560) (lf 119857170497674)) (node (lf 12550824091) (lf 1117018059967332380) (lf 12550824091) (lf 12550824091)) (node (lf 121510733439131) (lf 1035947768579670106) (lf 121510733439131) (lf 121510733439131)) (node (lf 136904835801273) (lf 8560009903114404757516) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88859811084653856798556166) (lf 1116992772206690358) (lf 8191291218610912624696) (lf 88859811084653856798556166)) (node (lf 56630687883331) (lf 1135001672419770412) (lf 56630687883331) (lf 56630687883331)) (node (lf 107598678076771388835266596) (lf 1022431474152505358) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375389) (lf 6789122473134578204686) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1138699) (lf 3473751) (lf 8117306065240637866006) (lf 1138699)) (node (lf 97318524477583) (lf 125351842578437) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040845511) (lf 1144013269855240244) (lf 16040845511) (lf 16040845511)) (node (lf 8389501029) (lf 1022435873675477028) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161240211) (lf 3506559) (lf 846777895350665272) (lf 14161240211)) (node (lf 1499191) (lf 1035923578652311580) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 1116994970223247418) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389566565) (lf 6493893502061884063756) (lf 8389566565) (lf 8389566565))) (node (node (lf 10478164998020038557708) (lf 1135001672419213319) (lf 6789194543922755797030) (lf 10478164998020038557708)) (node (lf 12685107373) (lf 6862999537914772619308) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 9298276031209849946212) (lf 14832853197) (lf 14832853197)) (node (lf 8389566557) (lf 8191147079233580695564) (lf 8389566557) (lf 8389566557))) (node (node (lf 7046766629) (lf 102263507779642) (lf 8191291225207982391364) (lf 7046766629)) (node (lf 5973352521) (lf 8043618181331607306286) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 1022431474555158548) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162407) (lf 8117414147233648443406) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p38413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c4e95e8c8118f61a743498b8904421a2c63785c50d2231543b986750caa23144668847112a4c3c632931306da2c5a989c357162d4c46074807c86af1dcc2b98356a61f4af4640883d247f197432d8bed8afa48fa41ec83d0b2e319241ed2bd19021a4462a883d17d94b0e428884a97db4af4640869118aa106c2c58693171208843458c6f0b8a31ec3b9867517da320c34e92c297db4af4640869118aa106c2c58693171208843458c6f0b8a31ec3b9867517da4b0e32a88c5119a22542ab4bed8d3e2fb295ecc7b257a1e7c2cf8c8297db0e6c5f652bd98f64af49618b890d1e31bc2e28c7b0cb6195c3cd92e30e321cdc39d8c5d18ea30ec34d82b507362fb408d81db06124b5c986c8332617233445852c386de4b0c6418c7b0b3e088432d86570f360e641cd873718762fb463a92eb03b61a8c42392ad25894c2692188e6a5d70ad4974c77306a14b969698672a5bb19a4377856a8f5f046c18445218f5e2c5c44892dd0ede14846328381190215d497252dda5ba3194290c5970a414b7696e930aa5cb14849759308a5bb4ba496e869125c94b762b7877b25ba1e3464052f98842117a3d7c7af11f24be2985c76f0a424bac97c88f90f5e2244984c59b18ba12ac2aa5307882201f2981d2a100bd4bee3f7883991ba20e2972cc55107b15cc58b4569842618ea290c393072a320c29085688f67222c3d8c89b107915a6972856918ca4bac1c892f9187623ec47f87270f621ecc43e87e925f64c0c2de8525260a14c462e53058956140297dc115023631742fdc53125f514866418bed0d4a4b942b48c650ee24bac38c879511f623fc3d887b3115e1fa49828c5d0e821cf461d8c750b8e076c2fd83db260e04542905307a60614c42de5305a5d6320c5f686a50ad231943b887190f2a23fc3d987e911f61ec443e92e509560e4461d811b0a0214942de9303832206223dac7b510154b962b48c6525d64be447c87af112215bc3b8855708364b9297fc8c50ca915a63bd856906ba4c0c640857d25fe19743c65303872a4c069618c82a5ff15f43c586df0ac915a6215877b0af215a297cc39525f2320a474c7af11d14bf61eb845ea5df4bbc43e52fb89621472447c8f7111d4be6975839307222fb461d86a524a548ee3bd815b086248ec3bd823302b60d8a0f2c3eb03c94a8e02f92a3065d4bde07b812aa5eb1c3c27252f3896a12dc01652eba5d64bc61ca8c828a4314c428dc5210dce146a977c8e111f54bb6216842900594bae2c98c5d0b161dec2c88c65085612e42b2857d25d34b0c64052e78b9e1aa41f5873d0c0d4b962c18c54a5c71ce43cd52e1841a081c2f652df8b9e174c0f448bf8f6a22fc32a52dd8aea2c5a909c8972426494a96dc7b3112d109e47588908847109c211802ca47b48f444852d98052057a96bc60b0bf14b5696488faa5a717442e9802c90db233443652338b0e48ca968d2b3088d4b3e9248c64a51b1734347928ca59b17e4965c8172593238445752c7844609d2962c21f052209d2961c79f18f52306460865490ff22c4466887ea5531e549548274a583195444a88cd11894afe11182b506b14af63cf8c82a57712e42b252b98e1e16043c352b78b0a1c3c3c352b58aa61114959c88f11ee21a2958c6bf0d72472a957c88f11ee239a956c8cd10314aae3b7822304f61e54954c819119a23f2355c1e70d5607aa953c73506761d9a952c32d00be4a8e41d92a191961ef217ec03b040e067c0e542f385e61b8417e529f8096082413e81e6815b00dc12a80ac81e703d407986f48a17048c3a08124859300e415f82c90225079639f81e48a0b141428586f4a53b1afc24c529b8072053403e5299833e072294bc2130c714a5638b82f6a52708241038260a523398c1f98e64a51f1014203845ea51b1dec1168672a5171aa42108672a513012c105807ca50f03c4089528584020c9a941c15d02be0d842b18672a50303c40a68112a4ff08a434a84250ce549f6026840b00f9459e35d86bf22cd49ee07f84b302bd49e62e787770e6e1bd293bc25924d949d607882ed022549ce93680af24e31a54130526f86ba0572936c037015949ae47287f4a4d3081c025819f03d5499e13e9265809608240f6485f91c6217a931c4a500f949861ac818f108623ac3f3525f8eda496c2ab8353111e1b2492ec7b511ce1e1292dc76d108221243da87b311ce225c2aa85570d8e19143c2435786ae1b542ac5259845a099c1308363010a038405752578eea1a2c3868788a4ab0d241a5807ca4a71dbc3938794a4a3105403e524fa49a1e1447387b5108223441a886510dad493632086470dae0d44925c8d511c22112924c4b30af248ae3bc85972455491e3b79231244a1e52922c80f10d648843298446a48723dc42052418ef248fe2598564a47b1ebc47c523b8de615b231ac6350ad948863449220a43b17143818683243948e63ba86930e1e0e2c3c4523785820bea91ac5cd0bd548663bc9218a4671a443c652318ede0db41108354a45f0d1417b522d823606222d0c77909721684915c42b0ac948a60e292278b9a0f5c2f8522591f2488e4758842a4430274122521f85660d4290ec1ab0bbd486e208863aa43310ac25c856c918323ac46052178ee20d5290ac8f711e9484e3d988fe8c6b12f425f802c83cb173c35581e50c0d18ce319807b0c69) (ReplayFast.packedGroup 6 0x35c1b28c7319ee3cd41c392eb17ae2d94420868702de49723decc11185e046c1ca906d052b49240b0429383da1e8c5ec8071025a31dc5fb8cbb13b2277464f8293052a185430b86b9230646a42fa92a5237e02dc1f68fef004a02fa14ac9dd13b204b48d691c7230a07dc196883b0332232c8a587bd01a6017c7fa83ff02924722149cb97052a0a4c13786bb0d7e478480292a5017e0f7401283ed240531de63b92f71fb73f6c87e86b921ed3f6e35d86bf223d2f663d181ed025201f40608c77197627644ee8bd91fea185430b86b923523f6c84d4ff598ee46b48e39185214207dc09992a507e60fe48e0931323792f660948c770d762f627edc13325492f66094879f0d7e3324863819b072a459c0c1911f17b2482a63bcc77279a1ae48c191a90602426a63bcb970d761afc8f08301218d309e05f808d011e19ca5ecc59902c123562ae816089f707b431d88d509f6361c6168cc31b224d040ed814917b21d3c3a6918c97b346443a8919c89f713ec6188cc71b16076c5cb91850d72460a5cbc6bb233113ee03884fb172e054c0a493cf197a184c850914b030243f47fa808b017d2e5e5cb874f0d7246a25cbd1ad0ea2472227dc07117b22fe465e8613233209bc27d92f70256008405f8fda89f70a445cb8cbd0c263284902815309f52f6603893c7184e3524148811b17b24f2497b814502560ed40108387017e31dc19290ed04de3f329e4d3cb064a31dc1c3819907694f1e30993c90292481246ac1ed0c7604a403e934111aa4f1c9e78cbd0c2642843d08ccb0336452c9e8c1830b3e472a9e7d3cd0c26352408d86b921354f368c291ad060242829a0cd87185a330c6c88d4f03b6046c84a874f2109235609488d51862354c6638d8b03b6046c35d909491ab04a49e68bf9197a32841488b97033613ee1da836506fe323c1c387730c261ca42e3869f187a1bf49a0921f108e211446688e1116223542fb86d70d7e13ec86352058d7e48143a891e0a79b4f246138d490522046c5ec93cb064a31dc1c3819b07694f2e35f90a6a793184c8cc81db182a046c35f90c6a3331afc8cc53c79862354c6638d8b2107046c0ed9082a78b076c84a43bd891e12341de83eca7870fb42e883bf0de94f068c091a5060242629dfc6a10bf14ef636e86e50ec14eee023804b05154ee63b8877319d908fe34181ab047d4ede3b8876f1ae14ed6026851a8f2b1a8c3918794867f174c33581cb04c50cf619f833ca7671ccc28e86df0ec94ec639987090a661d929d7c6a50d42309a9a1c025085a4d0a9d6c4b109cd4d8e1ec876b8e124d8a3b4c7690db21daa9d5c5c326ab152c9aa53a982ce3d129d3c54d0b814e9638484c70de94e8e38484b30de90cf619e807ca743006c00e815ea73f1c242a38760a73b0d1417953678e164dac3799366a73723dc47a9252a733485444f53978a721ccc28c53958b8e4df6351872b272925be4b7895d12b2257c2e386a30e56076c111937ca72b076c2fc538d807200f49c647b58f6a21029c9c6df0a0e1d929c8d2cb04e94e169c29022906320c4422538f823620c64708831060920464668810a71b150c271521f8446487a9c5c28d04e94e263848762a70f12ac2c68554a70b435c9c1c1671e7d4dae01c803b26d50b3e16786f4a59b1c2c96643518ee6088c1a85381872e0e4c4f18a0d04420d9c975537f85b6229645288cd1051203e45188e1101d4df62fc932f06a14dee9568846a66f23842549336a497492c36b53658b361702966c03900760afc9b242798d461cac0ed92cd04f14de60d58e76a6ef07cc74c534ba696017a9bac05f2696029a81fc2d7207d4dce3b78794a6e31ccc9b7c5390ec14db619d87350ec54dae1a282f8a6d323344525367807200f49b1536586760be29b1c54309cd4d8635085f6a6bf23743dd805ea6bb126498bd31700bd4d6e1ed848aa643017c99081aca6b3051c03e535784fa07a23edc8e30fb54d562a6807ca653054499448d391d6234c36b5353910a1f4647287d0a6a34cd40cb534f971a0dac5d3534d87f614ba9a5c7c50f714d263f78196a68f052409153459072207a9a1c3ed09214d0615982b518794cfe18288fb267b2384418533b8e064ce6470933791aa1b5a443c8dd110d1f2e47187caa66b221c46e87eea6631c8c350851f26621472999c7230d42123424593318b160f6c3ca92d50bed4cbe985884690ff1ca427f887f0bed4cb6026848a8f8b23943e2532b82a64ca6072807c92b70dbc1b5895aa64f104c3b0532581ce01f2991c5430ec94c8693587b8a63f488c417531d8a5e4a8602f92a111114c6e02f849b262f4c5c3dd5319910e4c5e46e88728fef23743fb4a97952a2a5c03e531581ba01f2989c3b907d94c3e0aa807c912f1de43bd816082c71c942c684ab0aaa225c44e884911fe0d54326879482c305840b152f18a7214720b0c02102c14af609981410a014aee0fd81ac89d710ac95d44e389c61b7c27552b9877e0ee427052b78ee20ad41ac855518eb212c42888988f5f1cb43d74c6f8ef24ae25c4c775256d21f6470887c907b20f462385218a424bc241ed2bd19021a4c5c482210d1631bc2e2869118aa31ec3b986750cb6195c41e931319061e6c39b873b18ea30ec34d82b5261e319420d8655118a23344238358a6274af4640869118aa4c4c20d930f18c9)) (q (ReplayFast.packedGroup 6 0x154e3b885528aab1dc42aa45598ee215622edc5c50bb517762e285dc8bbf17142ef4bd780924d1a5cbc70b26d513ae3bc84ea93bb1ddc971450b8092142a355c04b0d5502b607080ac91eb012497b48c58eea48ca458c207253122be01c9280903300e494347bd810a49da0f3c04b03cd07a602581e883d7012c0f541ef809607ba1f6c04d07d91e6e3bb879a83db012c0f641c9807607222b3c7790acd15b63bc856c8acb1de42b2456b8ef215aa3ddc77917d91e2e3ba878a816300dc05840af806e02ba1e0c5d10781044e01c81128c0f173c303412580920492093c049024d04ae024812a8253012409440bf808e02fa059c0370165048e02481228bdb17342f645ef8b9a17ba302c5cf0c09180e2e786028c03173c30041c78076071a0e7c03b039d072e01d81ca839b00ec0e643d9807a0f621b1c77b06c517c62e685f08f1f1dd43c7478d8eea1e323c4c7750f111e1e3ba87868f531db49dc44fb8eda4eda149c77925b909b602592de831b330c0c6826d0cba195c5fa8cb905261864660860d19621a3c5ca821f193a167c242819b072a0ed42df8c8b06ca15bc9248ca70b1e496c90b429384da197432b81290fea1214039819b052618ec8a593d1214112162cf83bd09f6121a149c0730f790a3e1ed859f090d09b632e8657197232745fa876d198a0d6c47f889d0fd223d447b88e70f3a330424281910c32062e2c985c7266602d40c5418d998609b414787450cca32e464e872917ea1a8c2e3876d13a604a43568cc50b260d6c47a88fd11fe23dc466889d113e239c40c88b1118a1fa430c85f7277e0f6c1ee81d5093212140cd807d0c62084c65887bb0cfe1bfc2ec86550786063413b80b50912165c2d48ca708be1ea20c6cbf513aa2744137818d052512163b683b506ca0e7c1bf837d172a30e434387010f0a15bc2a185c2831b13dc0c680d1027e31dc95290a6852727544e88293022e063a149c3db0cca0f4414984851ff2400c95285ad01a23f8a149d1df09124a9405f80cd01063e92147ccc10f3a1ab4662426d99860a3c136829290630e540b0426d997232743948bf50d46171c3b6826d0bf222bc47088fb06b633143fac7090fe90d6e2c9879484db2fd465c86a30b8e1db464e826d00e6126431b85cd0e0e1fd466285930f2a23f4466819b118a0ed41cf837f0ef60d6c5ca86730d0e087c41848418eee167c3cd4831883219523fac72f264509b65fa8cb90d46171c3b68c9d13a601f4136861b198a164c3ca88fd119a206446284990c62084c658867f0f7609dc32a80b508324cca3ddc21d0446087c6458b9506fe0982136c9d300fa32e45fa8c9d0e521a8c2e3876d04da12643188cb10cfe1bfc30d8cc50b261e5447a88fd11ee233444f88b1118a17642fb865507860f6c20c9333090e02fc2cb8083194e118c3d4c41b19290a4e66189d319820a4c039879d0c3633123a3c4ab194d186e3bb859f0f360ef43728c26851f186414745eb8f52004a1e8c0d518ed0a3e14789d302520a4c65c8cc10c1a32c42e6861b0c1232744ea89d10e9e1c4c1e892e10fe90f462e687130bd64b841e8918b210a0fb406a811718ee4622147c60909320a3a30cc6090933150c3b4428f83a2182466087f517ea32e43068cb113a60a4c10d81c1172a0a3c66181c318720dd4136826f00e6186437c81d90bea07e4094874f0f3a1d1c66284990b9a1c4c2f583a507a20fb48e64499993a330c4ea89d1076a0e5424c8c8a8e8f3eec85284fb817e00941f642938c7613ec149876d03da04a403e80c10f76210441891ad279a4614850879d03ee1d1c65c8c9d17ea3314351819b22960ed41b283951916088c74b48419b0a330461590831a9920c609481ed0c761fd43a7917f212e27740ed8bd68feb32e43068cb10b9a1d3c8bf85f51e6a469a3ddc0c1025207b43de82030f762ad45598d85198230ac6a681db0236423484284010fea066c83747f5827a4d723ddc7bd025207b431d883117ea32e43068cb10b9a18643518c9d13aa274437c820301821db43a7879d198a066c1da839506ca322c1118b970bea07647fa849986ca1db408b805f0f721eec47288dd0fea1fbc40f8873054208d43438499032e0d54420838f11ee0b4440588e7036209140b78784893312648a84b978446421489c8181172d20c63de812903da18ec4184bd990e6126a418c7210eda1d3c3ce8bd91062277661289dd0c1a17d47088c211feb429479ac71307da0ee42f5483183b609b46a28d890236066c1da8365072a33dc15a883125d52f6684289dd023635446a2819b076a0e54351913906ca337c0c08223172f0d54421d37b04f51ef609481ed0c761ef46c28cc11856353408d93c48f7b04a431d87bd17ea32e4351871d193a27544e880c10eda1e74662819b076a0e541b28c8b0446210c0fa826f17b23a5c85790c71f8e04f45cb8c7721812e5e64e848124922e5c8684e97822e171c4ea89d103060d5442388cd116217dc2cf920b18ef0fcc9ae4bd9993a167c9249171172f163c65348438b8e17e445688eb10860d523dec12903da18ec3ce87bd212a27745cb8bd7823635125cbce970d464df445788e1102e046c5cb8d5104f60e541118cde972f06040cd913e93bb046c60847bd8f3a1be43b687bd03b609bc1368d451b12046c0cd90af20fa3f1c1da8325072a) (q (ReplayFast.packedGroup 6 0x15b42be8cc30f3a330439985392297147487ec0f702450ef61de80b698ef15bc6378589194e325443fc41b0aad21063dc882305411d1e28d85190976048a21bc595097215921decbf5198a32e43ca88fd0ede4ec4660879d198610dc5c4428f842e06363838636822f19fc3c240b7831a0a3c05b8cc3077a21048c68cc119722fd435181170cae19743458746822f063414780b719860ef4420918d198232e408b860d0e9e32c42cf887e822f0ef42cf818d051e02dc66183bd1082045a1dec18d051e02dc6618cb9193a1ca45fa86a3198a1dbc3ca88fd077a10dc87e43bd97ea459c662428f993a275c2c585930b1e331465386ad077a10ac06d8484816f063405b8cc1231a469c65c89d7051e18343a78cb10d5a167c1de887f01b61974242487fa4ca32e48cc918f0db217d491a918923b50a3e0c6918d1982327465c8bf50d46167c8f581170ea2195c32e914b051e22b41ca887f2446322c36a861b84460d6208bc18d231a33049328c9d025232e45fa86a32346482c8f590d103aa1d4408b861b10fe12ac3c6461b93ae274463b86ad0182186a8d3c79d1989463610b863a816f327405b858b0b26331430cc72f233102de4ea80b7031a32e464e8bf5198a1e5447e92ad261618645fa865d0cae1ca435185f707b64634245514b8cba195c39485f707b6121a05bc0b713ab1cbc13bc59f233102de30c8bf5198a063465c879511fa4c2c64e86a30b8e1ca42fb83df07ba0f6c2fc81d503b223e421388fb10fa4ab43b689d713a646348d38597194e02dc03e82ab237a2e5420c8687043e228a05bd2ad0eda0a344e889d5042e0aa43b48b950a4a1a1c10f9305114609dc08b8119083e02dc8a551bd8eda0aac0708b950d0e087c451841b192a11948d4c56f11ad469e1de84898cca12228c6c28d13ae274c05a80db04ee01f410f82a91729063664e818d2307163c3c6d249194d06364eb818d230621046608cb917ea1a8c3c686570cba1a2c31987479962183464e859f23d6121c3a883db10fe1eec3a3478d93ae06348c18841198232e43c686090c1a32c438692350f0e17b493484cd23121d343a7918d0bea47628c4c3b907d91e364eb818d23061ab44208cc1197232743948bf50b8e46242d18ca70ee212ac8ce878d0f1215bc1ca86f70e22322c61c82b32672224c2aa519d8ee20d941c5838107122e546458c39043e0acc1aa86fd249546266608775193a32e45fa86a313ae27443cd83bd0db21b94613878700e603648c481ed0c7645c48d1920b23d6472c09e81d50ea20f4443f48418e0a1cbc4208764a3331ab43cd4841a332195c42051998f0e1ab48c5c5a50f3546262559188a307275c0c68cb9193a2fd43518cc50ede164c3ca88fd2306447c21bccc126d232e435185c70cea1a2c34886930c6632c464a8b950df6183410f85d9114610dc21a841b241246262c08ca6a3072fd46628cb913ae06348b3c705193a164c3ca88f9244623f43b787290d46171c86086750d221a4c64a8b95043e228c20d8ca70b021e2c1b2838106aa322a8a8c1170232452e2f587aca23f32742c98cb90e5243f638790c18f120e041c58b25215f322c9238b94a14f1dbc99850a58ede4cca1e8c04507a131de0228c76a12f00bc9ba50838ede4aa2837c771256940163bd9258a0071dcc9304ff98eda493a613c047184d0cfe2e6833e9feb006c9a1487f8b8e21fa1abc41b06ad058e3b981628c6b1de431a4f35806e49ca321c643249909e62e382789d2f1a949554c2187fe4a721adc76f06b5241e2e393be8f2b1dbc3ca48f78dce4e4a475c779274523960b593a891c705a49c148e18ee6487a46ec5c726c1236e025935691b3085499448d78ede4e1a466c0332575232e34f92c49187053493a48bd810a49ba45cc08524f50d563b983548bb317142ec4105806204122fbc5c70bed06ce01981b2835f00cc0d741b1806606c20d6c03303590f2e01a83ca879300d41e443cd806a0f32051c02f0145029601780a4813f00bc04f40a1805e0282053c02f014d0476020811c821300c408440b9807e02e20efc04303bd078602181e083bb010c0ee410b8062042a0dac0330369041e018810687c701141f143e5808a0f921f0c04507c10f9e02283e68bf3171c2fc480d91d62032450c8eb114122ae47b88c2913b23dc455482d91ee20b2009c8cb002521664658858900b232c40247f991961fe23e4c8cb0f9121d646588b89043232c4104863919621d242bc8cb10c5214646e88569007237440147d391ba1f4a41ac851106920ae428882a9027214440947eb90a21faa3f2c8510fc9220644e888090df227443747e9913a1fa23f1c89d0fc5228e46692fe904f2384413485d91c2228a427c84f10b922ee42788bc911b213c4464879909e21e2433c84f10cd226e44d88ba9047226c41148079136201a3fdc89b0ff5234644d89068f5723943d5485591ca21522f5c8e30bd51ffe47187fe8daf236c36b48c991b21b5a463c8d70dad230e46886d68cab232432a47c1918e19523dfc8c30ca9017e3e0805e8f731efc02f47b78f72017a3d6c7b700bd004e3d680128f571eac009484b90962144480937297db1a6c2e392d6912316441a986d50ede0d5432986cf0c9a4dcc47c88eb1122156a1acc77306b10d4e3b983528f0b1db43c245578ee2155a2adc7710ab5) (ReplayFast.packedGroup 6 0x1c7405b84a1215e01e48ef83e90a6e33143a386a10f3a1b6466190c10cae197424352e1816e42bc65c92e1193a12842a585b90ade186466287230d42329c97bd2a911ad4b8e1bb8784a5c301e4399853d07d21d1a94cc3c9109e017a93ac68b0e1a1e1a919cc27091515fe25983d30afe1382857c58b1972167c66286a10e4642bc94c8cc0a15f32e42cf8cc50e461a842c580b7215e166c64e8597194e12842c5927524654b162ba8b24a4eb1a843919373075249d2954d2db11fe4dca919c59b193a165c653854b0b161da42088709090a1b9c27085832466325447c842723954a7696d88c8a4c3022c05f525d8e0a46f48c1c4170ec9121638485470ec902f60778122816f4b149308cb9017a32748c18cb9258a330438e929d197202dc93092c5255233042428cc323321b64373921f194e47645c48585192a1a2c658860d24ba4842242ccb9016e498496280bd193a33042e391990dce12141cd83a909462fd42df86a3241e160c64a40bd99824b848ef80bca5c3330438e91df25394b7e9558760a5bb12742c185b8a5af03dc0a38122a58b498405b89d713a6495495784a30a86170295dd255255e4ad625185c0a55f066c92a52ab843218da954c2190c7549ee2a18760a4c332e42cd8c9d0e52162c93d926119814a7666286a125331e74857ccc30b0a2e2438790aea50f1614272528190fa224a93dccb9016e166c64e858b13ae274c92a819b0b3e33142cb84a3194e48cc93ac8f9084e150c8d485c2a15f1e2c5928693070242ba939c8230f7149be0a68112a41348fc2ab51eb909622428e6d0db09ee437a0c6c0f3022502de93780b7239a48240c691df198202f6662879d0b22330c05e8ca6a39b49bc05b8077239a330431d91e50a8a476a8f2c7510e9a47aa8edd1db23c912163568c9d1972171c4eb839b17ea1a8c9078c95093a108424251cd816e49bc9398c9d00ee32e42a686190ed2331431b8b95198606649d3849d192a49d447c8427239949de0e282f4a4eb48cc64e5273831a14ec8ef8cc1198a1e7466181990b0a16f2937c58b197249bc660871d24c3167c2cb859b198a329c64e86a10f3a12ac661937311f2109c9119219118a498290cc36507024862937c58b016e01dc65c818d0a9a32743b486370e0e1d943978cc50b2e329c5ca8cc3033248cc47c842723963254927c49d0b06170a91fd2af0f0948ce350872926e54406880874f2249063639980770a7e1da40c68764a43322446454c77893a1084346858325f91e3634692fc89d712ac2ad88d7083615bc64a86910f0d02de92480b6831719743c340bd8afa13aa05bc18b016e329c05e85910b1e33149198c9c817b329c65c878d19821c740c580b707363314350879d19864dcc47c842718ee327425580bd24c131de29885850e1e16f41d2878a817b1ac424e858708422314348848d0716119405e80bb24d91e360c580b718ee33143c685930b22327490c8ca6a29715f491f87868f1b452c3c652198a724ecc09180f72431452e65c80b7031631dc66286a12762327439484ab2296330c382926ea2971ac4255872918ee3314350937311f2493c21383db2396325488fc49d0842121a63bc6af0e5e1e6a0c5c597016e062c660914b198632e438e858b194e167c66286a126e623f447c9369084e31dc64e84ab24c232e43508691223d31de2c584b10a622e242c2870f18ee138433a8cb107861bec30685d8a2971e748a5418b8b1632e49d88c9d0e52062c66187050b3e165c6628ca70d4212ac937d37311f2109c860869124c3325420d855324bb15cc592418b99724ec464e87290b1602dc3b686b10b3e165c6628ca70d424dcc47c88ff084e1fa48e58c950a86160c24e84210ed2170c30481910315493e39488fd249e23ea92cc2a7054a01f2927d30b10fa237427f86090a4a1da263bc7130d1631dc3c3524d8afe4902919c6af13b9452e1cd8cc491830acc1ac40b7816e23042c59233198a164c2c88c9d194e10ac275914b0afa1ccc661879d198148ce2c591df2413460c64e5203844648228cec38124ad2e563458b88918302dc24e8c95197223046608bf50d46171c8ce8cc50ede1e543ce88fd19861e3420d8b890cea1a4c451821f1729467665c8bf5016e23046609203093a325435185c72332477c3738c9d241e330c8ce8ca7243f10ac2be8564a33b32e42e38bf50d46230466080b7093a325490191990dce477c64e920f19861b642558cb919821c745fa85c70b0a46743c5520f8df21a141ca8c8b04464814653842b0aca15bc592920986e21e149848354a40b1a143b6841b2582472a901c71d0b8e167c2d385970b3633146538c9d0f3a12ac661919d23c31c3c3c5514b897215942b685b12295477e35689dca3b71d3c90751c7a4462382460c0b719722fd435185c7238e330c38289d5198a1dbc391879511f212748608c950cea1a4c5ca821f1182106c3c651d98d2216243c351c7816e32e45fa86a313aa3314391879511fa23e49858427093a32548e38c9d239b1e348e5c4ab0ae2472620d8552a38f1ccc29c859b0ed21d1c30483db0bed47062bd8564a37f15e42b251bd8e0a1d8a8d3c2170c6d0ef615582a900f902de05b91670779468e07c8122a31f12e42b686f50a4603f45eb51678e7216748cc43bd816e33141de858b0b22329c21584b90aca)))) (q (q (ReplayFast.packedGroup 6 0x39341398d03056a4ee48cdc37116e109ce72693931b261be405b93ff0ef646a42b785831a62106c2ab889511264b6c985887d11e250041c982c12336354408d84ab0a021494139519b8e2e12c4298919b0b9e1cf437a519b985e36240ed93950c121d348ed919b068207b29fec49d08424c4e3549312a79f1c5491a53939c9a4e4c63f87010ade160ca008d3111ce106c9e753f58c9e154a9f0c7010d0e4f829c9c2c106fa1c2c1a282f705ea39341c98c2f23520d1405b93b109a204446a894110252046c6c49269270f076c8494e4da35202dca0d83950c324bbc1cd941923be4f2c3b6856f27ea12aca0b938702c2224c9c98e4d27f94fd63b68c5b19be4fd41b5925aa83746a4a0d541f810600b2a0dc76d0ade02dc1ca839b2836160c9c3816127b6226496193f5023641ac094812b00e206640a1802121c640ac057941d82ce3d1aa0dc77713ba1ce43308717096214c437a85190a3a0b14091819908e21702a0cc72b0e423612a0bc56f0aa948162f38636a35315bc05b859f0b3648146b48d951a9e12ac8d492db11fe494c32686a5256e30b41c98d00a8271cc430352058b36167c2d280b7240a35ac69c940b16a64e6e08d87270ade504c63182b1282e4cf418283230b061c2468b87650d0a1cc49718d5f11ce1a849cd541791da23ec971863f24a5505635093df11f6494aa09d411068a357c3b486a10c12494c47e88f92616488c9ca8c1907264f5467452058b3e166c27d85a5016e309490246058e0e1812612c56f184a1e7494e93f1281e504467f8d4d06e2058aa08c73127dd503e9d193cb24b6224466f8c450956235c38093e4a7e31c9c9f884ab1a8a337c350837123d54fc62aa92db11fe494c32686a1256e33da94ec72716922cc425581630f024a72612c56f27e21e746128d4d11ae500e96d88ff24a61a941c98c2a984b15bc612858327b64b6c47888ff24a618fc35292e317d70e4c5f54c258ade4fbc39883930b064f6c96d88ff24a61a943508c24a7e32d24a028b1527e2500aa02c4ab05621c049f291cb0b062cf29f8d3ef068a1cc43b48b650c120e4c3508b0125aa494a902cd5109561cb42b78b710aaa224c44c92db258623c49f8940504e7046c396856f09561554449887d260a22643f5933d112a4c2ca078d930b0634c43a88393185e063c182830704e21b4c1399204a81f4fbc1a287310ed236243048393272a30baa06c73327dd4b8e38092e2a8171e746b3540986e2501e92d8890a80b4f5468154038f3a2db2a00c56f16e231fc1bb85830f0a1a1469853ff8e4e1c846c953fd8e024ce29f8cb7118fe0ac4380837727e24ce29fdc2b10e024f7a9fcc72f27dd4fde3428784a7970ad49e553f599be4afc60853f38d0a48fa9f8c6410f094e4e622939317d54fbe38583450ec94fb60a18122a7d7226496d92c311fe0d649f4c64d24a54f9e95b85550c9a484a2f6c1c50bd94f96393889325b64ce447f864924a54b5696a9394a7c71cac0ed9395261b4c3418153e186ea1e129efc5c70e564ce29eec37718fd4f6e2ab8555083612ac68753d9856a4f5e1b893b8a4531c4c91453d5856a0dc41a953a9823612ac0c493a90aa94f4e110836f25d54a7615a929ca7a322ac47353cf911e155a9c9c76d06e24e4a9e6c2b50f5d22064408500a7970ac462253c982364c1294ed2b70aaa194494e522f8e1648ba9e3c67104c94f1608d872d26094efe15a8352a773496c1a953b7829204a29d4c7eb11314e9e9d18c7d06d234029d1c37706e231129c9d25b257d4e1e5a48b0116624e0e2558223256d4df610581eca5cb4b941bb837317bd4b9663e8379170d056e0ad815906c24b929bac07507b14dae27284e326c31c4c1ec53578ca6156a9a3c4b109c94d161e784e0a6870c9c9a282a0a6830b0417b50cb86ba0582803d0cb0302401a999c14502454cc60e292ff8d1e17c2962c2b325d14aee16086f4a433173437a51c184664bca8a5c08724d932760dd826089d7054403e40b7993a02dc275914aa31f10948e0514ba5fe4bbc9628cc4993b02dc27592ef198a452c2c88593194e32743bc918ea29702dc27592ef198a4aec661914b23b2325420d85850f1648644248b2525b64ca62b98556a297452c65352bb816e13ac9778cc50f3a4aec6605323893a15ec2df52bb816e1cc497e84eb13ae274c2a192bb0ec94c4e1f58486a31f1cf421585cf09720fac8c785188f771eec32e8c6ea5df1cdc353879a89d713ac2cf8cc525fe4b163ce8709198130e6977850089d702dc2c58c391986167c2cb859b198a329c64e84eb11324b0c2c292190f1530e62c589d713a6167c2cb859b198a329c64e879d19821cc497e85430ec21d9431392af068a49546588c39094619fc37f92c50b86160c5928c9506ee48fc8e546ab89661382302c7310c4e1d843b18525069213fc1ed86010c0a195c355819f0bd94bfe3878cc29103220446452fd8a9618ac3b052e189621382907cc75112143061ec84e0a15f16143c54cb9841a079a0d3c1a703cd0b9607982e5022502de92480b697eb109c2a940b7994e42bc05b858f0b2232748ef8cc4816f4b846608bf5198602dc25090af0a8216142dc4bf5a182327405b84a1215e01d465c85c70f3a331435691990dce0e6c5fa86a3241e32542108487091a1024205926122561d3489150c19972) (q (ReplayFast.packedGroup 6 0x12ac2ad54c18b9e1cf4a0554bf89ce116c272540b8962502a9f9d1cb0ae24fca361c6c316010b3638482cca97b051409254bb87d64faca5c85230c0e2f5c106802703cd1b0e3618395160d1b0e361879f16094d6e9ad8502a9730fac39e8518a6934d7c9a442c78e6a0b1a945c68f04c9489e2e7928aa15f0f0c2ec42c78ef60b1a57dc713244d2be638a81c515ef0e1c17a45958b2a463a57ac6c316092b7e3e2881c8d871c3c58090af23b22bec33d8af716061b0c1b28b890d261a2c56f8afd0c3a0e0457c822107122bd415981ab0bb6227c92192e8a96f06ac46393690bb552d645f880aa967167497754b18b3e4bbaa00c735280152be2cc879aa95b084c0e74af7a3b21dd42c2854317121e2c32c86750d261a2c1b28adf15fa52a457a81ab15ee52ae27084e30dce12dc937876495ef2bf436183c3294e177c27288a9020620ac17082af05621bd439a8af68d871bdc3618afd0dfe1c0c5828af50b0a52a61c4878aa94f1b9c25a8761294b10441ec46c38d862e5458246c396021be458185430e022bd49fc879f160d140636486c30d8e1bdc99e887d060a140419185250ec9528e15f86f4a9430884974549f8d224ffaa4ec22115bd526e0cf81e6a3831bcc11891c106c54be624e92f8a4531a5491454998dd20bd2a4bc6e727dd525608d87e90311524e0e2868f04c1524630e85d88bdb1a3c2f6475ba72a076c45988350611069e31681a70c0d1d5e3ad8149024a2f5c28383170ead1d6e07c80fb0eaf1d6c3ab86f4a91f0b5c0d6548da5160fb2a45c0fb01f21bd2a44c08301ae49b405780bf24f71084358927aa827050c08987170246142c16486f488d305741c980be88c30524287812488bb18dca09863c889f11a432e846085971174227867284630b2c1188362a90f04143ebc3270f621f5aa42c5f503bd520e3ff81dd04d602faa40c02f019e1eb2a3fc0cb005e010407687b70fa251f60b38106a6a3017402c805526a214a2247c3b707911226244848ea17f011402090be85371ee4411829aa49b1094926547b8db21b9c27254798cae1994232527b8d2a49eaa3bc60b1a8d51d63af863aa8e70fdc9af478f8d261166388878e8897112c22c8672a8e3086420b875f0c7903f607e86f4a8df03b4083546d8346072aa35c5e5039551a62f3863ca8cf0414004809ea8cb0c5418586f4a85f50bc083546185ae5182a31c085015d518602d805d0362042c3fd87d6a8bf0c040ce81e0a8bb020405c545b8de21b941905459810e038c0575457841e072aa1cd2ed2871515610881c8a60f00f49834011a606017c3ee8867023a00441f054538e2e4bcc2735451818e03148a2544f81a603247ee544d87fe3bbaa25cee31d2617d477a5449861e04a2a23c6e90de614728c4c405231151160ce81aca88709440e4544187b6140a139c57904e523ae39a88eaa87f037c059543d828a04a2a1dc6a903c6181aa1cc6a90ce550de042815ea86b022c0af427b81ae02ca139c58504f609caa19c6a526e550c641382dc84e735a41c88272a85f1f243ea542d8836111aa15d3030a5b222429653b98e6a4ee2a14c0f70249509e1588304a84b046c18254238446485aa10c6930f110b1e16386f4a7731c2c9dc540b8e2e1bd213dc58504f5501634993f787161e22841c6a521054fae354873d07d618029edc4170c7946a60d587030bb509ee13d91a8a747194c1ac51a98b3615bc2c193da84f746a49f585a50b36153c13d889925864b6c47893a311fe4fdc6ca8d4f0e4a4dcc352940aa7ef4b6c4788899258615bc2c1940527ee22443ce837116d94fde5b88d931a620dc49fb53a38ade1cd419d93ef0eca1bdc38393a31a0236545b793a71121506e1989417857e4a52a07c36b11c1486639a9218a8170e5c61653f78df24fdaa02cd030f3a33fa9d1d3a30f0a19fc67888911af94e8e9d1939b16614fae2a7839104f546a68d493eaa8071c3c3c451a985fe153c2c291a8a8030cec3828764a7ff1c441c48788a7d70e6405b53b9866a1d929cdc37106d62c5295bc33b27614a7615f833505e949ee1148672a4ef06ac16d52198e120cec3b242cd8e5e49ea13dc56f016e09cc6b4827b1a020ad41668d9523be155c329864b06b2489492951df856a4faa166c27304f602dc8d48d691a0215bc1cd8c2d04464adc25591df1a9d09ee05b8273072a36546b4856f0b0634bc20d855725b623fc92986a5072630b2139c56f235209cc166827a8f5f076c3d746d7906a1b5a13dc0b719d20ad45a9816106e2443c1a983a3074a0e844238845258643ec8719105255a4cf4479890101a2064c100827b1ad60e7c3ce925304d618fc14f92e32347207c41c832e84f70ad41cd92ef1832357c111872b0d46076c184818104f5309638a9276859b09cc1ca8d6b281609cc8d48b53016e0e546b58543059a4e6c69c4273816e09cc8d48c25234615bc3ce8b6d27b233fa8d1c0b70eda15bc0b08e511c9e150c94e91a3281e48628d1c70909621ccc9d8851d0dea0d2c8d1529d8eda3934a0893f125394d8e4118876984b02dc139856f184a160c3ce8d2d0836500c2ab4c2584e61db48d480b70a860b3461252198eda2d24a028b14859b150c2c187090ef612c439993b10a321d8428e834b0816048c0148017059a03bc90c9362a72723a49714e4d8a725032139c56f016e) (ReplayFast.packedGroup 6 0x83c0e35623882a14ae10b863c8a4f149c02d852aac43038c05954df8e2617ba312c3fb0d7218949a688751111132e26584df0de91f7635880be8023537c2944001808a13dc008800500021f7408e53cf838e4f3c0e4561f8cba1232b0ec6b10915586e2f381caabb70504aed561981c257d2b0bc0db24c1585633386710921584e16b810aac23038c22b9462ac1f195c3338260803f00f4071845500fa007c1ec5571842e55c2048c093012219caad7c0e9042e0ab22f4c0e32b5d114e22985e907b1583601581c882b318d40ac802cac171a1420d857108854c960a29324ac130ad4184931f25d15366a6c83c8a5771dec95d560781b6309a57bc2bf15ed581638291d8a7a34b8c15893d0ac071b7c373876491ef146c39988f70a3157feaff922cac030b041be922eabff1facafec90124a555de0a29577024a12fe25f8564aaef0514abb94290ad557ee0128029097a05742b555f986d20d4aafbc0df2beb021493655f38dce1b7c3b05175835645d2a37c12f28dd57c60a3830f024557be36c84e681fb03fc07e55ed887e05d4af4c0812bd157ae3198afb8d1a2beaaf4c0c30141092e1258672abcf112c05755e5876e0fc41e455e3803a005c0a7841300f95786204807cabbf4c0c44495dd8e9a14baaedc7530a5d5766433805eaa8b038caa255d7882a1a3c31e4269882e574a12fc25f0cbe09a2a29c021003a005c0139452abab1cfc31c55d382a65612162c2c5252957460b395cf832e519c3f654d9a9b214a2ae6c3e52b020f32ae5c5ff03d557264468528ab8f102c1f655c5838e53740e555c388b602baae0c0df015d56fe27681288bcb1c5c2f255bd81be49b2addc21900f956e6259856aab6f522c092431d862e0c7437a55b58fa256ce3f68196ab63020c06b80aeab5f115405755ad81de0492ad5d46301e20214926815eab53084c93e55a78966159aad2c0851e6951ce022947285df005c00e807c85c70bbc17186f4a8cf1f14a3340f382261c2407955a38e661cc41f655a1808a0edc94c559f85c6072aacec2190c71566e07f84b302c9566617588aeab2f021c0448672ab2b1434ac455938062065c3f687ef0fa24d7c0038106ab2314bc3d9c7b3065d563e2f383d8aab300c4aac558d810210f4051558b8b0a4782ac4c1492851561e06b926cab0b00dc06f807cab0711b423c8672ab032154430557f8d62554a3c7c38d0f1d11f623e84830ce555f602980550ea20cb43d9934caaf708e40515469882251a22f2c5e505f91ec63dc87b1064d55e602183f70bea1ee440381e0a6a704ec08393530a5155de28980fb024955d607b8bd6aae707cc0ce81b090af12c4299870909cd001642b9303000a0f82ab8c0e924a1238e4718f0aa7ef1a4c36e93f6aadf38e40b68da2aadb098413380e1015d55ae27b8e24aad3176c45088aca5274a4c46d556781164b4aaaec66b2ab9559619a94eeaac70124025945aaac355247398eaf05b237d2aafc0c51bbd5576133945704c9550e37786dd0786139a694c60b1a5154fea9f8edf07f23bba9bbd54326ee3a0aa22c2d92889556e09f81371c01556698195578faa041aaaac0d72aa7020c05f55519d5e05b46d8554f807600dc13354778cd61bc42e685d30dba099413094e928ed5536981875310760cbaa2bc5cd0ba6515aaa5c0d5018e377aa3bc2f70395350e2e685cf1a9a51dc6a15549aa9237e41698deeaa930b5416b8e76aa8f3a2c16a8df0aa8b115c057554383fe07e47375541806a00cc73c553f88020ff476b5321833a4c82a9ece3902d237aaa9dc0cb01a636eaa33c7d128cd54e601880351bf554c6a988db502ce37e2a98c1692a6154de00d8061015d54d617694eeaa67010c01f8dd0aa6305b46ce429b8d7a0a6aa97d52f1d5607d474c552f840607e4742492588122492a96c8a3108e4ba2a95c26f1bcd54a635e8ea6a9ff17342e794feaa4f04c409b8e1d2a423802a87c35302f61f8c42454ffa9fe543c5adc6130c3a2d6aa92cc6d0c1a31caa91c81900c653a2a90c14301de044aa77c5cd0ba653ba412d2431049547e75a8eb1087a36c2a8ec021015d546e7198e2b05ae37aaa8cc5d71cc1545e02280411c3154560108112aa271b94377851f08de1472a88d5110e9a1d3c75b55119d761d4477a550f8b9a173ca86cb650c1a2d72a85d2e92a13194c2ac55078b9a174c10981caaa0b12ac2aa49258b9e174428483ec853709bc14d49219242249403e491b9236247403e445188a2540e20683d8a9d300e4a7455019d06381416b8ebaa9ff17342e794fd96be2db43058b66a9f717342e7806700ca18daa7ccef71cda05aca758e531c0a018c40c54f7a9ee36fc0b38e02a9ef05ac0b78d9ca9eb49cc14c54f39dde1afc75554f182aa01f410a94f0a37b469c8de54f18422098a993c6e50dba105499354ef8422072aa76ce5b1caa0b5c6f64ee79dce3bcc27b8e20a9d7394c77b816b02de38146e194e981e2021496954e78b9a173ca72c07900ee18daa71c6dd0f0d538644c92c306a517b638a85eca5434a8429454df90ae2222a6ec68f2469536e0a4850f024d536642c8888a9af10ac24654d5841607aaa69c70f23b15346070926ca99f052c08954cd8c0e32e430054cb8be2084c91a54c98d2a099aa63c14f1031524637d9490a2fb3e5c8be82392369531606c9260a987))) (q (ReplayFast.packedGroup 6 0x5beeb7d83b4ae0308a414556ff8f4231f25f7c36917dd5bf6ad8828aadf701cc038834c848f091c1298672a53f4a7c1da56f9a6164e529fec59b27f94a2e116928aadef0de4b7856f58286049ab79c3732de3087c1489074a84f0c94a1356ef84460db404e829125d21ed4b2c56ed84465b9ab75c21f05220902b70d24311c15a26b708786a60b0ad43b896d32d124c12b39c5a3085659ccb5856e985da0ed2b73d2e926134c243c242db904e0b6ab72c21525355b8e03882aca86350c4476550985465422b70c6df0ac95b7e1b6962a8607076c422933d06055b76013815ca7eb23b44739339111e4fd2b6dd48b02555b6639081db272a1d3c18156d78c264cbe95f932f272954261149492a60b54241ac52818236163c98292810aa95b560ed9694a497194c327924b06b15b4e15a907cada3184c2fb56cf852243ca8abc36d044219f48ab56cd91620c82b65c677052246a4407c80f047d570604295c085c30acc17048a5835646a445282e0904b0acc11081ab25d2209417052518432039c92856c98d065b12b63d5ff25d15b161598367294206acaff54b78e361dbc2e2861d296d5b0e921889ead0f1dcc30d907d108a5a1c2ad56c18cce0992b23c4bd2c8e1592b5fc677114554b62e3952cad7b082415656bb8dba173445882f4871b1c44349838d0f115ae601d803905f55ade1f5873d0d525332b5acc750ab55ace38d869d23c9028e04080c3014549fe205851a8d5f1ddc357927ead63168c8cc56af8dba1e22b56c42108c55aae0b98f36ad5300f401d85f085bb040c16e56a7ab2e02c2b52c4032855455e8ab92e889e713cc99c56a3a69657a2b50c6b109195a7e5ea860b17b518063988600ad3b012c0268606ad37106c222569983b6232ab4bc19f03d15a5634d86130e3a17e21e5c87310a20f2ab42c5c72d095a4e038951cad2310acadc42cf805200ac167529da5924e52385c70b25395a3e212968eaa17223c921950aad1f12742cb86b1090d3e1e7c3843b1f095a3603c80770c795a2e4478558ad1321142ac96878c9e4ce2b28c6032ca2181ab42c72926715a0e35387370c0545c63569678a0fb1dcc449889926724b0c32883589fd345c47f4818720f959e62109678ad0300ec01b825eacff488c1aa51dd804a00a40ae516d893a456e2108464a2af1b4c45150ada3ba10f47c54ff1a28e3fc40c0909ca0eb027434482429ffb41347ca816722b53f9683b81871fc93f867f09075030e45727f3c17302ea456a7efcfe720f2061c8b64fbd9fbe42dc0c28fbc9fbf060c0c090009f773eec8ab9073030e3f7a7ddcffd215a06147dd567d845a0b041c18362acf7184c5b44fb9830a3ee2b3cc49d091959de6c88d7b0c1a361ab3ac61d1b1559ce373856cace305a40b68f1cacdf19dc30e85daacdb106c2ac566bab2e02ba789c16902da3c4aab6d56d010a099ab34c0e10165599e32b866508bd599687c901f02d6434a7ffcfff22b6060485a52d9804a4b62b31c05f10f2125a960d2c10ab159863058d8ea467199c33586712465597e0a48124acbb184c6bb565b813a52d291ad4cb0c7648d2b2cc67d0485595e20d865511464b0c44a835697eb2fd447c5655a5b6155ab29c08501615946205863cac9f088c15a81db060609d49568832a9331b64a4c4c9d84563272046c08d06c55936a24812902860bdab25c2b50956492c9df56498cfe1bfc2ed415b8856056ab23c431005912f625e842f0ac9498e2539262ac8b08b41305643ac7608c29c8c1db272258baa96c2230d461dcca965641843218f2b1fc6810b8a06ac10f8373117e202c910530d83b64c34b1ec60d2729165625c8594ac77008c013815ea413106c2b89208ac731dbc35282231146211c44a83590daa1562a5ac291043e52d41215637813a0dcc7b155698cee182cab4962eac6b08fcb19c81311e558c639581db261a58be3059394ac5b0accafc54a185660d9ca5055ff8e06211c4229369104e176c3a782daa2a301048a846258e9a1892ac9c1372b2556460a09590a873173ca1c415b8ef6056a853c5c7214d42962e390a480030fd400054d987f65362ad0c3f12b4155e60fc9578a8ef1964a3b4005808a0012a53c4c3294d521e09c9486834f1ba40d353e58ede4f92a0ac76f28294f0e02693c2a0df106c837547f8b2657fa916c5932459504e098947ea7cf03bca09475b8e561d6a9ebc57527ad47ae2c893e6a3cb16448f551dba3ca476a19fc659067d58ae15a94a0abb7100caed56138272584a00fc40d003d4c96024932495ef0cc457b557b819a55eaac6c0c92b1957ee21795faa88b07cca225527827e549aa3ec13728f952160fc9484a91f07f4a475475843251d2139c58b04e54bf639892fca3bf16448ef53238b2e4c8a610c0d51841586e109961aab9710548c64453881a114aa35c21328d5514e0879452ab3f0844acf55ad828656b2a34c21328d1563e208958eab0f0834ae554918cee5242aaec6592ab950ee39f943aa8bb030ca2e5443841e510aa28c0c928a1513e06a944ea893051ca24521f8b2e487a483c723120d237639188dc91b7082446d52bf8ee64afa461c039118555fe06b957ea937020cac35331840e526a38ac715266122c601d88b09ffb06040c18ffca08f059c8235629a552155a57cc2bf06622be2b13c73f0c0d4c3e10a930eac4b) (q (ReplayFast.packedGroup 6 0x5eae1ca8d9284eb1a8c13a562b8e4a58aabd4c3892b1535e6a698d2d04420db415992e9108e20442c2922124ea06ac6bc57a784420db43b8966d0d121b44b2b57a58702562ab6fc39119811e3e15a83532dbe0dc41b48bdd1b221e3c63d5581ab020f92bd1c6ad09215e8610782acaf3f1634255962b27460d6447c864d8c9a4dcabcec8e7111e59b2b50c4212d415e6e20383ec8adb12cc2b657998e4a164c9b9579782365822bcac72326e55e4e0f19626af231cac18152c586d24b12b5fc5c52d7d3fe636886c50d961b4c7fc578f84460d52bc6c5cf0b9a18e2bc5c4ab2d0d4dee1b786870442212447885750f0a1b24974427586a2076c9bd8274af131c5c99881e704160bd2bc3c21303915e167fb818121451b3644792150aae155432586cd26e55e0e2bb868525c55e06042802caeff0e2c8f0484b8daa1b34425861aaca31c5c01d803905f1180e30396510c055df61cc8cc2a4e308b41c19270aef7010c99057798daa1552bbad7750ab55dde2bb9202aeeb22643f5818eaee75be444a5771870e0bcabb7c36f15e55db635185f6aed7087c1b68354aed315ec212976908ce129cafa5769884a15ec22f576786fa0e7abb2c67108bd4b1e95692c6aebf5d7c4ee576387263072bb0c3930d855d7e10e8cbcaebb330c10e8d00aeb7494cbacd43317f14bee09e819725f60c9ababc52307d64c4ca1d812125d95d562ba837124bd5d4e3fc883aaea30dc498448818ee60ad408d872d1101400e08d9002ae9b163c8e5574b885615b2b28c40b042618f2a5dc6a9297556ee99881bf2ca14ff63d08d7aa5ef163497b5251a7fa362a67ec6130c1635fa67dc54319f31c243b24cf78d5a121a673c48719bb10241f64cd38856168c2b24c89811605724fcc3c309c127764ee8cfb13f25d2c67e49f98b3e27e2597c59b2b5927ee38983d7089e532c93149f9ae9a33f44ee8cfb13f227ec5978c8919f21e8c67b4c898a860b3439787090b7a16e43b2815124a1310e20a95ba965f5d3467e857919ce2cbc2c7916719b92cbe2bc8ce70b06334c20d89dd19f61a1459781610ade5d3467e855725b623c49718c430e2e3222ba7c54327f132268b386192332337467c86e90e761be464493f302360d94b26906aae9b277467d974b8f3e33da4eec5851712534c32b869319a65d2c3dd8ce713ba33f42c88ce7165e05845cfc573224d27766738cf713ba33742c784ab173e334c597809d19ce05842b997491e8a1afcb3490f8ae9315ccba4574b8b162e243498b9f29a6334c33a8cf70b0a166c2cb8cdd19ce12ac3888b2f02c202742b9906f1e8a1afcb9d57498d12027483751bf896646fa978c33b0e6a1d9290fc4b125e112e625c921ea64307cc99057478252048c399948aae8b0fd498157438e0a1e1aba0c40f007a011c06d930eae7f0954b0c573d82962062b9dc0b10166594cb34943f004201c40899664a48b02743449244846702c4b29823306c55ce6010807102255cde1b9937eae6b0fec1ff960aa85b15cca1656fdadfa0992b99c4e3096a0f62b98c0ed2ab15cbe20d88a2ae5b21b4b0556bb8de25aea7f3c1671fcd190e2cd8642aa130e1ca8451a98d0646a2a3ac41728e9567e0d1959ea7a31c049e8572b80e618f29bfc683235206ac9bf5729826e5562b93c60d1af94c2698493be86070ad41818350ad1316642be97270f0e5a2436c8665295d5c9e2cc86570cba52bc3738564ae4b195c4ee57238b3a2772a4ec6650ac94ce6111949c8ca3224c44c93392586194497454a9841e0ed2636c6130c1a31b222cc69108b11c4638894a8ad531a14901468b8d165aa2b90d223257d5c7e3da922088b30e2422c4351856a0d42b8ec64f0ab5148e39e8522ae370ee41ec53a3a446109c9d154dd8e26537256fcadf053142be30490aeae33219c1f142dd8e2e138427283d305b95c5e0b49018ae2b139427497138a820f629d1d3a30ab55c461e185deae1710acb84c5970ad90b6e37d82b5064a06aca50836705b62112a49c773044219f44514b87881e13a230fc11b1a790b76088807c843b2e1c3ce87a105ba1c8415a834f16de2adc55d92491ad25c2c6979709277e5b7c1ac92bf274e2f7c10e86470c9a194c1138225185a0a8c34a949304c235ec0d486fb0b22477c9b9855b11fa12bc25693690bd6176c2ef88530c3e0f22b84c79d0f421c84961962b1202353c9fe8d870d425c22b87c6fb0d02176ab86c2b504420d62b85c41b0ae616448ef8556ae1316449b957078a62166c2dc56c58b164dca5c3c2dd2b151e4e2c98d3c85bb1e743d082dd06ca1c849249705170e58ac6a784b10a62166ca5c87931b0d58ae961890110924b6c255858d26e6192c2ad4b8786ca4efa3c9c6a123c9190e258853129710b763d0838905ba1bec37e858524ea31b216ec38b2492190c36884a907121e841b282b5170e0c94a6985850e1e2e2493a86750f262f142558bbb06a614c442284e5104e0b723c9c7a10ee60884b1596c5109235645ae87931a412e1e3b98b15170e318ca698b89044258ac629867510921e4e2b9841b2cae4b6c3c985568c871c841b282b50c860e243d0970929a6161493a970b178a2bb4b838bb0ae171e84b1596c5109235645ae8d2125b659b2b84cb1518c6534c6299707a0fa59b62b9966c8a470fac29157058f4235a2b81c7a11789) (ReplayFast.packedGroup 6 0x1dc40c8e52acbb1df4a809082a54b14949dc92a4aaef0e1c0e452a58652149437786f10b9a174c2e886dd2aee4a9417c82f709ca0e1c2c181c92c8f01ec1ec55778b9e173431992a707a2174c36e945b072e236ca8881e918663aac103829115ee2f92952c5cf0b9a18cc29292a70652136c77b877d2ac600f41e886692a2243c4a7585751cda35bc21b9576907f034497d432987a21e8c952833105a2149495382ff2c8e3b7c75d83fb02820ca441f888d0a5d591e95285250b9a173c9dc8632aa831d9431952a58a4a4a9caa092a4aafb516c1cb9646aa83149437286ef0de2173436e94ef05fa0c84a9084e6a54f0f4436e8609254e56a2952d5410a4a0bfc37285cd0b9e1b74b2e87650c663aec741951103fa2b4c76f814107f655f4952565d8efa0f4437785cd0b9e1b7419d8633210643c41bb84e71da656647295529aa523bdab23c20d04d9589e2e685cf2c3f01d40398636ab53173cad455fd8b9a173cb4f55a9ab521874af0c60b1b1956a62e685cf2cba3602a95c66b0cb2173c2e9952a849f17342e9824f2b4f083c0e4556783562f82a95d29328b550c674085d71db54ca620784e4a3370024a3e44858b1e4fca1e8c5cd1afa173c6c4866b0cb2174c24283d10722340c8cd83b5066e0cc4a9581cb2651466ea1883d10722340c2e68d7d0b9e362437286590dba0e9c3c487631b2a0034306919b1da554ae191833b0662003463f86fb0c1a0d9c159937ea863173c2e68633090a0f4419d935b8b9e173431986e50dba0ed43b28417234d0f462e786e50cc219a437885cd0ba21b741e8863329ce0cec1cb91830eca0c8420b863700e650c49ad81212b8e122c2d58490a86302fc010935b8a7204921e8c3a1090a17346be8abf0b9e362437285d30dba50c49ad807b0812104c1cb83a303d254bc3b1800d0c1a3aec7368ee91dde3aac09e83d0a8631b9436e8767280f544400653ed81ee559a9add35b27da0e5c13653eda6b617346be8ac51582173c6c486e50cc219a437886dd06420e5c1d18149185e1d8c03e800d0c1a3aac98a80dd1ca65624aca850f090d4d6e1b285cd1afa173c6c486e50dba01cc1cb8391074630bc68187630d46088c006871d0c1a3aac9ad931524c2394a9adc1d10bf259fc4564485874a12128c1c6e50b9a173c36e8633041a460a242c19126b6173437286f10b9e1b741c893ed1a060034a039431090a0bd40df9183a30618da242c6e50cd6173432c85cf2a0e098424291a6a86318242e68d7d0ba62f84bc386830e1631fc381956105660d9c08188a4a80f06449ad93ed001a1b9436e8762a7db0e4468185cd1afa173c6c486590dba1d14306863327933b4c3c4919b1b294d6e2e68d7d0b9e3624335865906760cc4319800d29de31fc3068e831cda06ac1d783b3265309845f05315aa563a6295ec6a907d6589a943c21f2d95497620a978ca37b12c4298870f250d467e6418c710c1a31e2878cb750f462dda841cc850f46320a801c79d0f3e00326b3c4132629203640688149a9b195cb0f4a17929e0dcc4e04a0fa8621e12501c16102ba12cc01196468317011c0268d4d141e150c50484890b62280c3d08a170d5a09dc24886d90315283e5078d670f46280a6c8c49d0911361621597a29af31a9c39b969c9a9b167c50b85431a9a28226b3c543141135363d08a029a5b1024209848699ff0cec39a925d2379330601d95a898f7082c0f34c2b8212003c0d84bdd893a113a5b6c09d1a612ad62bc95a695670a8c13148e98d2a4be23f4c41d0ab51e3e07793ec8d0f0134af04653870223120c7c2b5200500365b692491ace003467f818f18f6364c2c897a91b2207961b88575280d003600696de831f003466081e51b22063c1c88cfe83cb2db45c4869317ba35e4bd28cfe831f0acc6c992491ace0dac44892c31202364c0068cc12492359c2c8818f1856194c9b9979f0d420792329c00d1982364c391872503cb36140f28d4c831f364c9248d670b221e54a198d850e4a190c6a6400d9b2649246b38591001a35340c78cff23be0ad43218d850d42494c47c922306b2194c2ab856f0f1e2db20c7c393031d0ae620d9328831f364c39392491ace1644615943311f223a4213800d1a9a166c17f82b9031e2db4b1d96b71b0a07bc0ed86872b163642343d2491ace364c2c885750aae467c20d85831a59063e118818e85730d941c0837d06fe364463d8bdd16da1a1c38085750f09063e61582ff2d6e36140f781db21e1003608d92491ace12ac6c98591001a063cbba87eb0c9657f2006c2b9023649246b384ab1b261c9c2c880b50fd2156c449889925b621f43f588ff2792140c9169373027e031435083f5001a1f361f1885f110614ba006c3f5001a02e43e688870a5d1fa615c8c2b0d62046c9248d670956364c39385910832192c20d92531a5a23ec24e887d26b50ae608d92491ace12ac6c987270b222ad455986a5286623ec47c88ff10fa109c3f493c90a060fd415c81db03a651fc2ad818f018a04fc20e971900bd0ae66c992491ace2ad4559811b0e4e1644a1988fb267a0c2415c82b7095621f418392bd0a064f241fa88ff0fd223e421386a528fe156c0c780c50ca6107420f90830bd608043d64d93a492359c6c997ab19fe0e6466082b522ce52c41cd8d4d1b0a30ac255858f03b65eb69d1882f2799))))) (q (q (q (ReplayFast.packedGroup 6 0x5bf49ad8762a9cf3abc72d81692aa253a46fa53c98b9e2dac378866b06c61d5419486dd06020c9463c93410f1e53a470a8e0902da36829a7c5cf0ba60ca40f787550cd61bc4743934f07460eac74583631cae585c6e893c903022dd470681690f1e37c29e4ce570eaa0ca437286dd0eca55d40c08e0ca69f1d143a787511d325ebc74952a58de219ac1b187550dba2c6c9a0895729d1362616895232a8d33fe70a83011d15237e194826b073d22861b88b6a8eab0e9c1d094e719fe3b4c36e86590f124f242928323065219ac2e685cf1d5636241a28341254a09840d4934f1afa365400686ff2c92228446f8cc528321d529a7c6590cd60984a9a82650682055437785cd0dba53cc2d8801f09d14a962e685d303923a0c11b97d117c13626a738cff1d560e8476983292f823a6436e86590f1219ac2e685cf29de3a0c13082372cfe2f6c5cc839303b62df267fc3a106525f0433585cd0cb2173c67f92a5074e5c9c6c48cc5068a076ca778e6f04c2559a952c3a719fe1b7432c83a10f1219ac2e685d32e4e5f546178349068a0e4c0e58c7f1a0609841b595671ced33fe36e865907421e249e481550cd617342e995a919fe0d241a281cb2fa659741c992a504c24d3c35d8e9ea54b4a942e985cd03961b7432c878919fe0a8c15395fd269e39dc35c81ab1d8a104c54b57d3ab520d1495285d30b9a0d240e586dd0cb20e843c48cff074e19ac32c82612bfa5f4c1ba8e9eafab33fc6ca57d3852257f2b2ec5cd0b9e30a4617860b18454f261d093c929ce1b7437287612e4e0ca4be08e990cb2173c3c4965d2dfa1e8c6c78ccb03b630d2b7ecd8d1992076c619565da9ce3b4c19497c107265ee4b2e85832dfa5f465f287a317cd5bf6330866b0cb20a8cb7e565da9ce3b4c37786dd09ca3bdca9a87832cba2f9a9e4d4e70dba1b943b0972706525f0474c86590b9e362466281db185e0e4c68183a127915f3e0b38dc2af9b43c45b857cb8c163b4abe2d7c51cc55c9ead485cd0b9e0034b938d88a89b513420184011dd55136a268ef4af930fdc1fa8ef488a317342e88450af8f3bbc2fa8e90af8b395c2fa8e6caf870ff42018ed8af83173c2e994d493d327a455881db134d33fe2e685cf19fd0f461e88e6caf7f4764059551da4de160ca8e54e78742539aa7dc6591711539e1d397bd068a541c2e685cf25561054a7d96270432539c983866b0cb21b743c482612f7e5f0474f8ec51cee1afcab3cd7d2ace31fabe0c5cd2cfe4d3c73e8e710d7e3652bdfc3450dde19ac378836310321daabdec5cf0b9a18cabddd7b917ce2bcc1b88ba6af735ee46848379166d5ee61b7836d16ed5edea8d97b58afa0582bd9c81304895ec68d496c329415ebe20b976aaf57389cbd1c1671bd55dae10b978cae3317342e995a6acff4d3cb3f8c84a69f4d3c1ba836f189518e62e685cf043218e2b6fcdb51d7e10f47624639882218e2b65cda71cb208e472a569f990a2c6c2ba8c68acc3381c6e481811c4d55f67158e2f0472368aa95c1fd040239c2a8cc6e50dba1d92a7cc45507b14c562e785d10a1e0fb2953c58307b115ae2e785d311b6516a1e8d5191ca90ca636e83d1065218242b54cffacc2360a194c65917120ca456c92a719fe0b44b4f83d10dba0e446849315074a0e8c9b694f31b2e54445bb85b129f14c5619492a719fe3b4c1b48b76a54f5a7c2e785cd254e18ca67fd31519fe5a7c37886dd2a5655f417b552b8de217342e986dd070e5e1cabe82f899ff173c2e6863306520f4432c86dd190a4fdc1c89401171a312c67f87890f0e08841b284d1072e0e9458d8bf12ed60a444238df31cb220440b39658a62b4c541d1952b27ee4c541c48b8d07a23aac148839717e154ae98a832907a232141c38be72d960ca45bb8ad92d3e558c37886dd0762093c9b68e6d05f2365ca7584d12a214c56b4f956306521bc436e96af15b2321417b82f52dbe06fc98a952b0556050c03e95ad26da365c29b9510a62b0ca43358ad92d3e558c37286f10cb2173c2e98eab04ca0e5c0f48c3506424c54077808325a55b7e36e969f0de20bd419483d10b9a174c5f381c9041e5b2e1cb8eab052230d2b57c6592d5d5a7e19483d10b9a19642e786dd06760cc431995a92d3e32143c493f7171a53bc74186dd075a53cc75582391b864764b10569f8742173c2e6833b0c660f44ad4833129de3a0c19486590dba59743c4967f9b0606ac5f3565d8cd619641d38260a54b17342e792a4aafb55f42e785cd0c664adcad6456ba6da56a2194c56b06524a9e3728cfaa54b31c43058c7886530ca41e886690dde17342e786332b523bd495387a3254a39b42d985ad1dee15942ba8d6ea54b56a495252a78efa43c41e8456b86521df41e885cd0b9e0cec31995a91dea43c4ad4856b1cda1e8c952c5cf0ba2150429883ed0cc219a456a8ad129d616942d884868ad70ecc2db94f286530f442e685cf0a4a4a9c19492a5066e0cec19883390c6659fc01e85cd0ba215ac03a819b07b2160ca7c456b8cd21bbcb2e8e0509b622bc9378ef70ad60bbc2bb857507a63472b2ec6ef0dba040cb2e858309c959fe3be90f0acbb394ca318dc302e6059c76983af1cd94a9629286e50dba1d9495283290a4a4a9c1e886ef0b9a173c2e985d10dba18ccb3f84e52cba160cb2381caacff5484a2d839704da) (ReplayFast.packedGroup 6 0x1b743aa87632f9a2354a7541019142269c149810117b62fb41c98c710cd6198414993bb134e22843aa83290de21b741c782f90f1e2df2638c8a1074a0a4c1c989a702022f6c5f683650cd6173432c838704c6312c63895b10cfe1bfc9df92c311e61e14991969e97db0d942e681a907260e944e38bed070e312c63896492d864efa5f6c7550dca17342e986dd039a5e1c17887631cda526c70297cf2f992f6e0808293134e22841b285cf1b1e32143958393070e34245bb8be7056a0884974884726162fb4a4d8bdb2afa368c1d282f12f552f6e45089a70526173c6c7872b06ca040464283931a120ad41c38be704424ba4423930b17b62fb62e68d830b9e363c330866b051607445f68d9497b7269c0808c8511420a4c1c9816106ca342415a838717ce0884974884710222ddc335866127761d5437886dd15660be40d492211a6e0e94991410185a219ac330829327761d5419485cf0ba60404a908b7d051607ac6ec80771032271c7294b7d95660a1c5ed4ab38072174c2e8808b01e200b2080cb7d05a219ac3308293277622843aa85cd0ba63a14080807700d6072ca8d93ed06ba2acc7054e858eaa0ca4330866b0b9e0a2c9348dd9138e5402080cb7d05a219ac3308293277622843aa83290dde1bc47458e8502520404748835d1c17339408d8e111c160b5c6f44e9186521b9437886eb0b9a173c2e986dd24d2541c0e5807b06ba4f0c4ee8ce5023633fa745c5cf02463a2c01d926925a6022c5ed4e8baa360d746444e8596fa0b4414987550dca1b7455995070726271c3b18ebb064a341a559c2d1134e22843aa866b0cb2546c1ae8161071e2acc2d0857b2b6139be33c867f1af9308e2e685cf00da18da5bec7550dca33ec4e3834f0b9a173c319924902c2394a557c3250019271e3aa86e50dba18243b1972685272284194829306fe0e7a46fc2212dcd0a4e14985cf0ba60ca40f788df0eaa1b942e686dd155e2fc44e38e731cde0c941808c330eca382c0a4853902512abe45083292ecd0a4e46f8b7d134e30d42e68c230cfe1bfc45083650cb2174c0d481cd06fa301c58382b504425b9c974856f0aea15dc4238c1f181e4da414997112ed1269e4508389134d271e61181ab16f9269e55787551142196436e87870b9a271c1c085cf134e1d1431997271d75271e45086590dba0e044e38786955f196436e878711420e0445089c7064a269e1d185d327ee17340e6875506521b94330866b0dba0e7c5578dd90516526c4d38be50eca1344bdb4e1582ce36a26ecc5cf0ba6362610681ea955f1d5437285cd0dba1d8c6838d8117ca5c9cbd849c791424fdc46f83290cc219ac2e785d30dba2fc41d189c729360a2c0f580732f7d271e9fb8b8d0ba617340e689a7af6a55f2450c6dd0cb2237c45089a70f12271a4f4c39317e1271e3aa83290de21b746c48e15138e1e3c17b49c7955e362470a83291d0a3a7c4e380d11cbe05144f48122938f1d547578aaf1b1238547428e9f0402173463886e50dba271c40f829f0c163b4c35f908326b63b142db8764938f1d547578e851d3e0804194878f1bf204e44e389c30b9a20e43e98dd926be0cbc76983ef0e8a5e34084807701d6048a742c5cd18e21d541d5935b2f9631fa6ecc9c318e2183c9af4d89955e1d5475783290dca1bc42e685cf0ba61b741808e8b03d649a410682f51da61d8c8cf4aaf8eaa0ca42e785d305a22abc74581eb24d201dcab088191c712abe3aa8eaf05a20ca42e685d3060238544f4812300ee050c0e59548934f269c46f96af155e0e4c6bbcab1190a312c1b88b1a95632ac41bb83691a112ac65bb836b166d2abe61a8bf106ee2c1a4d3c8df0eaa1bc436e82f5134e1b7432c8aaf156235dc1b8836d0f122f9a6bbcd7716fa0de4bd48c349aef1b7432c8393174e1e24bdc4ab195622cdc1c98b0699ff383471285f51c312ac6557976f0dba19643c48b76955f0ca42e786dd0eaa1bc417a926905ee5944330866b0cb2174c2e893f7037e2abc132947706c62ac41458083021e00b25edce2d1c0e0c047194ab1986a301c1b88b06955f4fdc3aa86e50dba0a8c1558c35185e1e8c61993550ec9269e19485cf24d2198433585cd0ba6019402389a703920a8c14548a18b9e5abc6c788df18521d5419486f10dba22847578aaf15620bdcb5d878f19fd2ac62e78bdb0b9a35dc2e981cd26f231e2557c5cf0eaa3abc5578ab10652198433586590ba61744151826104ca49a4745828b0602020c70a802d13d303dc71c48a18b9e0e4c45089dc91bf173c2e9832904d607bc3aa866b0de2196436e88df269e27a47428dd90f123a2c1da8363254a4f241328d890b6e16cc7488e950d7e1e0c6ca4d898eaa3a1c378866b06c6362437286dd0eca3a4c3a88ad5190653a49a053c98eaa3a1c37286dd2bee36ac11d817902e63a546f884d10eca3a4c3a88be4a54b1bc433583631d163a143aa8e870cb24f241328d8925494f26afb8af3047636aa6ecc35d1c5927a69a788df0b9a173c2e981db1aee27a41ae837d06fe31e40e68bdb035638aa4f4c5cf065209ac4f487550cd61bc432c86dd0f120ed41b18d8f298a2dac9e48e9f04de37629e4c7550de2173c36e837706f231e45ed82f5037e51da9a7c8df04d61d5419486e50cd61bc42e786dd269e27a40ed83a307560d8c5b594e72792)) (q (ReplayFast.packedGroup 6 0x9fc41d87d5123a001c6ed803f0f6e49ac0048e7905f20b5c0828e3d01d6003c0d681b1013e36dc11c8ea11626000c1958e9127f9027e2e985d1006e5e02004c60f1dae2474018882103ba3ac409c80071bb600fc3db87c504fe1f5402481030cc219ac2e685d30ba200ec9bc8ea105360b4408280eb001200b471e80851b6e027c11a978711623b7c746828b0d7a09bc580429b83ba040c9bc8ea1007e3ac409c80310b9a174c17e9507039a3a3476f82350535001e02480071cf200ec9f68e3c800f09fc3ea8b111d42183c76b891d104201240ee8eb1027200c416b81051c7a001c00793ed0f6e00dc9358db7047206b2588ce3d12470a04b0b491d81aa034ca758ea084ff183c76b87f9123a035406480ad1d42376c746826d841209fc136491d8062183c76b882103ba3ac409c930300863a3400381dd1d62173448e82fd1cf20b5c491491d82061bc42e786dd05a20be4a4382ff24d120861f783ff07e64f0c76c460f9c7a0774758860f05a20b5c73c95071239183e0ee81030de21b745f68db70c1e39e417c88211d7e557411e8ae09043077408186f10dba183c17c8bed104239841d88e791b6e19ac32c8ea104c608e4570460f904239845f68db724ba07747588e0b027200c42e685cf0ba64a5ca8381cd05fa3b7c11a8e8d28ce010c3db8b130c1e2c4294bc1dd0de2040c36e82f710420e94730525d819a0eac7504bed82061bbc36e8bec9043208406580c51b6e376c01b804708ee4fb4745cedd0306385a705c5cd0b9e07c41028edf082a18da410c1dd1d6204e4410819697db5844274482183ba3ac409c8103006217342e787ed0fde1fc43e888391042271c73c93791d4208045f682d1020a0cbc00387450e9e4d7c76f83ef252d2fb60ee8eb102064de47508201027200c42e685d32a0e073417e8edf046a3a34a3982991daa09bc2398dda938f1fb43e89612923b1b9436e8edf0ec653fa0eece0b0f8a4d6c0ee8ea1075239849e480d11d16247470587c526b6077475083a91cc24f240688e8b1dbe3a8435d8945128253fc9939254923b198433585cf0432497420a89c7067649545f693bb127a249c74681db1239511610194729d17038c06e8db71bb65114040809e83bb3a2c0ee93c99c7a4d6c0b3816b1b6e584476d4e8b9c7a382c3e885cd0ba63a2c6db8037010a510cb9f8e791d7e0b641d98e61026e041407580ed25a6012470b4e8b9c161f14aa88e8b1bb6020404f82352e324f2473c4e8baaa2548c7058e8b1cf20ecc730813728ce4f2611e93c8aaa3032c0ee554985024982a91c2d129de39e416c93c8a6b70e9c7508e851d1a00c40218e0b24d602b40fa83a91cc204dc76b935b0d7e4d72a2dc43f014d51560ba8e3d28c636daa22c5cd0ba608d411c94551cf14f261d68ebe9d17011c10a8e0b0b9a174c01d94ef0392510c17482d1046a36dc75f817328ce04bc71e93ed1c2d02b676b85cd0ba6035406480cf1d42376c6db80ad28863a2c75f8e79046a51129adc3ef26b5382e7058e85861a5f02705ce8d2792385c0978e850062010c70587b7074e516c7504e0b9c2e0fbc9ad8e0b28ee3b7c1fb8ed508de11cc76e81871bb551de10c875f24b9382e1f786e50de21bac2e786dd1db20fd4a898e0aa6b717342e7935b1dad4f269e483a71d414f269e4945b81a2516a9e4ce8d03ea010c01893c928ee1eda9e4c5cd0b9e0fbc9e492ab1dbd546eace8edea8ef04dca2dc3a91cc14d6e1ff953f1db21d7cace429f81aa1afc14f4e858b9a174c02a81f303ea39e4750824f28863a146db52a5808607e43db4e859d7e05cc3f6819703bb0ecc73040039bf60bfc4d38e8d0de2173c36e832300064de40ed8e7905f20b5c589400383ee010c2e685d326b6516ca3b8e852a36548c73092a5065620dc41d87ff03ba000c0ce93031cf2510c6db80c32a8f376c0239539956638f2a91d4772a363a14a2d81f7008617342e9832d106e20ec3ff81dd000606749818e790196510c6db551b827a53ae1d58e60a8ef4d6c17f83010f1e385aa2dd35b0646074437285cd0b9e1b7474294771c2e516c18094eb1dbe1d8c659860f197553ae1f794e78b9a173c8d3547787de00e437286dd0092050c9e48edf2ed655c4a738764a6b70c8c2e685cf26f24d6c1808e1728ee0fbc9e491a71dbd539e98a8ed707e63b52a3bc32326f20eac73094771bf639e416b81392a7207dc021930310763a141975477818a032c6ed8db728af0a0404180c1017d4ff63068edea7930fbcbe183f727874c5476a53798de21b7412782f728ad4d6e6fd813903ee39e40ce82d703ba1ffc9a7c837064d4a9616894571cf20b4c757c3b11d7d3a167428e918e8a5dac20b87511db13a2e04194d09d0b1d3c76f40ad810602b2705d3c31da937260fb830103b9331606280d11ba531c680193fd1afd308e106925c97db0cecbe04bdb8dca1b748c1876296fb1834305800c938f01bc61147558d760032194c1811b91040608086e50eaa33ea080c3290202196436e8b7d0652040466489c719960ca42e68101196e4fdc1c48381173230fcb648c9096fb1e2466589c78652228666487a31989040608083a31141269e2e785d3041207aa149d65113890406335866105264eec4d388a10652173c2e9810105160e4c1d289c703d637646f3806d1cda06147298ef90dca) (q (ReplayFast.packedGroup 6 0x385a3fcc04500863a3a3e4c13f0eab04f475b432b806600bc6d4410981a6557a052c031006637ba004cef52ad63ba2003c00700061bbc36e80091b9a011c084840d08a236dc06e832b014a20843e48e6d007a1b9433586590dba1354a788e5b0ec64de43a787551cb11f2673686e50b9a174c36e81c92e32084472c8e5b0ec61aec5ec40a582120cac736840d01ba36dc37286f10dba39546ec84d51bda22f405296cb2e82396c3b194ed05f21d3c58b40a589aa37b42e685d107b210cc6d3803d1c321f543e487f9014e0294066800b1cb2523cba08e5a9c3337b4023866b0cb2173ca3796131c12396c98a814929e24a24be28aea9bb3042422886ef0dba2082195c4510dde1b74195882189ca02b471347d384324a6a2a4c2f12a0d0cae6db840d29ce0cac6d38e59019a17342e883d908661354a3b8ded1cb622f409c80a70f8e1f4c08582d12a0e53b2195c5cd0ba608d4bc396ca8213011c01e86690b9a19642e785d30ba23994084832b08225ef475f83d90a6615243af84d5099a462472d8ded08ca398c948813901ae020c022807d005a469c0f880eb1cb20354aac432b82123994023803d0dca19a432c85d30ba21b7473688210d72135420784cd1bda38e423280d7010600b4075832b1cb25d0472d876317b31d3c006432b8866399473684010b9e035424d88730fa6041ca37812d0272382403e8e5b262a082cbe28b6482133994023803d0cd219642e985d1065639b441084010d7213542668ded1c7239a423281770866020c7138e5f005a4fb4b9f80eb1c12396409780d5008204245ec432b9cca19a42e686590b9e174420897bd07b23afc26a84cd0a661d7c6f68e6908ca462472d803102ee035ca4d8e63252204e47138e5f046a01143de973f23063954a768e591cae035499040098006386419580090cc2000c2d486690b9a174475848058b9a174471e40099daa20140048e90900b16e406c88050012020ca4d80bf0b2e37641c981609bb30a8c9de8dd91bb600341d495109bb71ae4a7948058cb21b7433486ef0b9a174423283d92e2a104405693bd1dae376c6dd8dbd100a370a6edc1791bb53b5e9de8eed1dee20147784e198006386476ac5b70cc219a42e785ad0a6246242434e198006386475fc5cd082239e637285cf0dba39e4bde4e1980064ef41958ebf29f616a4a7f8ef71c3254441d983af29e63b4c3c18b6e9c332dcc2cf8e189d7f198433485cd0ba216e4758c4871d5f1014953432b8656000a750c00d0f3e354a748cde7277a37844028dde9c171d340064dfb929a087449340078006173432c85d11bf610342288db7000d37ee05a80030cc219a42e78e0b1bf53a3632c916c9d1704bcb984e79a5561d92730c3112f8138f620892a69c731bbc2e685d10dba4ca41ec4e19a006040270bc4f72541382e8c4859b091937ee05a86610cd2122a004c6e50b9a173c20880089bb70e9471c4dd99c8236de2e685d1081a53e25f6cee717da13c427a8e1897db3b8c27e8e1c96230514a144ab38b9a1744042845b26ea570a48ec04901ee027a45ec5cd0ba2103422883d91cd211540ba8da6821300c42e685d30fa64d7c08481f103f60b440e58e54904339b47338e650dca1b7441045158cc219a4246432b8b9a1744206849d07b1001e8b683d880071984334800700060cac28a8e610b6e123228ac0031bb60cac0c28edc865738f40018ddb000e16b4aca8e610302385a001c047000654e46fd4007823a38f40038e610b523b740018dfb0cd203c40568ddb237e058419581871c2d0cae0a583910245001e0018dfb0dca17342e784d11db2001c1f784031dbe002631992ab19f5001e71e80091dae169c0038edc8013000c6fd8e3d09a2002424980031bf602b46ed80c51db206442e085150656385a410c761100b1d344104515800637ec0568ddb007e173c2e98049028650a4a7484ed0a2a36dc4028ed5005e220c950885f0f960f9ca2e81f104d607540f48e8c90431ae400648058b9a173c29385290e8a1d443a683ef2a363ac2004c003001237ea3edc6e50dde0124026851e8c1f011ca0f432b800637ec0c09546853704cc1808dc9065a201441d427f88ae58820eec65929c506b698a84e0823b1bbc36e84e0815b011c559400f8b9e1744bcd4009827e134476c4007800637ec01c8183030a385c6ed804927d9000e0038003001239840b48ebf02d63b6c71e80ad1b6e0d7445e88d501ee3a2a004c0091d42077475886e50dba003c0568db701be001c00186690dde196476d817728aa3afc71e845f06ba16bc2b28160815b001c001816702e639841d28ebe801f16d42d98ed71db21d9435f8751001900260038003001236dc0b381731d5e3982004c3ab000e000c7308e3d02d25cfc75f400783ba3ac4081820103fa3a849bc8e788007183c76b81dd1d6204e40018e1701da00246db800f020a1f5400387f901aa02b47508e8d0ad6269a007c1dd1d6217342e982d105ae0b5473c8ebf04b20732004c0031c2e03b4020860f1dae07747588139020600c42e685d3019e001c08282d105ae39e49bc9507039a3a8476f953f046a1af4420400781da010476b81dd1d6204e401885cf0ba21f3c3ea87db26060fbca9f83f31daa0fb4276811d05fe0c046ec8e8c8007183c76b81dd1d6204e408180310de2173c36e80491042) (ReplayFast.packedGroup 6 0x4c7205ec007001605bc37786dd00063afc20684e51c9202b46f1808102da3b34acc8eb9019617342e883d90866539c61185491d4e3a54a958e8104de08e456f957a8173002c37786dd00063afc20684e50ba23ac4003803d0ba636f46df813f02e2368c6da80ad01e256646cd8db1007e031410594e71846152405e8daf1b5654ac032807704de00b440c807f05a25ef43a2832f106e1f2c05c420b9b6236f437285cd0b9e1b746e1876708061d4c102931d03d72a7c5be8a86817b5464bc6400b9d7e000c206800b0b9a39e2005c5cd0ba2000c75f840d07b2129c0058007041604fc2e685d100063afc20683d908661bbc36e84e51d621b942e785d30656385c19e81eb2f8207c43b3925d117a02f4a8991891bb2545c71580ad22d902f636e800b067a173c2e981eb00ee1bbc05e84e4867b0cac37786dd09ca3ac419e8daf1c322bf219ed52f000e3ac470b800b041604fc2e685d100063afc20683d908661bbc36e84e5007a173c2e9802f0f1e544c8c48dd90ff21edc84b87c5046a0284af4807f067a4b4c08780f1039a55f219ec5cd0ba6019402381c910410cae005820b1d6217342e789a7067a012402687db127a24dc4988cff001213dc308832b1b710cf600589a70dde1b740018ebf081a13942e685d107b23ac401e86e5126a0cac92e96e50ecd0cae00589a7000e082c09f85cd0ba2000c75f840d07b210cc37786dd09ca3ac42e7802f01961e3ca8991891bb21fe43db90970f8a08d4af49719104202b476b400b80063afc20685cd0ba20f647588007007a173c2e98e8f0f860cac253833d24ba032c00588db117b53fc755400b800600f475f840d0b9a17441ec8e8f12960cac003820b027e3ac419e925d005e22f4239918300163a449a548bd800e3ac475f85cd0ba2000c20683d904163a3c01e832b067a4974017894b027e37643fc893b26be1f1c005432b9d1e1bbc36e8ebf09ca012400e80632ac622f4a9a832a80173a3c17f8007041604fc2e685d100063afc20683d908663ac401e85cf067a497400580a1231201fca89812125a5252e37786dd09ca17342e981f126ee54bca9a81cb0ad6012407482dc801700bc05095e90016379c6e895791bb924d637785cd0ba624d249dce8f05fe001c105813f0b9a17440018ebf081a0f6421986ef0dba1394758803d0ba6011c06e833d24ba032c49d893583e24ddc16e81ca867b1b9436e833c8f873a3c17f8007041604fc2e685d100063afc20683d908661bbc36e84e51d6200f437280d11dc61f0c02380dd08e6376449a87f91276497419ec33d0ecd24ee056802f26be1eb43e380a100fe002ca418e2c926b3a3c2e780031d7e1f0c2398dd90dde1b7420684e5015a3b8c00380d1041604fc2e685d107b210cc75891a724ba38ac02289351276252c3068ee89c57173484b8235047222c471547c38dde1b740018ebf081a13947478ee3000e0344105813f0b9a17441ec84331d621f0c8c191a724ba3a448b6525da9fe370a8d3c6e50dba3a143b351838b9a173c01f89351276379c30589429d23100c7488de6a2db00bc2e6935f212e1f1c11a82392bd222c46e74ee3840607ec1008e832a6a3aea748c0071bb2100c23781851df11f0e00380d1051a3a3c105813f0b9a17440018ebf081a0f642198eb12a5e54cc57e802f0f863a646e884032d451f0e0038eb11d7e17342e88003081a0f641058e8f15fa00bca99828d2a5e034409f84330f86379c20193488f8757a413787c315ff1f2ca2e4afd8cd61984146828b0b9a173c6e18d9b1b5609bc57e8aff0c162c02747c6dd0006173437285cf1d1e5502105c5cd0ba2000c75f840d07b210cc37786dd09ca3ac40038dbd23061f1c41c820b22da378474881811dc545b637786dd22da1392779c219260d3b8e3c78e1c9d233afc001840d29ce3a946118e9303ea001c17f8e8f0f923a42611cc231d1e5462105c6ef0dba000c75f840d09ca17342e883d908663ac46de80070196460c3e28ef3005e3bd41058dd928963a4c77192a4a30757a48c14ee39b7a19ac32c85cf2a4e1f24175953504ce3b2473f823d15d5082e75f8eb11b7a3bcc77a8ee3000e17342e88003081a0f6421986ef0dba139410591839bc245b60568e448417032c01785cf0ba657a43e3820b03d6060418d8e1c841707c410587c928e53bce003847308de37840c28ef29dcf0c340f54ebf9d7e001a76fc0d3032d3b766d495351b613b6e724816b1bd53b66776816b1bfd3b5e72985cf1c8a38ac703803303fe010495084ed09ee462471f48a58e06229276ac3ff092e4c642944ebf8322170a758c003000e06446db85c29d1f10447474e918b9a173c7478eb7065a1d143194e8f8b9a173c955432b800e03142e780032a2646246ec8bd92a2e36dc1958e8f1b8636f46d08db91b5213dc0ff92a09d1f000c6db832b000e03142e685d1081a0f64219803d0b9e174caf487c726be07c49bb804b03d601f407481812a560c347084e3d9b3638660568da2917b173c001840d2a2646246ec95170b9a17441ec84330dde1b742728db7000e00f42e995350656208402380dd015a00b494d807f03e2085445e8e1781a2032c6d748bd97b222f26ecd7c91dc6100c7744bd9827e04c470e48bd8f6e1f140508da290430caca8b8de71bc2373c6cd8dc71bba100c09f81ff0196)))) (q (q (ReplayFast.packedGroup 6 0x173c31996270c6e14cc5ed81f1042646243fc82e90652002c0b595f51d723a0474a8ee5046a0b5c1f993208653001c0928137032e564c3f683f30fa20ca2174c1250006001426684d5000e3b6475a8e7d138e0ba2194c1250006001426680071dca39ec759816b2c250ba614e8007024a04dc0018005099a135476c8196853b029400380d301a23a8a127c003000a173c1274125800600142e78125049f14c48c44125800e000c00284d50cb2133471c86691bfa049423282e9001624746f48085086602946f980d11bfe0fcc127849b10ee208c0c08dc501ae02fca4d826b046a0a72174c003000a133426a8e390866001c0528df301a237f40928dff07e6093c24d88790fe619643348465032e04c46f4891d1bd5093e0528003000a135435f8df2824b001c0528003000a13546f980d1099a38e421985cd0ba636dca7b8d9d024a3814a3b8df5027a065c3f687c5014e08d411c97871bdd0496001800509aa133471c81251bea129c127412587ee0294001800509aa37cc1018db71b3a00bc00384cd29ee01140688124849f0294001800509aa37cc6db8d9d000e1334a7b840f007a19ac32c85cf02aa4a246f885f5049e37140238d6729e208446f7823915d5093e001800509aa103c0aa803d251237c42fa8d9d000e1334a7b80a51be638e421986610cd6173c05a95e904de0a2c3e38991100601f4a428211033a37ba052c003000a133426a8e39014a3a320f5cef903063892052c0e103d60294b9f824f1c0e000c002840f1b6e198433493150915093e1948006814b03840018db7000a103c01e86610cd20294ba0932d261d082e1f99302814b000c00380e11b6e029408481eb810602e614080be814b000c00280a50172001c09b85d30b9a510c26a9561017b56d408540a58006001426a85d30b9a510c05280e11b6e02e42078007007a37fc06980bd0092052498a930f00fa37f46fa81f1008a0fcc092c13d269102f60038003000a13546db8dff01a6174c2e694431bde02e46f480bd0ad655846fa89a703fa37c418092fa817b001c001800509aa5d040c08dc48173000c00284cd09aa001ca7b800b2e7e02e470181711bf102e60018005099a001c0b581691d99002e0018005099a135476d8006800b000c0058805000e17342e981eb000a02e40928ef5017a080c0ff81f91d4a3a4ca21824f05d25f02092c00503d6049474285cd0ba654bca219376824b001409281f9017207ac003820b1d0a07aa127d531049e38546f742e9aaca53fa105c20b2a5e3834716818112463742105c05900aa07c42e685d31cc237c46d5937729de072416882352ba1049605c800500b201540f881eb000e17342e98e05024a53bc0e482d105d208d476981690416573c6e1420b81723814003800b03d60014001812529de0ba476981690b9a174c2e8845b28860f64a9784052f824d441888008824b3a149bb40bd9dea07fc73f40058006002c26d80050006002c72280bd156636f205ec005000e000c0058451289a556c7008eeb01a607ac05e832b00621edc3e8941328fa387407595f0800b07ac001800b08a2513405e820b000e001421983e7024a0cac09f8323067a577a092c00b00061144a2681eb017a17442e680050866136c1f383d900f201d41958007027e2acc05780211bd600c49508e3f09da13dc0928e0687cf000c2288007021256c4a9d40058016000c228944d03d6082c05e8004867b00c4019802f1dba3672195c7f91cc2545a002c007027e000c228800506560cf424b8873110e577219ec4ed0006114477084f71c36051ca148e408657000c228800701820424a9d80832b85001609f85291106217c00280d301a204247708ea307ce09b4be340058a52222476a80051dc102f600180bd0015082e003813f0006002c22885cd0b9e174477780d3041610148c483d909da10cc76a420b800e04fc001800b08a2082c6e18eef01a651347748045005e1edc3e881eb09b64a8470284ed001251f40a380eb0249082e7748045000e000c00584511dde034c09f944d09b63814018833c83d7000c0058451289a001c2e685d10f920cac10581eb1dea3bbc6e180d309b6116c70283d9006210147748045067b4a84004891d1ca507ae001800b0656082c00387c908a251342e685d109b607ac75b8eb51b6237d4069845b00620f642028eb3008a4a8427b8e11123a38ca0f5c0030016114426d81eb0656082c00387c9289a1524005800308a2001c19e80d30212160cad88dba83d71b9436e87670b9a173c0188e010ea607aa2a4c00300160cac10586e50dba1d9c2e685cf007e15243a98a8b16fa2a8a2a4cdbd1bc2116cad8433d8016000c02f888d2bb636f45598e4486570cf4101820503fe3a6c1958e72867b3aec10081fd1d563a0c195c4db26f1082e00380cb0006002c228944d04160cac26d95931c090cae003800302ce136c702420b8016001c001820b0656059c26d8df48657000c00584510416001c065802f0f92513405e8eb3008a4d22105c0070f92000c0058451289a082c19584db1c010cae00380cb005e000c2e685d10ea63abc26d931d008a37f2105c0070dca1b743b3816729fd02f62e685d11d5d02e600184db0017002c37786dd09ca001c05c802f019605bc0b68ef11c923b3409f80ad2b32378c75c803f017a3bdc2018753040a) (q (ReplayFast.packedGroup 6 0x120c22b8f330086424c85f88b1094e420486883e1150628a42eb847d2e3642ea241c4571e6606940219093217e1a5434784a721a2120c23e83e11451120e0d2868f0d2a00fc7e290bf2e3642ec1d990bf0086424c0d2868f094e434434a84571e660f8421e8a2888af06940219093217e120c34a825b0d1e420425390d107c2115c54144a7841a102c2ff8636890700fca4d8fc488fb101c20290c5087a42ea22bc5d721761146202971a834b00fc7e2804321260a1c01f8fc508a2035c79980db213e01cc0219093217e115c0f381ed266206942ff908104c64344233c23907c225ca22bc03f1f8a42fc7118e2108fa00fc2288043212601cc85f81a503d217fc86883e1132e0e441cc8a0115860fac74b87251489114685f803f1f8a388c1f38e210906309a1f3c03f1f8a010c143909287c300fc7e290bf0d720ece23990c4876309bc14c433d80e601dca8a926c8657131426b86f486531cec13b429d840220fa092c249229502b6056870f166904263d18b30815b1c2459887a31665028636f86d90af21664a4e94ae80a7000c1e186ef0dba042402985b50141014e02980ad024a000a056c0530212000c1e186ef0dba16cc27340538212014c14e86590cd2000c1e180c1015a0084057858308bd02b60a586f10b9a174c36e80ad02260ca4a2183b105e90a760848053053a02b41d98329aa96374c0648ea2853b54d40848053018219ac01083af07663cd2084c10905390ba632c92f8853b0014713410980a6001400183c30b9a173c2e981091cca0a7404f80ad009601346e680c71cb2510c00583d12f8a29f214ec003000a014c0848e652c2203c4092c3c30dba0492084c0050182032406a8dcd2a923962056c0370ba61744307405382120334061800500060f0c33486590b9e014c29880ad0b6e003c2d885ab1c12373472c8e631cd239ac005826d09fa1104be284671a1902b606680cf000a39941d58ea280a71b9437780530b361472029c109019a030c002800307861bbc36e80ad053a1274194805305d23822194c0030b9e399c6f08ea50b5e16d4005826d17da3bc4a2584411a19014e06680c3000a014c02b80030652373472c8e63001609b41db84f72f8a00441f2432980060f0c37786dd05d316d4270429d815a042406780050cc219a4732811d0b52121a08ec00307860472056c1090186033c00183c30dde1b740078ddf015a3902127c4090a620fb2056c0ad09cd042608480051b4e000c1e186ef0dba06d42d984e8836b550c00141ad89ee5362084c1091b76032471e4109800a369c2da800307861bbc36e80a18b6e1382002c0cb018a0284a9d8d9b000a368423b81831b81001606580a1000a54ec0058dc3018a366c1368dab08e636e42fa81ad008e4fb408441ad800617342e7803b14f6175c6d441098196368c050c0a1000a515c08440a18ba600142e788db018a02840da8de1035a377400180050016379c2e985cd2886373c2eb86e50b9e1b746e885f5049e1d846b9424f80161d346f341b5818a02840d68ddd000600140058de70ba61734a218dcf0bae00dc06085cf0826093c6e381b51ba217d453e930f0ad637541808cae849f104c00180c5014206b46ee83b7000a002c6f385d30b9a510c6e785d7006e015c060804902924c3c03e8dd5041237442fa81eb10b60f320f5c19d00ae015440387fb11360784ab983250c4506d602589a7261e15aa0d6c0c5014211bc0f580c5000a0284001800b1bce174c2e694431b9e175c007840708de06b422b84ed00a6015c02a83c30dde1b7498a8de109ce14a40a180ef0226222cb1082d10ff608d40da41ad80060f0c37786dd035a07ae6f281831b8d049637784e8814b1c9c15a979e8143020c00280c10171002e20a94e6800f0edc1f0400581a2385c66280d31d4600140c184771d510016707891d1c5d000e0038125026e00c40528003000a133426a8e390866002c6db8e1729ee07ac127829d0fda1fbc0508daf288a36e214ec0070006001426a84cd001636dca7b80a51c2e049409b819683d7001c001800509aa13340058db729ee029470b8125026e0a740f595b3000e000c00284d5099a53dc0528e17024a04dc71c84330fa202840858db105a20b5ca838da883d7001c001800509aa13340058db729ee029470b8125026e38e421981ea853b001c001800509aa13340058db729ee029470b8125026e38e4219947703d7370cad980a18f8a1f448cd80a0801702940018005099a135471c86690cb2119414e82e90652002c7778eab03d6080475d400b86520294195800b040a080c74d432b88020fdc1278ee08017002c14e81252b26001a005c2e9053a19640018005099a135471c866908ca001c092813700620294219800b1db205ac48e84011d4e54a470f82030936010498b43298cb20294174829d0006001426684d51c7219a42328007024a04dc01884330b9e0cf422881eb08020ca4298816b231254a4195931a83d704940018005099a001c77b81eb02d601141f983e688a302942e785d303e23b9ca9743e7824a3a2c729891d1c490ca619494fe83d7000c002840f000e3ba4492931503d50cf6194800505d2000c26684d5000e3b64a7f8eee8653150c00242e9800a000c174875f0c710ba614e86590006001426684d51c7219a42328007024a04dc018840f0b9a) (ReplayFast.packedGroup 6 0x12ac98241e984ee246c26b870102ca00e400c803b007a01b403786d90e6e1cec0f4863b0bde1e8c4cd89db15422a2415881db2c6255a45be903e89af25641f08165133e246c1cc839513c6135c50682b10e5e186411196b122ce162c5368a4f09560d64396811b2d0e1404422495987c205944cf891b22ce293c1cc839513c62834158872d02360c144178949a446186a4a0c72b2c9d246e4da83e113820f9c4e287a313aa26ea467d2c311e65e0a41fd33709d1119e2338a369043059c79d46258bae189213ac22304e9201638192768f930594111822112b10f8641083e1100a0f9c036806b00d201bc3e48a96900b0f840b2806b00d201b403788051336246c31e883f29a6262a41fc165132a18741f389a52d12263401b8573171216143498faf013a2562402c80507ce17146c986770d3e0f9c568968914ce1dc44a494d31712562c516869306ca106cb2d8976900b0f9c3e48ac10e1e562cbd4861d280a0d944e2928713051f262c2863904ed115e3b8965687cf20fc1f3845715710f9e22b83e7247225c2360c36d03565c7ca5043e787c21b041f38a808d83534c51343e792821a0c2e287c90aa6087c352876f07ce298420d88a3112a5e9c4da891d13fd0f9ea6987c9043e1a943b781ab2c7e0dcc910841b10165b841f3455382ca265222bc83f02ca1e8422b899f1042266a22bc805107e115c3d08ac909fb00e401e876b0a860e9cb014457907e00dc01d803d08ae28c427e897d0d2a098c338849d08c513f641f87a11592115c51884fd15221b0411a82910aa51b0601b803b04be25f414886c1123a270450b91748d83253c00b8015141a0db40ae90f28aa720fc2a993671381154e168838f107e253c1ae83a50072160cb324457907e264433d87a115921a743b7894f0aa625f422b968115220d941bf85c5141a088cb2b924914d9154e41f894f138219ec3d08ac90d3a1dbc01b803b007a0a4450b96f3013a204c7b08dad1ef252d446781ab086a1b0454886090aa5264641f87a1159200e401d891d172e0d1450682af129e0bcc1c396ef12f920164cb8991071a1c5c3d0880507122474a4f89772d72281c51682af2dde25224cbc3e10f420594034806d055a0e2c4a586932efe2a24aa7856f0b0e15f42e28677045a28b45338a07083658e24c8c7a1132e26443d0882112ed265e14883e110422a244dd81ab132e534c5164997807600dc7b0809d129126461c5968092e71a542314963887e46e216cc2d905ae3e0a4adc717246d252e3829404907f1e7c41f4937806e00ec116837f299124d6b1996f2917b0dfc12f483f807200f449b894b136a1c0480189350e121dac9c682b1107e2504254856f14c222f4bc1494ba6ce400a49dc165007200f44cd8543292e1daa49bca272006160c9c649359162274a498c03900760d949ce895a923b00e401d871706fa48da45ec2ff0e4e1dbc47693f527be163443bc1650032290cb5b8a9a90af0ac440145538e0e17ba27ec707094f00ec01e868d0be1115e01d803d09f90f9e01b803b143a27cc1c0963682cb22f42538709007a00e442b839707ce4e343b58821107e160c2b784a90de62e5c0b289e3149e27045368a310562106c2c6855311324b0c43b897d08ae0dfcafc8a0c90ef129c5cb93811381059625385430e1200f401c876b0de62e5cb01883f117a005c00a839307420ea40b287c706f221da45ec4a707ce20844a7879f1281201601c803b100922c62a1921890ef0d9422b895b12bd20862c2938c8fe71d443a7920c894f129c41087f307cd20fe01c803d096615e4274480f89665c22253c82107ce1614253977f0f4225c2253c3e71042129c344803d0072161438784e90952138c8de87c907c25ea4bd2880f14b629844d789f30df60acca5b480f8f422a0452189b5128216340d5809d101d208625383e70ede20841f087c92b162e24544800d14ce0d9433a86930b8a1a744bb83811292281c1109656904320841f344a787ce129c51694d31043400c56444a787ce129ca6987f38f421e7455c44a787ce1e8451343e787361fcc5688ac107ce28dca6984a687cf0e6c3f98ad11582208400b801500da01bc1f383e10f9218f453985852f4a25540b2857322510f9e1cd8ac10fe60f9a410c06b00d200ec01e806d00de182430e94df152d203e01b803b007a3dac7b28f6d087616ac7b347c9896600e401e870f0f9120161c4939c9007171499d47f3873600f401c885714aa4e343b5856f0af2160c2c286f312aa29cc51b8ad90d0a5d3496d88f125c62e5c4e247cb847645da3e4c58109d11f1e01c803727091f0e34292088f6f44bc16c914c8ecf00e401e87172ca21a2e37984e88c7300e401e86118db21b9c274460f8de6139a2ffc41b24bd17d6a7085548a930dcc41244fd8e0e4bfa149c2af0525135e4f189c1064a2b22253c7a315b10f9e1f38ad8890746a41b3880e88fb1e8c5604467813a255222bc2a32d010f9e3d18ad087c31c3434543b3857e0cc4b28429385660a4a0d2c043007e42fc8498fc5034a0f9c22b8f3309060ecc34688b1094e420486883e108ce427a1f0c0db2d790ece01f8fc5217e0ecc23e90d107c2135a23ec47d0906115c79983e7034a00fc7e28043212608342f085e32176420421e89630472427c06d82ac89af120c22b8f3312e628a404e894288fb))) (q (ReplayFast.packedGroup 6 0x1cac986483f8e2e5932412c73d29751f26381937e8ecf1c0c4124001826a000231ec0352b4118e636f94a68bd3005420b82172655041607681048aa70944b0c420b81a6082a28fc37906ea2c6a284c2c9065513f6137900a89d7195c32e848a876307d493983b0894f3d6c8b2843d22c511f66fd892c88cf013402485330e66147a1f3c49d223e1224abf947885f31c5c17c43b3857e0eca1f0c01524a90f2600a8c4287671d04a054037806e2dcc6b685731a6500de01b85770ae22d521a8ca69129a15d456642f7876e0fc41e64293805e033c3dc423f8bd2551427141e9810a15740af41e789624e5a0d1c77b058253020b2c07500e618ea037c0150dce1d84b01821909d501b638484e480d71ccc384936e80d31c5c1c182f4807b0fec1e4403b9fee09bc8c34039802a01249ac4037967e15d468c40198e2e0e9c17982f7041e068c0e44017806a10f41fc9298802b07a400a82af2ca21c5c1d096b8802b07a41d98015002e1bfc33f8165007600e400c898504465b9c0f483b3003200ec01b801506de08fc4ae4019807200ec00a80170dfe19fc00c836f11bd006600c80390076005400b86ff0cfe059401e878511ce1e8c9218351132900f601d8037002a0dc411f8916803300e401d80370032005400b86ff0cfe05944cd82232dce0dbc11f8976807300543c181e90766006400a803913b61e8c4e94039807600dc191801907ce059401c8ad1133652c4bc88aa0807315bc00a87a30aa600ec3908015002e1bfc2e2876d03d21c5c01c803d06a220fc422403b806e0c8c0f483b30032005c1f083e702ca284c4c389c9140e1c84a58930d13b900de0f483b30032005400b86ff0cfe0f841f38165007200ec1798365006e284c4c389c9140e01a43c288ef261658f4a5889dc80d3119c0f4403783d200ec01c82f3070e0d9400a80170dfe19fc3e48036803300640f4803b00720d1417983870f920d945cb82af002a005c37f867f006f119cb73401983d20f8438b83e714261cbc1a2876307c20f9c50980170baa01b4037847c802f0f840f4871702ca01a401b8019007600f40368017130e27dc1d984a70bde1c540f389c913da257c15689ff052201ac50386271256277404e81db1edd01ae1f0801713fe1e8c00a401783d20f9c0b2806b00d200e400c803b007a01b403784fd05261c5454b83b3070e005c0f389cf05e60a3419183452c822a04b41869f128229ea23ed4b10c6d0a4e00a829312d625c423e87a312ed11f60f483b312ba0ad401d803d0e2e17bc30483e1002a1db40b289310c4e25ba149c29308fa00540f48717007600f4036806f0c721e8c2848a888c7311f454081e90e2e00ec01e806d00de14262f794b10c7511f600a83e708fa2b42149c4fd03d21c5c1f3834513aa0a4c4aa8a95094e28dcb778ac089fb00540f48165132a1e8c49d44678ade1d9a1f0c91d03d100560f4891d07c2119c00b801512f9005e27e81e8802b0f8431c806b002e048c00a816500d202fc2848a31006e18f41d2894f02ba027479b87c79e3e060477d463d8c7a0f840f48039002e005401d82f30752253c0ae87c68c7b0f845068467006e00ec1b2825f12fa0db44a74639876607a2233c3e103d200f4233828d07c214245188165133e0f9c56c81e912fa24741cc8a0d13c6253c10f836d20ea1ed41a844678e2a119a284c3e103d21c5c253846795720f840b2899f03d2119c146829112fa13f61c3968088cf0f84548806d00de119c31e83e102ca267c34f83e715b207a400c806d123a0ecc50681e713c6088cb4193911551119e0f4816500d200e401d806d08ce0ab41a2977088cf0f840f492cd13c60f9c56c872f1522059400b8015003201b403784670c6e1a9ca66891d27f2536c3cd850902ba293c26bc11b20b5119e1f089e300da059400c81e7133e0f9c56c96831552182c0ed918486071c04181443986d6503c13a88470d765be2181c36b2dd908fe01b803b07420e9c12f41e992360f841f381e915b22b0421c8983047e4f843d1856f271a2b4211fc3e703d2246c5608165134a10e44c182910606284c11183e115b20dac01d88ef102208fcb2c8a9515f6119a21cc1e907ce25540b289a50606284c11183e115b2246c1b58439146e135c473888f24860d5c9248a7289af0f841f38ad92f06255221cc037007a1274210897286070f9c0f48ac106060f9c0b289a5051a0a4445e898286070f841f381e915b205944d2891b00d601a401b803d00da01bc1818a37093a108449b844f08c6260c2b7868d06ea087c9f09635152d0c0e1f381e91582246c18183e107ce2b640b289a506fe260c4aa89352f050c0e1f381e907c22b6456087a315a219e43b68165134a1a7c48d8037007a13f445e898306ea087c74e91af1eee10e422088bf11ce4f820f4c165060607a44ea899a860707a4181891b07c2135c4ea8ac889af275433c8701072a281c159836b04465b9c13b856f0c7107a618181e91316135c14683e102ca267c148897d117b00dc01d88bc9317246c37e83e102ca005c00a84d7133e2834159815d22ce59cc5278a6d0e3e21de2c7978a89af1e8c181c9d5001a0f8455c8165132a246c1cc89d305620c94390839513fe0daca078303108a4e3c43b41e99236059426b81e9132a0e641ca89d313fe0dac13a94b1153507a64ea81e892b3) (q (ReplayFast.packedGroup 6 0x1a0422c8033006a22c44f082e10e0626fc1a28e4d0a865d3c3b48a4d15ae182435085dd113e48541ad42e18a861a0401a80330bbe22a441582e1113e227490a87690c124e544ce839b15ae4ec43508a4d06b74dcc2c6924914d50b86019803106460d1440989be81e701c422c82e101e628bc1ad8795086e0e5c4f0443786b60e6c56b8ab70c1619dc21b889f113a23741ed8723115220ac90a93690d421dbc2e3937309f226fc7268a4d0b1a5a3c53544f987b600cc01887030562231c16f84f90646293429c88f68f2b11641ad8ab707362b5c3918677086e227c90a86a12d89161e1cc89e086b70d6c4ea8ad686b72674019835b149a39344df8703256e2784ab48ab686b726741ad8a6b0b1a1e5447e930b0b0e22c44f04587ac5e2ada1adc597249903ce2c3835b006a000c33f86ff13e6227c2c180f30a8622a4415889d0baa1ef448489930fbe33ec397879f134503ce384854300f20f4c27084e30dda1b9c9f780f28f7b150c90c803300621ef43b48323068a1f7c485890d10270ac416f47df86960d244d789c90b851ef6038860925564e5467d89d10e5e1e7c4f3435b8b0e262433f89f3113e227490a80710a8648644e593950c120b340358a3506b62862357c3712f1d161e2c3839b146a16263cf8a248b0f19fc4f9885d11da01c42c3860b0f7a297c2c486af022d1ef6b4785950af61de401a80032312165c24e927b2d42526c2274587873619fc4f9889f113a1ef455f869b0b0e1f7c538859514a61ca42fb83db2d1d161e2c389528fbf19fc4f9885d11da045c2ba89528f7b19fc4f9885d11da227c44e879f11ba0f6c2c481172d1e297c357c575127d162649f8371072627f22c3c3710a930e4c50842e1945601c422c8ac70cfe27cc42e88ed115220ac409889f113a1bfc2a489750b1226e4357899905c2161c50242e1806600c41b582e08d5f00d4001894725c615d453290030d5e2b3a2c4c07108b22b1c33f89f31152204c2a489750d2a175401a83870b121ef44cc82a3045218cc5be800d04ca47bc8db86bf08aa47ca3dec459158e19fc4f9889f248622742c3978f140916260388459158e16243de89988b130e4c2c447bd80e21164563867f13e6227c44e85870b1328141b889468b0f0e444ec8b7d2729152622c8ac7005e00cc2a4824506f2251a2a4c221043e28141c9899888b300bc01980350a922e5454385891456161c22c88c52efe26e41b2838112ea4874502868311520884bd945898a921624323d24914c916265ca8a870d021c3cac597a52f5250141b289470b1225d22a4d2490a92191c5ca8a588c8f1524323894b0b8e16145c4958b2f4a49d433a836513ea25a453f893304421a6c22b4647ac0a2e545104549929658142a486810d0625822a4d249129600bc01a85490c8e24544b3942d10d62174bd487bc8c8f152492480312b160d941c483810fbe16244d689f10566229452f4589806600d42b9924510ba191c2ef858913511f7e2ea87de8a93252cb02892f12c2562c0188389070226ac2a489ea914b182c45247df806224fc494891f1266182c15988a48f7b191c4d98437806600d430585dc80e3278c553807114ba24e43de8aad0afa1f7c54f87050f165d0c54c865d0d261a7421b896d147a1c948df858b248e0e044ee47df8f7a2ab43d08a988f7b01c452e89e32d122a9a038c9e3154e01c449c857329a6288a038c0711271191e01980350e06177a038c9e3154e01c41c2c3652b1501c6017803100e2191c322838513ba05fc3ef888f2486156436a92e8870b01c41c2896d13c62a9c341919d14f10e16038867513c62a9c1c294028b131b24363802f006205fca8587de80e301c4363802f006a1624511841b088e5a2c434458993c6534c553407193c62a9c0178033006a00c40bf87e126d221b42ef942d14f2288c462858907ae2bec7ce905322260bc440c80710f7927de1ca89dc93c7278c54c49f3806600d437f85de93db00bc01996ea93c71e8c3cf8a9f13aa2ab200ac0151acd1a1e00a868693b7005450149d3802a5d5a4e7c01513f50b7600a82dc93930054931415b802a056a4e3c0152649056600a8158938b0054ab849c1802a47024ddc015287126d600a9258935f0054957433f802a0cfa1dec0150779269600a93aa933f00549aa499b802a4caa46cc01511b1265e00a92ec884700542114995802a4bca31ac0150c69264600a927c931b0054802402d802a00b203ec01500f9262e352896e92c7262c4b191c3087a46ea4b1c44112c5262e7be8f7b08763de24c3c6e90ec9261611d82371ecd18f6099863c822f1bfc08b49838dde1b9c37686df2db525f600a8413262125de25893e6923b1a7c48e420b808a082a2a4c7030a911b0611086c086070acc181429b83ee0a6a4b9c0332ef525c609e819692df1c9497b496b8e065cda48bc72d122d229634188a491bf19bc46f44838442120a4afc4931bb5212e352884a92bb163c9e2476786ce1d9a082c12f0209001e1f8800680d30b0403440b981b602e23f4c4ad0fd125562d18d84929f1c5c9a049418e2e4aea49dc71715ed0bd638b82f485f71c5c17d44678962119a0d2c041034924de38b946a926b05340a7876892631dccb25492b8ee6455a48ec67d2969246e3b693d081230244941491789564a0246fc65f246522fe34d9390917b) (ReplayFast.packedGroup 6 0x30aa4cec403027e4a824ccc5e72c1a563a4bbc9772b59116e22d946287970fe41e5849693272abc05b498f80ee5b8a4c4cfcb21a6060482d49858ae6245a4c0d62d244a5e62382c7250b26491a31cc09d1ed63d9c21d8f64859f562c1c494d3172a16142a18705059e18e43b4806d075e49bc2e180292a0525ee87081811fad25d68b084411ead25b6882902b05ae43aa4b4c2b3056a30fa4b3c5c70d3622924b0c58118de1974adc4953ac06139a382c7050b0a150ca5542cfa9a6562c1c483810e0a1dd45ca94a50c7200a416785850a8633ec272873129ca044a167c33b0eb20b3a1a9c41b06a5252e1ff852e928f036c03e493f8bce52b249ccf47224e05d481542cf8786529400182ce92571084354848a886f166c21b46b7912a226443688112586111483a86b7125524ce025820d00f90d4e1b4965506a524be3939628920f261448343e98e660fac1f492de925305cc0b6903a923f128c250807c922b197432b8047009a12423e5d17d0f9608dc11e8f7e8f971f2c7b649139f2e413c0b3915c92231cc431b490f847a24362eb81e4921701d403d82ac92131ccc90f4907a2f608e47c848dd8d764712452c36d1149232e399927f0ec1231e1d0876491530fd4a1548a7a0d606047ec48a584421a2422b480d990e0ac462044b999220ac4625429b833a0a6a1acc28508da19ca0f2c1e506b22f4a0f2c1e52f4a2e721acc35917aa1e7c5e741e5979e12e447c922306b22f543cf8bd315d20794b168bc3101a2e1225cc35917aa1a743d08bd12f322ee429c88a50b222f0c25c879f17a522961ac8bd50f422f4434e92530f3e2e4ca008bd2886310bc218802c83930b0c0e4435986b20e6c5bd489d856a5eb21acc35929622f321acc3991726076c8b38bb9072a2e7411182b506b24c7c9e6484383b61a8c11182b510860d621c2c201269107965748591070a07945e94385a9a62eb420d85730aae4b6c1c2835290df1bd427083c3000521a60e48341295120b679281811dfd20ae0b98f4e90531dc4960481387024782406c57d0e211ef6109821905f11e561fd83cc8e8f2e1c272473f842a084412f4707ab2e579a36ac6bf01aa126a1aac2212926211c1aa46cf8b221552340c2bf05e9193610782f48c4f1cc431387070ec5120e398862b273d0d4e47f884906a61b5424145dd872234122a4c389162913e63509794890717d41aa86cf0c990e0e5c486570f35081e103969683c70a442414121a7d64af410681e307d61cfc354969d13a6146429181210292265c00a849081e70e0c07944598ee25cba0e3c113004e071a1e0c99507810d6e01780351f423e143a98f9a85bf1a141ad40f3838a48a4116868f2ada59f2038c72f0ec90146042815c809f01c422c80f309f2013c547870700a22b5c1cd872f133a150c9fc87610eca26fc3048323067616244f0405189f2150c028428b8b26046c61c858684830384156405180e2116402784f901e62a3c0288a4d0d421c8c383824126da1da44f08323068a0b7c4df424180a2293438386090c5e18c455b85490eca1cd44f086a1122200bc019858711fa23e4408930b2446241c9ca81d1133a0a2c0cc85dd051a0a8c4bd867d04820e4c1108a0a8bbb0ed41c98365277e282a145c6b100fa26d425180bb051619c485245498d421c8c1918345067626fc4f082df8562046c99f858680a31a8438385390e6639349b88765137e1824191833b13c2014447d92530b1610da028c2b10e464cf418281150962429a027c4f901e6013c02880710bba0b3454986790e0e4db44f385490a861da416f882910da1d1a2a4c5490562268c4e181db0bda26044f6880d1195177602885dd13aa2a4a2eec9d50c5e182433c80710a8617744d192190e8e279c94e886a8bbb1774434874685bf00cc0188323068a270c38082de8bbb1c1c41692430d0217723a3d24918ee29c41ad8a348d03244c0388323068a0cec4d783e11386279c25182b10e5617042cd942514a517763b2873513ce0e4c50893d512a5152615a85488b130ac49f1405193aa2afa027c04f0f3e492452f404f89f201c4079804f00a2162c21b858d0bb910de38385390e661d843b2862f0c620cec1a58589009a10dc4c845898e6614e43a3405189f201c4079804f0a86492463b80510b1201ac2eec79f148116269248c7700a218bc3cf8a41121e166c9d883e1086f26bc95a4051886e162434291cb25660d6a027c6a1006a000c34088b1139a150c924925314b223f447c930b084e488c027870113620d1472693ef0ed228ec371860923964e54510898f24f60e4c4b493d313e9013e39186a10d0222c44e6854324a623e421388fb10fa4cf49248a5900a2013c2ee83db0f2a166c51d84ab02362574a0a82b5056227d4ac88393060e076c4c74795a49229642a181e71476472c96e8a208d0349242c88a588c8f0f849d845dd8d421c8c0198031104e4b242fb86090ed20c8c1a28813136113e60388459158e13e4524916720062b3a27cc07101e62a1c22c8ac718ee49245158a650d0a0d6c170c869111e5d32079c07101e60b843408459158e27cc453886f06b6191a170c0f300e20b844ea84f88b0f164c92944f98d0227cc453886f06b64924538868113e6229c437835b086f1e7c52f435b805e00d420d8571088d0b8622c82e10e461cac2c38ad685c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x121c52685b10f16299453f868f055a58940f88a67184618549a480cb1e7e2a543d1967a8c2b188430a8b6698471edc86a874f10792f6e2cf9199142e0e8c1d392ef0a860e6c21683950dce1b6420485b12b96334c3c5816113fa25ec7dd874f006d285e2cf92ef073610b48cc86e50d5a1ddc61185b10946285c5e780bf24c2009437386d90c225c542f08aaf0d76299250bc59f25de150c1cd842d1846104c35691990dce16c41ca86e90db218448c484912c2a19743c38bd10ad251d450b826317b5308e2cf92ef0a860e6c216839523321b9437386e90d5a10242df839b25de1ddc2bc85850a8205847ed81650c6651d450b8c270d1e2f6e1c783b4885b1ab42db840901b202fc012842d19cd2f562cf85be97a715e40b04bd194421aec4fec9fd1fd12f3e1ac8c2694cb29948724a2d8cf219ec5a04a2382ce1f1a510ca2d144527fe4ff8a20945b28b47dc909e979b117c35f882088bf409422f90dc955f2abc8694bc3887e10ec7a94bb98e1e5c52574cae921352eb635c86bf236d2e762ae90ca972f105c31d82132bd52e4e0bb8acd21ad208641090d2970f1084b0e48e591ca2ab40b78f0a93ff03444ff4b8582ea05dc79f4b7ba05a05cc7a44a298d2a0992506ca2914192d6e1a282f49407280c86e4afd83ee465a505c0e114152bee7ab817922b12b46b3286bf15a12bde54b90e0946b1afc51a4a319e9205bc89449ed94621aec4f64ae98d76431a513c399276d27ae51386bb13d52b6638093f294bb297486c4ad593122b645018ad495a32b4486e4adf84aa59a2568cad122352b6635f898895ab1afc86e4aad955a4382568c16b204918b6316807c92bf53cc4af86bb1d452b360b58171204529f64a08a7c95832b34568817115812b467a68179228d2b368d9914302de3dda54fcacd153e3c440b69040959b450c7a6817320612ade2598cd293fb27f455b8fc6959312f496c4a9f82ce05a47bb4233858208ca54bca97153e4432563c1791e6d2a5e0b88a96954705c40b78f9095032a8c54049c3a05a059c7a4445f82ce3d02211c6590cd2117a0e4c1c925290f0621189c3078107260e482f2958745948f8816d1f452b060b68f7c957f03bcb7a4ab98d5a34b45364a018082280255bc183201925ee4bd906893e705244f94ab387fa4752557d05b030643ea556c8e520512aa60aa834c91c7238c9c296ab20352086410901e954f3cf40b39020954759c47cc816720a12a86bd58da72f46368a54fc16f1e7d2a6e34792349533085c4a34a9782da3d1254acb7316660dac58b4a93827a4a8a133c6590cd6099a548c24904ae19ca547c01b02b92a2e5458a8f1f3205c47d74a8f82da05bc8fc4a8b9ebe457c0bc916e951319749e34a878cae5b02541ca8915062a1c786817920712a26544816d02d205c478c4a899ffa05ac0b78f14950f05dc7f38f5a95073d447f390349503457c81e81731ebd290630e86131a3d28ae5158a4094ff2d6ca7e4a7d829e0632232c69508c9096e4cb848a8497096c1254a7b98da187463543c1878200b23dbc7b7205e40cc16990348faf0b5c3eb4a7999fa59d46ba4a7380f6073a2b4c4170ad129a60188035005e3c5a52ad5c528da2952517ca2f14d128060228a00948329048088133206529b61f68cf694d7265c2434a2f81a228ba534ca2f01aa03347ab4a67806200cc0178f0e94cb41b40c1912a88131224204842887a30f44b6581e494c3000c12f8daf1d3e3aac4878e708d171b843454a5f8cbe5d9252ecfd10302418252dc1851f6910a6356848d091210a41f64a4d80822932514c0d1145128365068a28945704dc5154a5983f608048974a0d81aa2832505c217141529562e986f494a708dc0f24a4f88a20ee4a464a4d808a010c8454a438082290a524c04b041201f23dbc7b705aa0b5c8984a45807e3f0a521c03f1f6d27c610289f0948304e409b812f20e520b64168f4c947b0fe41e64947808e251a51dc19d1b9128de0df834105e528d635c90a094633e0435c8f7a945f28bc06580d31ef528be7a680cf228928865108fdd01863d32062c0c5145e033c0648efc945f3d5c0618fe2818b032c06980c51e0928b60c081831fe528ae09e8131202528a6a28944f1fdd02f609b80bc944f411435c9042944b100caee4a239fba41c40c391489443032c0628efe943b1cb44984a1994322b343d08adc9433400c3d18ad4942f1c5c3de92790c751ec618087b093f704dc4fd4a139f62406c0c0900e9423468c14c4a0d818e3f8a505c63b1af201f2503c4552b1d2816026840500f9280e7ea818120c9029e11c80a692e70fd44b94a01807e3efa486c239121927fe06380cd1df90efe1df84e893fb06140c090d093f704ec097907693eb04c409f901693e703dc09349f1880655324f6c6bf1f4d27ae35f90548faf04e43eb810a93cf0ea43b244638cb219a423149e393c6279c10181f52321279e4f1917f03f246b24f1c1f7040a08048c249e1acd249b4346959685171c9414549d98236509a471d38502da238a4e9c61d2f6127467e49059030e438a4e6c21d16e1272e1a28cfa93870f3c01649bfad0627724dcd06919123f0a4d9c88f24864d5c90b49b18e5a12ac2b89304935b14e49b249ab8b7a16e40a8c15101ce0f222aac4ab0b1e15524d4c2290b9a1a3c3394015808e00524d1c13905ae) (ReplayFast.packedGroup 6 0x1c3c2c086aa9b6f0acc37e86518ee619426d8c4ab2cd9364e3728d929b5f0ff41e64b97ac3e18dc4c8841509112a9e55390d494fb40b40b490e494231dec53e4929972e2382489c201142115b648989291eba05a478d4089a49a518c05780890ad936b615a93d69b57198400784909b4347ec3a791d08ef31ba49c443bf99ba46241df44258ef2197433284252cd531ee63d929e9b3b27d44fd903688c7000c1e184629b375ccc97a4d938dba1bc4377886e85b33c5416c8f629b0b138c206936a9aeb1cd43b286e1064135ce20889329acf46d4800826f232934a63ae87590de903e607c8317025500b64ca93450059347e042823e9a3303c42b44cff84420acc0d596c693e327c4867434d866206ec34042478e7e0d320e4c247039133de09a8cf687770eeca814cfd99fa2bba66cc0e319b2588267ecaed0f422bca67bc14120e5339e09e8131215133668a5844a95e31b9c2704367966a2c641b38af099a72cc45b7836f15d933165bb851f15e52ac65588c4b06e23212657c1cb04bd325e9d38b1516de0dac5984c89896601b2637c0752e5531b638b94a298d7083c03e4c43a39e464c18090b293e305044f84c39826641da615c33b0ed1308e9f786e9245d0ce65588b1a866f0ce419b807c96ff0de45bf437586de0dd45854befaf722f9a582ccd91a66087464b470b960a2fbc6024335857e0cd438587352d992f76ad68ac0845708ac01649cd939a003239dcbdb09a21cea4e6cb31139a2c921e0c0a907812f6e871941d20552f560018441087636ea5e8d05d1f9a060486a4bcf803a006c023804902be59825e1c047009a12225dcc41b2ea92e5e91294329727008cb6e4afba72a30fa574c1db0bf12b36b928786951f3f7c54790cd0302402252dc85f07c9274686d8fd30302418a453c9d1114e060c52d4ac39c5239440c28dca946b28d4574401987460062560cfbd1fc120960908824955f033ca2d41efa6fa07ba472c19111c9029e06680a692d304fc4a544b992d212e2556c1f328bd2a8e2cf9170946f0e1c51b49f5826e27d24ccc21313312a6e0e295ba8763010c1d84017819e005a507c701141d2a5689782391e9d2a3e0c181851f85299e0c28fd694b30b1cba34a418cc619b42484a27a4ea534c5dc48dda56223749054a178f8e481c7d6843d2401276e52c912d03fa450223ec47d12ad1d2e52089da894f1d2c25349b99c9e1cec728948892eb56c4474949a897f12fc88d49319f0e10fc22091d48f8f1f1c7cf843b1f491f1e21f844123fd1d2e5e189748e77449c871816f1e8d1a5e34b9029159a406a34bc697172605a487046978d2e40d4566904c8d2f2e4c886463da24e438c0b5902a8c4338ec0b88e4a83df4cc40f782c305e917be5618aa315f512fe87c86bd225110c61af839e8393083c0e4442dac322a0a204c4312b710a7655688e51e6e05d480d41cf82f23cea0e4c1c9039d086e8709127030641a20e3c0dd24c1021e216808709a2167c8cc873b0c32053c977839b053a071c388977f24ea4784089863307460e8401385ef039a07bc251821b2bc50a768cc86e50d5a4bbc3bb9555142e1024209849d097d071e04384d109aa2f7404384d1156e167c1ca8161073610b426a86192b5a053c97781c704f60e8c1d385410b7e128c310829d14ca0ab453f820f29bd18865458a9715ee00dc3a790d4853b0aa4a6e89470c41071e04384d1156e167c1ca8161073610b426a91990e761c6436c86192b5a4bbc0e384170c7618cca3a85bf03e22a6c1da838f06ca0b44087829d016a11cc31e8aaf0d2e1e8c577829116051a5e59a8b4d16ae2ca499c858f031d18f60b08aaf0c7a1a5c893818313711a5e0b78f1f03063d1a31ed0d521c23cdc86c905921b60334220863c853b058434b8aaf12f627447dd8037053a1e8c3a58b35169a2da45ab85c712611a5e0b089d108ab25ec0b787c6838f021c2688ab70b3e0e541cd842d09aa466437286d90d5a1864ad6814f25de1ddc2df84130946289c22a83b514ce071c34b8bcf0c41071ea6f8211038d299e39f8a89002a1a1c2484a2782c216fc533838f05e2537c34b8bcf144d299e0b094dd070e044c01080bf144f27445138a310c41289e35d8aae93b734a469145ef885a17ba30ac0f1286d17be04384d117a9071e54d85ef0c2a5ba40e34615953617bc17881c68ad32a3c4ed445595161aec5604285868a0ed2043ca27010e160c22a427b882e4632043c615010e0384a9b80b30a8a15041de4087810e18542a184550b62167c977877714ce55fc06b955523320a1437282cb28c609ec7ed84cd0ad1299e2cf92ef15aa2f440428b9702ca02ba22ac6150b3e299c8cc84550b3e466437286ad14ce104c30a8087142e4bbc3bb84bfa91212fa22ac4550c2115a62b48633099e4bfa533c08717a912fe7fa80ae810f0eac04386150b3e16cc5338085072a05840ae8425097d299e533859f25de021c5cb8a94810f167c9778a670c2a037c057943f010e2f6c2b486330d1e0e941304bdb8c2a037ca318a958b6e3f6a533c3a90fe9285e07185be8c2b18542c1859f0c2a10b424e85be885b167c1cd92ef0859188653f89fc8c2b289c2cf839b0a864bbc3bb91990d5a1b6437486e50e760e542168a17074e0e8c9328a2b252a2f6c49180db2c0e02fc471865d004a008c6968cdd231a)) (q (ReplayFast.packedGroup 6 0x19ac32c826100060f0c2e68ecd1d4e3bdc740943114a51bae00183c30dca1bbc37585cd0ba61b74abb8a5483e7150c0f9426d9bba09b43fc490f84ce000c2e6890e921b000c2e68db51cee2434769486f800a39640668da6867f000c1e186590ba608449e741f38dca1b743b281f30dca17342e786dd13ce1d820f9c6e50dba1d944378e5f068a54d43a28003006a173c2e9952100a62f6490c94d51b2607cc7338e551bce395a0f9c33f0e8a000c01a819726921fbc443934d1cfe07cc7494dbd9c1254ac0fd8e7297b32f646de47559c1a1d547334ddd808a00fc6ee4e5f80060fe41fd8eea9cb7084c17a4e27868a22ba6d1c00307f61b94377851d00a6368c0078bec921f395472f8da7121e39b2463c8c71ccd368e0018035285604fc6d1433f8a860cfc37285cd0b9e1b743b0876513cf4c9c955433f93ce0cfa706c141027e396a704d52b1d35279e36e86e513cd0a8635f82a0867f0cfc2e04dbd9cce368e09a8e089b27010c0208e0c867f0cfc2d28d92867f1b9436e876510de053419f93ef1031231e6de816d1d9121be00183c30dde1daa19fc66b067e1bc41b186dd0dca231a19fc6e50dba0cfc6c985a50ec21d942c181b52a6a21bc6d180e127de54726d1c66b0cb20984b1380b290df0bacb13951c875b54f4713433f90de3ac46d185a51d662a8437286590dba1d843b2821917120bac1d6833f071d3aceab78e269b47368c7134eb191aa364e37585431b2521be37286ef0de21bac36e85a90b5a21ba1abc36d06ad014607b80508c4318847144e219c42478a757c3310d01392603380652f19368e724816f1b45145e5f2809d1a69144e28b8513128131be6378fda8c5b0ffc3164ea3827a3a8a755c99509c939f635f8e7c9d535864b7d95f489bb13740c64ea5950e097c544928d03953a8e099814120ed37b63a891008ac754c46d38e5f02e637b2049c0930ac6057a74fcbc905223072705c6bb1c153a5e74a875123a53a563a7874d239d3a46bc2914c99cf534c6734e8fa1ae3a3682f81811f9d3a2e7359120988702dc3a88c42970b2e148114e85960a34da73ed0f321a605a480f4ce78e1e49d48604c3999ee339c61c91529cf708040fd91789cf303c40284e71a216437c0b68f429c670eac7194dd18db23742735cf4302de437a24fc695093e456c26d96ac845308a479a4e1d9c3a43fa731c5752219232e5d691f30d7646c2037c7330a361b7c28e804d119601ba730cd2f200634c2729d003001a57846c04e4f8e9a270a43cc8790da932ee65d90fe9c8b18cc53e4e41a20643fc0bb90208a7f1d3429f4e3f845a452a47bc8f713221da271ed04b1f22059c8ac4e39914a365c61992031a0d38ce1d188e29c5f0f5c38984e69c5b1b7ca5f4e119c22437a4e1c9c321c938ae8b4874d22dd14d629a851c9c4b14e49d94e23a9a6381a57ec20515f9049607081249c2b12c470a4e21a2a605bc7c44e1d9e7a05cc8104e1b8e1252fa70cd05902da3c7a092c1252cd537ee82b81731f592fe661a8bf918091c1e0718706905737ec789882a958f1c6c3938ac6997740840b490d4905720ac8a64ab388022aca4fdc1fb040207d48b949f593ea27ea212c66908492bde227966712ea59e236fc6d90dbe147227ec4fd23412b1e3918cba952f2bdc54b8ac721ad36766ce817102d640526ced717216927ee4fd8d9d026a40421adc35b009d385e25895ef0bf51af635e849a9c23409c0b38f429717385c8844b7f971638445bf4cf7827e33da316c3f507f647f229fc2032d4914f629f853d00f918ae315862c905720ac8194673a7ee19ca70bd0dd02d2409253eca7d22213856a9084d10a390ec60a080c7076119ce1168693150e2a24339468389661392165d525001904960708125059513ce0a5818c89df13bc279424583561a0c1224dd9813a2eea5f4c4ab0be92dfe1b88b7e8e171c2c1bb837117d123264648dd8971738445c58c489c230dcc1b48377174937e66fc8bca9bb7376c28f83771719383e60f8d6503b632b2703c0b12e7202ca702cf75228205bc8d54e03a1a643e40b78f3a9c03440c86a816f1e7937fea8185b89bfb3cec87a843d21ed37ee7c19047229937e604e8d1c9beb5bfc6404df39b963542328c7250ca137c6bce97829bdf12ac6f5c72d10ad29ae48f8a6a9a6734bc3d08d3282ff10f40bf4de986461cc467d4de783e64c725c0c72d1b7d23261bb83791701190615888f10e024b8c32088c89bcb35c46f1c7a11ad937863428a0e9bbf02642f546518e4e19426edcc8506e62f9a6eccc5f06e62efa452cc830e02365a35bc7a119ad0d5e11090751016223c92183568cfb19f41108db10ae6106c04e86b68ab3106c452836d0ab1356eb648c6284872f1c3608d5a843f19f4148821f048537563d08d3a8d8b36dc6d845598d8a1562410c8e308be1afc1d1882094f329e4b3b4dd3986a30b43d08c3097170da41b68b8a9ba31b9c27346d1ae0a35b2365c387077a0a12184c2b5277e4c7c18446518e36327a2acc6d10d961b4c328855897f32fe410e8c309b9f0ad4a964dcd89a217026e5c7a31aa9372638b941125fa0a142a683bc92530da44944dc7a10619e49714dc59ad61e8c6b74dc18e62272a2adc6fd056619442ad491b8e5a246a6dfc70106ee1e1448d88e70c9e5a2a6dcc7010f8512d625a93448b03) (q (ReplayFast.packedGroup 6 0xe4c2478a9f1d4a0bba247d63b0d3a432c1d3839312de2a7c7528e9e88d30e844e044638d365b4222fc45f1fca06140c18fc088bf401c8b5442d811611a2211ce4f1c210f461368bda878f3f6c1e38a7d15be270a1e3c6b91fb62e2c56f845e878b435c0c1905e875b08b44c7434d9a0e4efc664433f867e00345b8879d16dd0cfe4d390f085f71c6c3928b4a85df30541488bbe846759f411942e995be07fead881ff15a909fe1398bcd03f356c40ff81f884db56c40ff88a684cf1b844c3426384ae59a2127cd25181e34c469b8c5719b619dc18141ff82525a4c09541f995aa09ca0f9c4010d79077624e8af6836b14c470b41a786da19f201bc583006d055607c883e823b069c30041018156127a04fc387069900de34689ce801f10b434b400b8b0a289a004c70912a500160fe89a2800705540078005001207cc00186e50cc219a437785cd0b9e002c2d685b71bba15943cd81dd006e040404f843b1dde1e7453c400f8016001400486e50cc216b43cd81dd001d014e52d87ac800b00240ee8ddd00a6002c002811d02ab000c1e1800905d1047633086e50b561e6c0808669000614c404f8441023a56c46d5411d83e617342e782671b85027e0f9825880a7198400580050dca16ac3cd800f801e0402002c00b0b9e17441278ddd023a002400183c3084600147368e65087607cc2e785cd0e9634845be8d26800b00146ee811d0012000c1e1842303e617342e7809f02aa2f5421d8adf1dde014c762415580060f0c004842303e61b9412c82770201027e6ee8003078654fc08e8009084607cc2e685cf12be003404f8eef14f21d3c3c18eb507423b1204fc1f3000617342e7843b013e3484693887316fa21442478ee8823b002400585bf001239a46ee8ef700063bb41fc800503e600d42e685d3124a003c77286b902020114006859d0e9e3ae4a24839b07320e841d38e1f18f61fe475381312a5e53bc43482351081027e21d849a80a71e0c53c400f83e6173c2e686330012099c77b400b823a002600785b30b0a003c00581f30dca19842d4879b14320022007c00b0af22f3a004c7db03e6392402680490b9a173c5238a85153a2df4004400b80a606d404f81550016169c2d885b50dca1bc42e785d303fe544446d81f9001e544c70a81430c9a247a007c00b03e6003cad6826d17da368c6a18ef483ff014c04f8155029a085448f41b587460556029809f0cc21b942d3879b020216c42da81f3000600d41e1866b0b9a19642e786dd0c66055443781b50f1209941da953514c20f440ff90031dc6295453c8ef51b860fec09f823b12fe4d220dac585093a07cc2e785cd0c6616c42da85a702aa1984372879b074254443aa886f0202000c01a81b505e236f48018c711a6629e456583c71b6906d60f986610dca1e6c08095211c2a003c5f68ea082ab19ac32c827f02aa0984a9a83b482ab09fcaa280832c220e1ca9088a6813f014c2d881b480a7014c268809f0dca1984029918b020207cc2e686590b9e1b740aa97af07461e241318267a00629e2131c46303e6000c7778dc3087a09668018d3282ab027c372866100a6462c08085b304b2158c0aa4259874207cc2e785cd0c66257c08085d304b21bac0f8826327ee0e240e6426383e6040480185cf0b9a18cc2318003078631c47308a791576547c1e28e6d1dde370c09e801682ab07cc801815484b307cc33586f10cb2098c17c900302aa2a841ae90cb0afa0e3a0aac1f30b9e1734319895f0b0a2dba04fc05309a2014c32c86dd04b21e243728661231604040f986f10b9a174c04f944305f60554ab090031be905561d3809f84b2014c2d986e50cc2462c32c83b503e6173c2e6863312be1b743c481010cd61bc404f833f05f607fc64b836307223aa204fc05304b216cc3728661231619641da815503e6173c2e6863312be1694335826129de08441988267013e0bbcad8851485df19842d28669015634b4177426783e619ac3788363075a273212cc05309a20e8c02985a50dca19848c581011bba257c1d082592936145212cc1f30b9a173c9fb8259070e400c53c950118f908f61c8816083ff07cc2e685d718e1014e02983a90756279a029c5c100a62cbc0da40538ad6118c52981f3000606d448680532e3207fc6ee94ff04ce3bbc6e18e83047a10f457341ff921a5c645ec81f3118e5ef4001890f04ce05b46dd8dc31b5207fc312426788c607cc00183c30b9a173cb6f85d71da61d2c6904053921a2f640298e5f03e6000c01a866b0cb2173c2e982672a6a4a4c6c98da71bba54440fc94ff1b6b4c7477a4da79b262f640298e5f000600d44638ddd2a2207e498e490d97b2014c72f81f3000600d433585cd0cb2173c13289e70c6654d44af890f14c224347718a551287250c9a44a5583e6173c2e68633118e05b47058dc2934f400c3d08b728ad7294c0da85cd0ba615aca90878f134e510c75749a7aa420cc44f3456b836a53a452985cd0ba6014c5ec8da7288636d42b589a71b2629526eec1f32f7936d652981b529d20e9c6d3c66b0cb2279ca9a82612936598252ace5f03e6000c01a85cd0b9e18cca889377001a4c7477586b91de9294e1d183a113cf07cc2e685cf0c66257ca0341f38a861b9436e8765075207ca2ebc0031cee175c76941f993ce08140fc8e8693cf3aec0fb8e988ff3) (ReplayFast.packedGroup 6 0x1874b879305035224ec66542718ee20e4c1c88dd30d3e0b7c6ab8d371b2e332c25585550e3e19ec20d811b122e224c96d97750ea24cf4183830504e21b4c3e042df8f42262c6a9409380fe024c16f43038f461e7c6b742df8b8215e43d1879f0b3e35ba049c79f0b82166c2e0807f0af2024c16f82e98b3e1702172cc0d19ae0c0c62a42df8b1615bc16f87a304c634d46aa8d0706e2069c0ec8be5070e506a16fc56f0b161e8c5678ad31a6a355425591cb1be222544498c8310da4cf438b945306fa0e4c1c882c1252a139c4e081551866332419183a7286a27d408d89170e5a0c1c506973503a7074c98e40938b8201fc2bc859f01250b362558b80812719e42c580930f4634d45dc8d0684c71e8c66493d91a0d024e1c8809283b31e8c8418db91a69024e04987a31991024e264858b0ade000c3d18d351aaa155420d84ab0e5a046c4498df110fa320c281945306fa25041ed96430e86265c354848b016a5dd203fc07f0e12024c9d6876b0dce076459e8b490af22d4c2c78b6f1396170458a82730e02325c9f941d9812607642e0876b0dce12a42bc856f2432272c05b81ff1ad209cc8f58d0083ff02dc2c5856f04e64e9c9e581ff1a2e318c67486850e025d420ecc5c10af227540ec425b873a02da049c5790992024c12d8b53167a2dc420d85c10af22d4c2c8856f04e62cc42ab91df24322c9212dc9ad0b8215e4264809303b2040c4588579016e096c6b48d4f04e60294680425b816e162c2bc856f04e607e4398941119f64e9c9e5832303fe345c6f08c6283ff4f5c6228db919a907e69f88d5f19d213e491293d483d3337c4ee86a112dd07662c58d6b1b2a34c420d82730d0a5d54681407f83fe132403f80938e121ddc39782cd03aa1fd203fc1ff09921c242bc85c100fe024c9b887332762075444b81d92761024e2c584c90e1215bc0498a2d243214545bb8b43169e2d6459b8b2b083626c43c0925e812715bc00182c70b16024c34e879f16ae2d045a68b29083612ac5fa85868127000c16395ad0b161d145bb8b43169e2d6459584ab23961cb408d889511264c2c43e850312ba0f6c049906520b204fc4b493351dbd024e0788093286a389c245961d0ed21d942fe86c30c124e545b5407f935a01fa0ecce430d7e0e9c71841d5800605341728d28818b000c3bd8941031901fe2e0858b03fe15e42b795ad00fe0584062879f0d3a48640bf8cab19da187c69e870520ca2f2435f839f0546135a0bfc56b083625bc2ab8ca123be338a062c5c10b1622c42bc81610e8a15bc0628d711aae332c08d891720ca41643d28969110e2412062c57902c215bc0628d3f195a3474677811b06e2419482f86bf05d20e8c6fe40c58cf203146488bb91931031606293d919b5031633c87450836155c44a889925b621b498592c311e20b7c9ea92e3142a3394625811b122e1cb46e0834520ca416482e973513ba1ae43598495152607dc2fc407f800615e42e081ff2b5a162c26487090e8a15bc163856302fe03c4b1d92d903d2057c04994351c4e01fc06287690eca182438c8731009e3624ae3825b2c3a1a640ea8d711aae332c6c782631869075633c81f9086a106c2ab889511264c2c43e81d503b2352c5748c1683b32934255811b122e140c67b862d0a5e4c74441885f03b230a41f181d3076e42220ecc1d70bf10756985841b194632fc5fd84ab0b8e5db42fc845907ba0f7c13881d503b24544bba44359a2a32646958c0f04c75dcc2aa41f99a7e32b468e8e0f02364234844843d1e4505fe001870909920b1c2e0857909f615bc0fc8d371ae2355c6658555023622643f2817e83f3000c38484c9058e56b42e0858b0af215bc33c843504c6106c2ab889511324b6c40892ad0fca23c497185cd02fe046c6308dc1072659f46a58c172d322f020bfd5ad020615bc0fc906520c20d940bf45cd987e0e4cb3e8bfb2dee2e62131cd15193212ac08d872d1b7e315c1be823304c510d6ad68d3f195a046c0fc84350afb0e4c60f41f9ab5a07e221acd3f195a046c68e836506fe0ba46fc8bcb1e5a3ca46cf84351239158e2c5856f0d3a1e7c2b180f125b2024ca1a8e270ed21d9430487190e62571cb0e857d0ad6106c2ab92db11fe5d6a2beccab1a7a358c60e92d50b0d158e3cf869d0b1615bc2b1856b0836155c96d88ff24a632841c987252eb115ae4b78d128ac71a74ad68cab0c3e34f42c388fd1022158c0fcc1f904c7386482f41f9ab5a56c411981f9093e381c128826304ce26322b1cd1b06ca0dfc5e496f12ec5147e15887c886732ddc5a18b4f16b20ce456c8b1a88d311a45a7858f16b111a62c88593168907fe0ff876b096e1b9c38493ad0af215bc67d85c10ec211a40b0963b03d24fbc1ca858b04320e9c1d083931d4a1b0c34f856316ee2d0c5ac8b1b15e6147c6dc45638f3e2d5c4b78b4c88d31c249d685c10b161dac3738cfb24324fbc234851513aa2ddc5a18b5916360ce46dc45158f3e2d5c5a68b29014a2cd224fc3a715a907fe3b586e70e1215e40ff8cfb0b821d8410c93ef093e20c4247449f896e123c0b0963b03d20e9c1d08a9f1d4a1afc6ed8e3c891f0e9c1d08e7d171507fe0ff85c085df16443c941ff8ed61b9c38493ad0af233ec3b0921927de0bbc0b083a7074207fc47142ef8f3e086425b856f08d258ec0f490cb074e)))) (q (q (ReplayFast.packedGroup 6 0x2b4c6c683770836111428b809b07260dfc619964318f6076c9ca91932276185c4ce45018006128c25089410a0214b61a08343123d14061be8447076a52640888c6a897301fc2d3856f072212e226bcbc11a2a0274b4d44b98946128425c879d0b221e7c05b800d07c21b343b48cfb11ce123c39884d71a1e5e0c62d44d7895625bc31f86490d42246c63944b9892612e426b8df289cf23bc1e1972c89af155496d88f109b2135c45044d99b8e34c4bc18c7e89af0df426b811b0aaa22643f5858f095634c4006868520de1be43e1816d0311135e08d855511321fac2c784ab0cf21e8c69a841b20de5dd404a8189016a05b42b544c789922704b08856c8973128c25083e10ed233ec30487190e62123c25c8c611a2a328c6a5978311de4c2c9ca8393182d12e62558555112a4b6c98588f109723264bc18c3e89731dc43208c79272a27a2247c5d106fa0a1408889c480ff160c03f4431864a1622217cc3d2c5a323a177c21d00190ba66c181a92cdd0b1e34e86a11b0d01fe174807e83ff1e8c5a5411d8cf21a1459e407f85de4d94163807f09b615e408e81ff085e2d3459a857916ae02944588b28885f01fc08e82c70af2136c0ff88b10f3e2c945a48b53014a2cc20ffc5c10b1607fc19c42c7823a0cfc2e0800300fe131c26c859b0b160b1c2bc84db023a15bc0ff83c7085e2d045ab8b4d16522c64255811b0562472444992db27ca23fc280858709f21cc434e8b64885f047403f80030af2136426382c70b16166c26d81ff078e1e7c13943c789f62d3c5bb8b4316b22cac58d872d0956472c38082b111265a1443e880316d618145b142ef867e04762e0859f0239092643a852c82ff0094015842f0c69047603f811d0b8209242bc84db0ade10c42cd858b02c215bc0bf83c7091e35a400682ef1a5d123e6f183df8d3a158c96d88ff0f425e646a943c7878615bc6ca8d091a6e35c46ab8d97078e19ec1ef871f095651a426b893b156236dc642417f8b1615bc742848f02fe35a4177800c82ff1e8434e817f1ad9123e6658d091ae2355c6cb8721056a0f7c25589170e9241f2218c58b03fe22c42cd82f985f210c434e8d691a02353c9d38162886305fc69e8ced1302319a17ccd09097235c45588be91aad092612485c085df106c273427f85de1732124c2f904e615e42b782490b36162c2184249800609cc26c84c709b60b1c2cd827f091e0e8c71982672cd209241b142f98b360be226bcd371ae22f9c1ef841b09ad0be62bc82f904e6162c2b7843184e2379217cc5790b36136c2e8963b04e6162c17c83650006131c26c82c711ea1dec2b78393086231ec9d287190e62180434e937311f623e499e84270ac634f46558c1d18ce358c15887ae8c03332c6428d571b1e30d4158811b03b61d6c35c908c85f358ec17c44d7813a4b4217cc003098e136416388f50b161dec2b78393173a10c463d93a50e321cc426b93af26e623e421385631956307430f82f91ac5135e6658d57186a363c08d82f983b6421a0eccd6b0b1e354208ec5c1023a076403f41ff868a0be43b441d98af2136c0ff90030b1607640068d6b1a62340c37c84d683b323542b783c728d218042c587a30606341c1ef837125b607649bd893b17c918062c5826384c60c0a0ffc8d50c021e7c2cd88b1016e15e42c5856f03fe37040fc46019162136c2bc858b0ade180447386251ad634c4681841b0d0a5d52312c56f0cf20f1c97182f90bad1806447924307be33bc9ea8cac8baf12e462593d718d10be69f7834518461ba41c3899905f1047608e807e888f0df44a7411d8af21704139811d0606000c26384d9058e136c2e885d711da4cf42cd84470f3e34fc65682b10afa1cb408d87af060a37a46b245d78cf215bc97184478f3e31a208ec2730cf2162c26d856f0f3e0f7c44a92db10da23c4971811d088e174e3d18d34888f19e497183c30836110c223809521060df44ad94690d722a0208ec79f09b604742e88c56823b26b400184c709b20b1c33c84db0ef60f0c2b7841b0f3e155c44a889325b621b4985887d11e2110cbc185d10726318461f85d309561cb439886050d524e94228811c8ba7174463c8bf10d722bea2e8c37d18450e761ce8d6c86eb0dd4572836b15c1173e1c88d088b9b355c2c78d708ad72f742b641178f0a045c37c8d808ac7155c46b841b1a25145674a8e9723e9096e0888156843b35ac653821d19d1024ebaf8d8e80ff01fc2bc8093001a096c6b48d2f0836139c1748d9489cf15bc2c8855725b623fc2738d0104e61702273c71b286630b410e8397016d096e03f8093001a15e412d8b53167a0cfc2e086f904e616745988b49136212561cc8b2484b701fc049800d0df215e424a8d170d0a400c6b585c10ade09cc67483710f0a239c92186af27aa096c60c449585d2125226bc3710f85125603f80930b82162c1398463801a1be473090030f860dc4681409380fe024c231448b8f462d52231c2e9067d116617f811b11ea41ea21ac71d08c50f7e2c585550aae106c2cd8d1485bf1c5c38a93ad0c661e3c532409380fe024c2bc82df1ada17042cf87a11ae10b7e2e0859b0b8215bc2cf82de873b34146a98cc7270630c216fc58b04e20b7c34e87a112de354a16fcd571a6e365c68484ab0aaa1c7c0d3889511322f9c9b492c32c5a420c38a8d830df6) (q (ReplayFast.packedGroup 6 0x15e45ab4117800e026c0f481170af21b4208bc07f03f2169c08b41f980fe001c04d857904fe22c469e85a71956046c0fc8583017907e608d961111ea1164799816d219642da0f4c09b000e15e46b8417fa3ba05fa0f3c45f0ea23eea0dad0031b89026e0da809b00fe169c08b9002836b026c003807f0b4e15e46b581170605026e2c1809b000e15e45a9879f16b1026e04d900300fe128c250809b000e0f842b78579116233ec398879f1a2e34e46538d5f0d0a164c35081f92f3206d447c939318c5026e03f80070135075e1ae83b48137169c2bc8d6b1a3a29d45388d3f0946128418187a311620f846568cfb0ed21cb408d87310c12359434d809b02c233bc1b882b527aa02f41848847108a4b0c0eb930b267a23cc2fb83052f0613c41ee90df032a2a4a05ec3d12b5a41aa04dc1b518d25e0c477930b272a15f2003c583000e026c5bb807f0b4e15bc0f38b6f0d3a2d045a684ab0b1a1c9495491c88137160c04d800700fe169c2b780bd03cf0cfc08bc70903ce4ec421b83e8817b02f42a78469067e045c3cf8b312736058c5a44117823a0d143b484150f3e091c59e8b3119a617fa05ec54f08d205842498b4306722d3c34282d109565d34871912320de225409f80cb017a21b40cb902b2e6a1fbcad68887114e14bc06e81168137001c03f85a70136069c19f409b894612842a7846901360cfc38488b107c21d94398879f16ca2cf45a48b250d42484cba6409b867e22c40da83c6800f160c00381e90a9e026c03f85a70ade058425084a3049e12c43238643058e0be43a083370a3211cc2c88ac30a26135c12c8d0506a6320217ccb05158e164420d9628849f128c250824f05f20cdc2c883df001a144e891875122090be62a7859107be0be408b800c849f0f841278cfa8007000c289451780061c1a26ec00309b90496001812489e7000c279418d80060632284c0030a1114160018a10863b000c18e450180062a4226cc00319b1135e0018c6c8393000c0e444cb800656da263c0032d4d12e60018a4e8497000c12544af800627821acc00306b112b600189768767000c1d9448f80065192195c0030655118e00188ea8897000c265444580062502221c0032b0503f600180fc85c7000c17144238006522a1e4c00329110c5e001875685bf000c22542638006309a113c0030a0902460018090844b000c37a40078136153c0f481611a1234dc03f85a7092615bc25084a31b2a098c6cb83170962190c6c7869b0ab22f9c0038741066e17ec28c811f07b60ef421a8397076a22b461a836524465e3a003c56f1a1236546c7869b0ab22f9c6cb86130e3a171c276867b08362b6c56b8ccb2dae30d416f8c85156258b437e8457108e4c14112822710da4c2c25784ad0f56110c21a8861000d0b7e1c382df2a12136c72243179b2e342469b841b0a9e17342ab811711323214961962c84c701fc25184a102c22b5c2b7874511620f8432385cd034a0be20f4c09b00fe098c0f44271a19615b2131c56f0942128c13182710722190c1638591062e34bc661841b125d0c5e2c882cd11f2109c2ab841b04b109c62b784a10946098c2b785910ac6224c96d933d11fe09c41c88651059a330c63e8d4f13b20032166c69d0f42494c66342718b4e0df4263850084c71c241f086470eca093e38c8731058e1644954856283d3026c69b807f0b4e15bc25084a3049e365c0f495b12c2202bcb10967d114e00841c8837f190a57c43c78ccb064a32ea0f4c4931a6e1284251824f1b2e365433d841b04c612c41c886430a02332c6c78c850c260c941588271059a1c4c9d683c3088621ac96481e8859b365c6ca8d8f0c26360c319896b15020dfc5f342718f1e146c2398fbb115e229a131cd950a9e09fc138424f8836153c38488b107c2191c3b28ccb0ed209fc39886090aae363c44a930b03d34e541c98c348137160c04d41a7800612c43bd8709276224240a38a58822f448c3a68751225644141a183c8813707a404d807f0b4e15bc8018003094612842a781610926069c25894b9022e1d042fd851908e60e5c18b8ac318da1bd44bb84d90e2623bc12786331cde21b420d84451c720254211411784b6045c55884d911ce490c3d1834c84b7340c0068d31016e0dc437c86852611045e3d186791a0e34d46648d8d06e2106c9ea82b50d3654b49618559186623cc5f29509022d069e2a7816104b60cdc0d384d911ce223c2aa8df2834f098c891910508c61d446838d551a6a0dc40d3910f070e2f9212dc25b04c7163c6f9425b8a9e098c23141e9813601fc2b784a109460f843238cfb0e62096c2c8879f281207a212dc09b00fe12842518647116215bc12d8ab1091e34546988c57193219e4166448f891e163c6728ca318c2233c9ea448f8a9e36e42eb425b8a9e1d1425084a307c233ec398804f0c8e22c40b084930ade06942c78ce5194635449ea884710da091c33c84d6848f22c4365838702aa096a0d2c2d10b4e0f4489190e3220a136cad68111032a44540d2891f07f607c454941b5868a123c3b4409b80fe128425184b90c8e400c1c8856f00fe128425184b90c8e12c428085a72972124c45084d911de4c2c43684ed013634c40068c7f0d0a106cb05844506ee0c9415883c3012a02745078be102060dfc41581b5028e091a04dc54f0cf21e8c8418d35159e) (ReplayFast.packedGroup 6 0xb3c28f800d15de0e2ca02838d24ae1bdc58b8a7f16be4e549f19569115a0b4c8e3451fadae48e457644b98b8e0cdc3b982cf04420e6c0e686a329a612e4344851f096614bc32a841b2d122d4a297d2c3257d12ce0ed84b28a3f0884006829104ea22fc1b2925716bd12e60ed8b3d167e12ceb4a92cb2d310cde1ca89dd072a0cdc1cc8b1c866f0e54056940515ca2cc41678b330c26562c2c28711172a0d945858b2d064a147a17dc2230e52076cbcb42c38e1201c2050c599156a02842bc8d190d0507365808af50f3e2c1c3d189d516050696255858f1365058e1618336822f1bcc2649294816314c42a18585172a534c387878b06ca1e1c33a869305f65e941c485450cba12cc25c80b102c206940b18117179633bc6b78d5d19fe31a208bc5310a8616145ca94d30e1e1e2c1b287870cea1a4c17d97a50712151432e84b3097202c40b081a502c61a743d08ceb022e34ea0b1c1630a5e07345d187a1174d14be35b8cda839b05842b9809d1e890696b108adf18de02ca0b1c163039a15cc0d241cd839a315c69a85491a49073634e87a10e0a34420b1c163176a5acc5d941638ae6058c5e08b8d17ca12ac38f86c482c71e840b18bbc8163058429780b117622f845dd8ba10ae6058a058c557188a33546788573013a06ac8748f45039a008c0584557801a08842ab92c50a9235f4b158d408aaf31fc62d962b2461152611081ab056657fc962452f99d2345c278cbc518c61b046ac44b98a4a021c1cc800d016e12e46748bc518c60b6c6ac44b989e212e45d88985177513c666f898519a912e63b8822125d6211c422884910224b6c25c8d0f1a4237bc62944b9844236c404e8d41048a316a17dcb950a8614c429282fb2d12021c5a98b49001a2d7425585c50df65e941cc8b31164a163c44042fb8a62150c17d85850e1e1e1c32e878b06ca534c5ca8545097213c4006869d2f4a0e2459984b323ca2d52278c4b90b0a1c3c3c386930f162e54bd287a10a922bb45ae96c9166112ce38785850966203cafd88192e2912e6298854305f6161438787870cba1e2c1b294d30a8a2dd45a197a507122c6c25c95fb0966203c40c800a89732cdc5a7846916b212ac20d855a85f70bec5a7871f16e9117e2c78c1087cf31dc2c1849d08420f9c2468d4d251e198c33384b92ccd116636d86ed09c910be1ef8dd287d358ac44843dfa00630bc3d18c3286eb0dc4731422b845e08aa1b3c37506cd0f7680d902b030a3ec212dc1650732096a1e8c5a5000d0b960da900305ca07621e3d4d709121aa466e439d9b221f7488f425b800e16c42d2816506ae1df42bc8583099e1344260823d073a096c18e86630cda12321cec8a704b756c412d416582ca001c1ab856f0af20e548018525073a0c0c3d18d55122e33221cec3c7016d096e19f873b104207620f6c9230769059600385b10b4a4edc1ab856f0a8a15e42c184cd09a215040b0900302ca09b445389b504b6036c977808e82cb05849db826d114e0594471825b016a4bbc043839b16ca02dc5808843166105969db826d114e0e845178a691456096c97780870736023c006807302ca07b44f18a650e9e43545538ab31285096e3be833f1042096a047c0bf004a023c55c41d9873a07621e3cd51122e35aa1cec5910b2634e21abc543000d0d4e71a87511c8d0ce6ad382f4866f06ec17a43098d524c4ca5c83eb2f2612ec4cb42f98e42509a172c58f1b950b1e69b85d31a6107e6133836283d34e6427c40078b0a001a0d2c5590d6a0d5a08ec7a11679045e3828981178e0e346324007822e069404d800700fe27542d3839b0ade0e640fc92ef09421ab424e84a322ce59cca248129025601dc01480210c760fb405f811d0832124208ec11d23b607a42c782c6823b2dcc0068b6716662c0c5a58b55023a1a7c2e38223095620a20fcc9d507320e6c97791672ce6229c05a847303f207a412782c7969a1e8c5a4424f8b1e091e88c906b09ee448a084c109166907e65b38b271666210c58141e996a61e8c5ab41a597a6045e1ca8006813701fc2d380070942128c04d80bdace6459c977839b072a49840bf83ed12a9026e03f85a7000e459c19489d525de15bc1cd8395013602f46b18d691ada32ac67696d7183902f60b08117017a352460a8ce31a9e5b5c65040bd817a212496d8554817b12740d2858f0a5a02f408d842e822f0e742c78d528137001c03f85a7072a0e6c13b871922ce0ca44ea849d25de15bc04d81170df21e8c68b8c192d5233a208bcd3b1952358460d8ceb0236076c1b883088137001c03f85a7072a05841cd91670652275424e92ef0ade026c08b81e903f21e8c68741f9834a1e8c1918c951a4e4e9c605979119a907a608b8685083607a43d180b727964e9c6088cdf2a5a35120f4c4ab08361a142c78df10f465d546224117801a19e40f482e50cf2045a0f4cc9f1a8e3384609843918b9045e20d84ab0b1e37c4baa8c46813701fc29680070b4e0e540b0849d22ce045c04d87a3034a343a04dc07f000e459c19489d5093a169c9778d11009e026a08bc07f0a5a001c2d3839502c20e6c8b3856f0d0a045c37c87a3034a30449018cde834b163c289411788361a1403f852d000e169c1ca81610736459c19489d525de013c04d8c9f1a8e338460983711b9d026e24e858f0349001e04d8007022e))) (q (ReplayFast.packedGroup 6 0x185e02680490c02146c30b8a570b22492451c46178b26163c9248a768c1b447435f90fa8c170d8c1d482668bff28642ff8ac48c03013402385f90b6e12222ffd00314322af22fcc0470092229c2fbd2492741156e02680492242445c27b90688aaf0cac94a4523888a0e443a144bb8f3e294223ec79f14dd0e2621394c283cf079c4a8806300c2007400d8047009201940338337059e255c4a6871b0976148c1c4838b0702248448c892d08fa0574a508397114e4b0c0e6858b120250ca291c1e72b16254225dc1e712a210e61d2958a83cf079c4ab879f12890dbe0268047009227420f3c94503ce1e8c4a641e7872a24b40f3872f1af224f4031806100ca019c1cc839b27de249c0e6843912410c261c983ab298a2a1c544848c824351ec9a384e30a321c4c22840bb8b7216f4b9e855a802b4fac20b92e7041a1cf4354969d0962148c0a4807d002a122405d8824802b12c4291814927d614cc973820d024200549ed8a410e260dba090d3eb25ce083439e86a92d3a50ec09084bb0a7629aa08fd3eb25ce08342ab811f123e0c222f6c3870bda1c546128341243517d60c28fb28bcb179411245218a42320441e8b888a434b3c9808399187617dc290442389560ad421187810be917de2c7916718b914862908c47056a4f5c58b45d78b520f42288cded1c010f7645384ad07b905a6871910f02d205b48158f47095a0f24453436f86de14449db45d38ea2437a2acc5730ab117461be82c116b5173632794c28a8f1c242a3874709c657cc779960285cf03dc99942c585ce112a091c1450f1e0b1409145c18db22bc22ddc0ed02d65ca22d2c3ff02821ee22d1cc590b2631a22c4c4151265156e2588d84878f05848ee83c68a6b05d4a1795ec892303c4045924902bd122e2ae80f1286909ee10c899084e3047c3a085348317066c0cc807c824b09c45ed407f80fe170a025c33b0092012c6ba40bd874e1fd41d5818b0922492405e812504f60ad41cd848b0ab6307469e92bf108a4cf43d794b11ac5156e24580bd04f6062c1cd83990756167c13c94b10afa30b46a78d8724ce4edc08d858f270d122e1d1958a86cf046c17c427596fe0d9a05ec27503160e9c1d183ab0d5a168c05e4275824a09d42ad837109162d4a2add16704ea09ec092818b07360eac13c8d391832101e17d94b11abd09d6092827b03160e6c1d5828d080e4efc42492db092209e400687210df209d4608845f09565c7450e4275856a09d42ad9687095652c46a2455b8b16163c9778d44880f062c1d5840709231674298857c880f049413d87830f020dc40c583ab080d108e3968958880f52c413c9419260a12ac5a4436f88462f5a0f6c3a7276102f6b39842b03da123424880e9080e02f213dc399016e062c1d58279a2ce167c13c4125874e0e8c1cc8395024a09ec3fa8c8c84f7322cac587a3191d09e6043857c83cf14e40434125824a0e9c3fa4125824a062c1cd8399072a0eac14694b124ce27742cf827903b615f413d836f001a459c9db81e70e9e156a2bec0070b790dbe8b3808684f3300c12bc7a3180104961ca82770e6e27741cc92670f320e9c1d1839b0756049413c92570c660dbc5be825719e10dbe53281ed13f909e61468d05180a34041b78613016a09e2092c2770f2e1ce436c83a307360e641ca83ab0eee1e3c47a8129131e508409242578c26182c6794125966a1a5c719812504ae03846808c051a0a242c4c78ba51416292425989be8ab70e9c1d582c3124643b21b7c1db0be60a3416187510e9e09e40f3836f04f644f21b7c18104f6423a161d1391fda060484241e783b6156a0c5c3a7072a0eac024804706de062c1618a0903ce1e6413b455b84f244fc0c090948587062c161436f874e0e8c1cd8399075615f41b7855b059e27941b889268ab70dbc2ad89e500c2019491c82ac8ab7277c3d189d686df35e4033828d0b12156c1b5836f06e2073411185a5154a26f44bc800d231a22fc2f68a8c8b4b156c030806500ce0ab48c685a50f4626da2d2c5ed0f462a74542860d265d156e03080650b76156c2d289a08b7701840328aab0b4b1c3ca1082ac8ab7088c15a81db0d46156a2c4c2b51af20b3c2c48aab1342076c35182230ab7156c4a488148b130dc40e683710e5e088c2c4872b03b61a8c2ad8817259217e430493888b1335e449e457d80920eac1d180470b3e2b022b5c0070b75158e2d485a50135156e9c583b48aaf01249da451f884604aa24acd0f0a3e345424a8d13059e1e84688451f892a344c16783951a22333491c8b952f522ea46858d0f13a6313224ac55b199a12541b88b38892b155c68a84950ab633342ab8d150732324c15a856325d2211499e88472616147c68896d9296234322b1c5571a2a156c66682230929147e2ab8d150e5e272c2ad8ccd189a0dac2ab8d1513aa0ca4a588d110a3e324a2adc557072a34522abc79f1a1d15261b8925b04424dec97492db2ef114be1d290e08a3f34341cd83252f22302224ac39b18110e3638691d8866f52c48b3838d066e2d1c1cc8b230e1e534cb44940516762d44575841b0956163cb5a970c871b0e3424a91670a5e147c1c68399010e0e5458f96890736167c0b08b21039a163c1488513074e43ea297c38d059e0e64593451f871a48e41cc8ae2871b0e3425cc39b03990e3625c8337056a) (q (ReplayFast.packedGroup 6 0x141c09b8ebd09a600ac2478e75000a3ab209bc0f708c23b0458884ed0b92171c09683f12b0104c609b813b1d7a04b4429885f026104ee17f8d990b96171c26984c3091e3ab4102813983c23a2418c831f044904de02d8df71b32171440088090fa249ac42a8867025a3af426984c3091e3ab40028e7500563b44098c12f162238da097c5c90b8e13b42878ec107ee0f92015c40f07c2586c49f8213005606842338a292b1d04b62e485c5147a16dc761405b825a016c75681491b3207dc097412daa42052417f8d990b96171c09687ff03c204be744831f0a1104b602d82d11d5a0bfc02c934e80b7366409640599b32016472e8137027e04f40988df71d8e3ab4709805b025b0c2c18a832a80b7016472e81311c2604dc6fb80ef027e3b1c02d85c90b8e171455f94db09da135476095cd1d79016602d80590b9217140968e3705ce384c09781331bee3ab418987fd109e04d41e68ec709aa3af2096c0590b96171c2e282ff025a3b1c09d8135028237dc7098ead06223a240f0880124d6548416882ed0c8d04b617f80590b96171c09c8e13025e04cc6fb8ead025a3a240f0880124d638dc189c5cb0b8a5cf44618648825b04e470981331d5a04bc6fb812d1b320c4c284464985a2191e0d88e74827304e4285c0f71c6d04e617f805b00b204b46cc85cb0b92171ca5e84610a1613b476083e510ca201c0f08e8906220c64756832b027237da28ec4ad06561472320c39504ad18f6298857c85c30b84b05463b96662bbc2908b5f0ee60884b5f88472941107e2d8841e80cb018c00380648c6b1d8c3b282130a9a062c03383b48c5b0d142a18cfb1b82160c611876929321704088961f0426091a0ffcb490c6a2d340ff862d13aa2d3a31ac62d066e2d3a316c62d169101fe2a1807e8c5b18b4167879f169918b63d08b4a883f16d4003441d883a107c2f540138026555a315c58f2985147e28f8625a76e1e3ca3d461f9bf647da19cc2c1074e0ce21d7d5ad276e04ac094898309ca138c014807926c10e0e2ba855484af095c2cf8625180d095e1c18bfd04ae49242c78bfe84af0ebc12b8c04875f1eec0e687750c3e05842c280b12b160f741d785128707095c6028625180e1ce42ce83828c4b187c3d08c0084af095c30fcc0313aa185e458839e8c03093416f45ffaa4217ea1eec9b90c7a040c1ee44cb94f614821f5c2bf0e2e56b4265831525290cce19981bf0d01047e12d85c2802b0fac2cd8015023e146a2fcd4710769078e30e81e28bef5b245ae40158b360fac00a40dd8cce197c06e82628aff052423e4049845a59f438b927100d2256ca6480e1042a012430a85410afd127e2a187310906127c67d45d78b520d5a00dc01b0bad151e00d854687a3006c1e8456b803615aa2bec01b0af901fe00d807e8317006c0c54279803609e22b1c01b0ac5059600d81648457006c115452d803614b20bfc01b02fd0d5e00d8356800f006c003425b8036096a04dc01b0135054600d81508be3006c75545e9803618aa29ec01b0a79175600d8dc88b4f006cb72402d803600b21e0c01b0781102600d84088ab7006c4d544bb8036247a24fc01b0fbd11f600d897c88cf006cae943e1803617a21dec01b0fa500de00d803685bb006c16e439d803627220adc01b02b5056600d815886df006cac24269803609a21a8c01b138909ce00d89c0848f006c98341f9803626ea0f3c01b136901f600d89ae80cf006c1de406580362692031c01b133d018600d899a809b006c46c404b80362652024c01b2535011e00d807c803b0f8400dc04706a2018c030801d003602c402585c3093a02bc2ad804880971614023c0470976150c2ff404983ce007400d829d0bf20572023c4bb06a2091c030804d003a006c02380490bfe012c233815f08fa25ec2d38065170e237c1cf827315aa127c1d181f880cb0e7425d824708ce011c026801b03ce00740af8351009211f44bd85a709d60dbc2ff8061015e01945098e11144613dc82c40658e1201241a88047048e169c501836f0e8a079c031801d00ca019c08984db1b820d1452e8bd10ed23a8c31b85d50be20bdc17888551ce222144a5447d86a2011c024801b03ce0074233815f06de12ec2ff874500c601842b785c3093a02bc14e8a971cd6044c1d083a307ea0b445e8898904025642233c597048d0e7625d824708ce166c1ce446788ce011c1a880490bee16144bd446788fa12ec1ce847d0976119c2ff45f983ce0a741ae8a8288fb15bc2fb85f92c0a12ec123859b14ae11f452345f986a2079c0318061003a006c057829d0ab75ea408944bb8b3e091a23ec7a114950d4612385af0b5216b4026801d0036011c2cb859b0b3e13ac0af8b89073a156c12385970b3e16bc023804d09d62e241a88a6308fa29da1a8c2470b2e166c2cf85af008e01342758b89073a16b40f3819100ca019c2b98575157a28cc56e8c7712561a74a3f863713ca30ac3d08350873b291c25d8a56848f079c030804d003a006c02486010a362f0c30b839d048e286c2fc85b52492057c5cf8a38848f492400d804d0c2e180400e804902be091a30bc9151786013402396150092180428d81e700c2007400d839d015e185c6bc895502be229c2da8277072a1b641d583a50f12099430f858f0ab6287c2bb8a6e8c3f079c5238a1b147e28e44f7896712c9) (ReplayFast.packedGroup 6 0xf3420b814f0b96171402e83f907e23b0c76083511d3a00d472e801701ce20040238cc124d639d40d881af05a208d411c833d1b6500d60028e130302060c6eb84771d9d004e0098e5d006a0fe41f88ec3007e3b02021c1811bad00fe0028e130302014a01ac0131cba213c01a802a807317242e383e280570014709804100b2060471b8dd712463a74068805f040207d410181fb1d5a3a247688e75033e0c341438cb88027216c4038013002f001470985c707f60fe41fe83f11d8e3b0c7688ec102a6039c2c4815119823a247568aad1ce9004e42787d910aa21c4429885f006a001470980410b9617242e380131bee03b4a3785eb002e36cc0408099012e375c1f18ec108e6125c7614017802621544428e372b8210cc6cc83c91bae0f0c2e485c5002e3b1c2db8ec301920f2a00bc0051c260164292852909ea3b3c2d484e28027004c0788e368027052c42d87fb0226004c7638e37005636cc0028e13008201642e485b71d8615040c581f1002d00ae16885cb0b8a037cafb95c1046a06cc73a81bf03761a1c1e0401380263b2c42a888510e20014709805900563b3c2d78529269a3b0c27b843b0e9a1d4476086d51da23ab474e840b009900ae42a8885000a384c02c84f50a51004e0028e13002613d42d48ece8027215444280b8800b0014009803f1d8d004e00280131d7a01641fd80fb10aa221429484ed0055004e71b80050f1e37dc01880131d3a00e476180d500b20b9c96b957511ea39747568ec709da08041ff80b9111622243fd889b04164c0c098810b1d82010c73a8ed11d12067cac3403980723b1c002803faaea38da01cc0131d3a103401c805700c201540a38ead1cba00143c78df700b6034402c803f1d8201141fa8384807f00fc029c4731bad00fe0098e9d081a00e402b806100aa051c75682011cba00140688059007e142c09584ed00a63b04237812c80a717242e383f500a50186018802f1bee36cc0a180e3008d015e03b8055800a43f471b4039800a0b9c71b4013800a004c20680391d5a015472e8145138e0d440f8820f1da239d402b8ec7021622dc93581310f1e37da02bc00500ae4eda02ac00500aa03ac0308ec681d7004c01c8ead032203ac29280590b92171c2de875108de3b041fa87cc81d714940034055802600e4756840d00ae0154763405781d205242bf8351149207c41078ed11d1204bc73a4039842a00e202ac013081a03ac27680550172100c02b8ed0817301642944057864637dc09b80131b32172c2e283f51d82015ca308e7480af0ee423885e72b1e11240e440558a4a004c20680eb026e13b402c888b1106221c3fd889b10be1fbc0858ed100aa015c0cb40559bee04dc0c880130b92171c05c83e500aa032c76081311b660ee45038e7481d713b407480590286169c1a8804714923ab476881f1041e3a2473a812f1d8e1d4c20182490215016e0b3816b1b6638dcb088eca80270e9c756805b1cba004c07584ed024e04de09b8df702ce05ac6d98e371d96038422d4137800a1e3a093ce5d1d863b1c1ff80d301733b1c72e80590a52221c3f789708107020c05c40eb800a00ae285812a8027016c72e83a71d5a3b0c00280590b9617240a4840f00563b4410b8a99048e375c070803f1b6600bc040813713e6049c55f80eb1bee238c00941378a1a04b60c28ece80570524069800500b2172c2e48205080204b473a820f008e251c0708dd71b6600fc0179481010200ac2f580eb024d04b61028005006600ac030c9f31c6d016e1d38ead000a04b4763840f07c2018402d8ed115fa083c7448e75276e04be01985c70b8a04bc01581eb10c904b60728145074e3ab476180590b96171c1ff812d1492011c74481f1042e083c0218ed11cea042c01988b51176226c02f87ff052603240ef8db31bae09acaa9412d87fe051400285c90b8e10442028ed11d82042c45a885f2b7e0f92077c4d51bed00161878004807310340748038800b0c6c74480051d8e0bfc2e585c71d5a07dc0f0880110aa03bc0968ebc81df0bfc756831b1d1207dc2e585c703c220040028ec7101222ec0858ed101de37dca0b926b026239d4b0d85e7004e008c109946d1c6e057c23194688263172c2e282d7036103be0028ec71d5a0bfc2e585c706363a240fb81e1101222ec0858ed11b3203bc0a181311d7a044c2088681058a084c2f387352ba904c617f85cb0b8e0c6c74481e1100221540028ec7025b17242e287948217171c2e28753040a100c31140fb8b9217141e6405b84120182015c50f1d82011402c812f07ee5762002cd99000a134c261831c800b0c3c75e80fb0056001472e805b1bee0bfc2e585c70b8a3ab4085812d0e26133c765816b02623a240f0880110aa0bdc71b8ec10a1e5622098c2ff05fa1f5c73a412d9d7a03ec085805b05fe36642e585c709d204e42e485c51002215451e85b11d85042e6cc81f7040a07f47448ed11cea0c6418f85e481f703ec283965e8057001472e805b1bee0bfc02c8d990b9617242e385c505a21c5ca0b8311091e3a242608ecb02d6042c3e787d50ffe21640f0805d079900160a48d99000a0ecc1f5400580b637dc17f80591b32172c2e281311da20f8474e8005109e04b475e84d3098600ac2478e751cf63ab416b81b12ea64a12002c1311da2016c6fb8d990b8a1f643fe8e371622))))) (q (q (q (ReplayFast.packedGroup 6 0x57ec077400b81f6002a085d0f90d7e446a07dc3a523c1002e40990e10e2249d40058095086605848ee80ef094e1c3c3dd85ab0d5503be1ec870f00f2103c40c8682801710cc077800b1eb6594c870400b869e50fc08289610e220d3c07d95fb2e7a158400540fb859e03ec05885b8820b05847a240fb833250fc2db8fa907563df407d8e0b1f5d03ee3889275295a10540a88f6b020e3e2c07d8f1881df10cc388927501de0414a1f83ab1efa0b3c35d86bf1f5e3e8c20a968d0b6e366c083c711022600a425b8ce681f716dc07d41059eb65884b9d86bf22c903ee7d4875105ae1482077c813086603bc9248ce881df153c0b08f45287e4382076c69d0e4a4792059c4d90166037c2e140eb8ef20d8a072c0750a8d03766ed8cc481af011466940a380f6028a06ac5750a91034e3bd867281a3131428240cf896209c2065c53d11ed0326a728b9681830e1c2ea40b981c212ba053c35108fa1da2051c71307aa5714a6f40818102325a04ccb852219025e64b8ab10103400c3d0852106d23412030c173067d017e172827e80bb152c317876880b71e843d18bee80b31b843074057a5ca376c3d0879f0a420dcc5f14045808a0dc41b68bde808b2e841bc8d00807f160c1eb878d0d1a532c1ce40138b3a004a018d363053d00060008e4b079100067a2802f1c9600fc25690690082015c06c814b008a43bc02c90f9019a07d41d483a5220644340998301047600c4874805b04d602fc00080212236044c35f82d12685016ea7a829907de207c0c5883904260cb43a79128800316dc2398001224101661d58056808b0eac06c814b1c9612b483480411e8a00bc87c80cd00b2446c02e9121008a44a4200805b02660ea4881405d805e392c256906901b2052c87c80cd00b2446c020813507fe016c4998d730816444c88b843d076e06b202dd11b21f244a425f820326b9016602085af0b6e16248939121225204d427a853e8003000488b405780ae11dc2e1805708ee446c7a290e1019600fc26a911307f210f424091172bca2154438849680af00fc72584ad0435015623c835901ba110a029c7b30a4d013629c806e808b105c4994043a8f633e201fd0291e8a00e6081809502e644341d2829c806b13b417f811b287a41a2019c26b04de53147e1403183ee067416988cd2ea60c9a016c0df2b5500ae12985e32f0d005e1a094a905e9004e39c85fa802312c40904005802e3b1c0158013000a384c02c80351cba16bc76781871bae00442398ec0802f004c2db802c80230fd400880168057004c002802b1c2500b601a8e5c805713d427b8ecf08de3b02009c02b1d8e004c75e802d099a3b2a016c0311c6e248c74e802b1d8e004c75e803301de00b472e8db302de3b0c21f80d300263af40028e1300b23b7c3f687f10f8a1f444318aaf014e04140f982351cea0b4449f8ed0806738dc018808b1d8600b472e80d300563b1c0098ebd000a384c02084d501ae37dc22d8ecb030602fc7678287050212047448e9d1d8207d41f985ba80630014709802d00863972016ce3700563b1c0188db30a6200b2018c02b1d8e004c75e84cd1d96001470984d51bee03b40a9840f1d86010402c85cb0b8e033c0ba8535020e375c3e780d9298a1ffc023826b03e2077caac8e89080235cc768402d80563b1c0098ebd09aa37dc018840f1d860014709804100b2366423383c92b8211340f88dd7019200b476083f32bb200e2016d1890d5216b4246402b9d86004c75e80051c2614940158e5d005a00fc07681191bee38dc26d80331d9500fe292802b1cba00b476183ff000a384c02085cb0b9200fc71b80451bae032405c8883111217ac4318081092e36cc21995c0808b3b0c0158e5d007e01640228df71b320f246d98525005a00147098041019e0ffc2e585c90a524d4c76a8ddf110501160098ebd008a136c76540458a4a00b471b803382960ffc02c973d05a20134294402d80263af40188033005e37dc73a8db309b6037c71b973d01e2570404288b909be0b740dc802c807f00ac72e8ec300263af40028e1309ea13dc01f8ecf1d82375c202847f08f638dc2d48ecb00a600c40228df680a703241ff80051c26010402c8d9900a637dc29a8db32b8257dc1d4843304961404b318e7b1d39014e0098ebd00b236640a5973d01e20244168804d144a252c76887450ea21784b208eac809b0ffc0098ebd000a384c020805911062214444885f0f8a218c00b8ec1080a01341b78a051b66030407280d9087e4c0c74e8dd709360a5c051404d91161fec44680051c26010402c85cb0b8a07c402f81b101aa39d41078e9c807f001470984f5007e3b3a022c02b1cba00bc6d980df006639d40a5852500263af40028e1309ee3b045028cc1041e084476887691c163a72015cec307fe001470980451bee00ac0c18ece805700147098031005606046eb803f00b25722022cec307fe00147098d990302060c71b8dd71d9e122c4918ecb1d3a0f246d9802f087e21e4015403f800a384c27b84811d81005e2e485c709ee0f92009c5c90b8a004c00b87951d8d005e00985c90b8a0f340228ec30826013472e815301ce011c0f8803f1bee0ff41f880171da23b044008151198249ac75681311ce9013602280351d85011600985c90b8a28f201fc0130b92171401f8daf1da100fe00985c90b8a) (ReplayFast.packedGroup 6 0x84c069819903365cf4123800881fb018407e8769075215f2092c3bb09c503f612f8a8900c24a2c10984150c6e1cc42be8151083e1d94b0189370aca590a069c061050a01841a282c10e2e1dec06985570ec9034eb3e8393298a018412f8345037e4a2c39880c90931018609280d304be06fc11680610dd20d8c514928b076a03f42da830881fb2b240c585411bfe1702069c22d00c21ba41b1812501fa08b403086e906c604941da8a2915124a2c12f80d30b6646fcb2192d90396591c6e840d38dce1b645649714818b49240ec406181a60184092822d2516097c07e823106c609cc0e586e100ee031207ed73d0769034e0a18061024a0e540698a89150e4a2c12f877b046a59f416081bf037611140ac8391072605ac54d86330e2e155c07e815f01160ed422584b109920cfc02f835b031647ec1f781412421050e543928b04be050c301816b87220e4c9984143a51606140a1844500c22a24b3e825f037605640928395045a28a4069928b02d5056691d81590abe12f20b5c16b14f2051c0cf85770962132402f91e6830b08b4030812505a21dec1da973d06c61b8427940618722097c9458a87024a253c17e8603030a18cc1ca80d3032e018453c816b0726387417394c52006467c1bb91d12146061c7fb40619f1a474c0309048832f0e4c092894f01a60e5419f81970343264c63f900318f9065e092894f04be4a2c54382fd0c060e54069819714f2067e3a78e52832f04944a7825f25162a1c17e8603030a18cc1ca80d3032e067629087a12105065e21781971f3241445d6817523e6107c8fc419785aa2dec4f590451e3a531420f817909f9061609283b482d729fca86800c824b0e5411680d32516097cacf836307220ea446181250afa1cfc3bd8aa905c60cfc2608a82824b0e441ca825f25162a1c54480d3045a567c1b188c3024a1d0c1d4863c824b0e4c99883a90c061cf48df805f024a0cfa0a1c4cb059501d693081c700ea29b20a0c1791f1a3eac7c08f7307623c2209fc4d1000d031e561816881870eac1d390791b3a030a019c17302da40640199078818742ac85a9019129e0b54096403380660e9485a403386ca031c79883ab213a03c41d48141215600cc06140c787565cf4afb95c1005a16b402540c38756427411d80c680670e9485a813f215600bc7e180c3006642440b590c3040208ec0a182a082d75cf4168814b0b6e039c2c489f12191031e1d5909d04023f0c063829915fe206a0a1c81d0f8a208c0178fc3027e56342d290b909aa43220a0c0d90859015e1d2814309c614c42a185ad02821844345816b0f361994920883100ad05ae92484e30d1618440a085430a62050c02b85ad0b6e07740b541838f3a4f720b5d5c100be285c0a3c259058d015e2db85ad028e1dec1b1865f0cce297c116879b098e015c04c41478b5a09dc02f8097221d050e27185410c221a2c38b84e90dda054c0cd804706820e942ab41418162138a09fc041148904c600385c2820b04fc13f84690276164c0a08131093a107cb108d1d1bf215dc0828391195a046c1d78f308263076409f8131028609fa098c13f04fe05042c581370756051c0c8846902620de409d85931a3a37e42bb817d0fc220441c996f1183d051e2c5813708d204ec2c98161028637e4a1f8f3b0d7e3d020a1c58b0285050609f827f0b16050424e81438b0616e42a182e4828304fc13f84690276164c2c5814104b6107c0cd83ab02860e441bf8cad287a046c0ec814506ee168cb3e94630611051685886bf2131050e0a0813f04fe096c2d981990276164c68e846919de05841b881430b460e1c71d910b09ea417c1f581548287164cbc188e724864f5465688b10369050609f827f08d204ec2c98d1d0aee0504677816106e200048868fd7030a14ba0a0c13f04fe11a409d85931a3a15dc1c8837f195a0ebcb21811b216a0ddc2d1839305825e248488e0f1b820b9209fd4d30276164c2348d1d027b1614005413b83b204f409d827e827b34fc1678dd4827734fc3cf81d8826f096c2df4131826216442c98bb682632f2c2c78bc0815750d4045963b01e217c2054c49d2e0d012e38b84b50d2a1c5c64e804b045e08ac08785f080971a5464e826104ca06fc05480ab00960b72096cb1502622c6c3cf87a1025a2c62098c399161252c425c8b1322ce2c5458681db02621cbc30c96b10b162c3c09b813989562272098c5210262184c9978b0a826f0e5458541318a421e8cbd28b18825f217441391a90e9e2012005d77f001504b616785208017002c8f0412799f6046603b80790231041e38787110eea0634083840d0b81002e1c0800a8233244449a40b39e62060423b8f06801710cc077800b08661c440b081910eea1c3c3c38657016202cc2e185bd11ca548423b80fb83221152005c77508661c3c3c38657016202cc08c800b059e47841c080ef01f619d41b285730e2249d409381e5178e2f2c5cd8b830e0618741cc877305662e449df8721108e21144019369095227e42ec41278702058404e83a51e6d048611094a10f6a091208cc433001647841c080ef0ae61c4493a84f119d103be05880ee81f703ec8f0838100161c4493a85732e0615cc08c87a11ab104662b987a11ab633a207dd1e107020b3c005857308661c4493a8521016203bc1218cea81df1c4493a89610b02)) (q (ReplayFast.packedGroup 6 0x18ac2aa8d370ade31dc6c186fb10ee0af415d841d10a600f4a1183652f76506c19988e9022204041e98046807b1c7c423884526d221f4a48803d2bca13fa050c7a10026040c3d1819d199632141cb87a102061e8c0098d09249235c402d8d8f199610bc00a8d570e3e02820cec7a10026040c3d183911995016e00987a30f42040c665805b0b9d0426249849d2e92051a02dc7a10206004c3d18ccb072e49243d08103069e004c217871d0be61e8c6b881ad1aae02840ce82bf02c204241d58199074a016c2f683330c6612ec7ed405b8f461e845f3805b2d9d04261a787a10026040c3d18d71085e06b438e8d57014206740b0833f0662017c30985f3021206c41da8365070e5e3c0d28be71092202c14892db043e434c0b7855483630cc415f918d225643941d1801b14621a0400b81af84a20902084c4a1021106b6298859b0e821e840818013085e088c1a784b10bf6146418783db086a22b491188c1033a135c0b083528027459c00941858752144a009c59f0025041e08d82b50e421dcc3a88749060a05ac41797211839028637e82b310ed004e0438013069e1e8408187a307324bbc2be819b287a06640838cbd1942184c0508cab02c2163c127851304f644aa083c399010e15f4a1e819107364bbc009834f0f42040c3d180a1069e05840c28c15020e30720c2c2b52dae186c6b18d491092163ca4a4115832e16640c240138f42040c3d1801307320e54647401387361904a5889f705fe1e8408187a30c26076cb6a84b3116620d41ca8ba5086231241c381ef00261b2415782b70bda33d43199569232e02f41bd9185109a1fdc46640138eb61ebc08a801319c506ae315923d2f3106862c7872d0eda108c3bf816a82b709dc373859f0d5a5c2c0ad8ab7298a107c6a6419faeba36520cbc5790b4105fe17395750af9039e20a80e7008d05d695c83ec82d70ad4255924b0c5612acb6941558cfe2d7209ec78f00220eba083c11b0b1e41aa077d5ad28360552056c5c324ea02b400582cf29a65e9408380ef029a5a340b08510825f02c42c285b90b7a052c083412197ca1e7c5f1411d80c616f2084c541026102b608e8691015a4ffc09640ad823a002c0818121071602b41c68108815b02b408e4121918a04760908103023a002a056c653015a4762090c70f172a040c00582cf2f4a5ea4ac58b89249204b4a0283650cea1e843c88b5d15da2d4c4e68b310836048435283970399048611082b30b8a1dbc09787be82072e5438797a50206048459b800b2f5204b409e816b280a2bca0b5c9d316c504f6081812116e1040e09e810280eb0e6c8b386ad085659cc0bf807529ae5e6c4aa4121820604f419b4103af4a040c09094d302d62e54668416baf52002cac5838b0e1e2e5462881e52942211499e85850f0e195c1cc972302d60d9c24a41218206534c5ca8d2482075e94081812129a6336a090d7a90732534cb448ccf0016310464383250e4220343b886fb0b8a0e6c12b88bd13ba52cc24a811b09561b5c17c41038206534cbd4800b0df61714b448121189e0ca461b870f2b1616140ba8365143a12520bac59d15990486b44833700161bec2e28369247204842ce8495073205d416d8a1d175505d65c789d3016d04861cc92ef073604845c780b703c62fca090c32505660b6c5d88baf2c622de2081c00b29a634c4bd48c5713a648e45da40cd819a08ec489400ba9a61c3ca0282cf2f4a5ea4ac5858501622e542908365033e03bc005819702c2335c691876703560484081817521d229cc6cd419f859e00345ca97a92f4a1c3ca028337167e2dd4924869d16aa106c31d4197859e5dfc0058bb2831b150c2be416b82d632c20c2c0870af905ae0c28cb502d632dc3d189d5196506160b58cb7059e32ccb448ca522ce09e4a58859f1936021c2c783a90c66476a0b9c5390af905ae3cf87a1196a0b3c659407380f601cc3de8159808e0ef472d415386860d0402340b381663d6a0a8c2191cb5050e10a864c82131d143c887a10bee33f207fc109166503f63a691e881bf4bbc8b384288147187c82781751f2d02164f589ed02e6232a02cc1610116566c9154025801208b403080250c1657041d4802d2c06386a012c0610012037c116877b010a59f41b186e10dd213cc07e80af004a028c03d80ff0382016207fc07b045a0d8cb22868f00b30f6402c40a38012037c07e80af004a0184116808506c61ba4b3e877b0dc213cc1c995550462028cb22868f00b21144a8184ea8147037c0578025039603fc051818a81ff563c02c40fd80c208b404283630dd259f43bd86e109e61bcca5f8008810b002406f822d2b4a03f40df973d036e084c1d495c107220b9c03083952f4a050c042842502b2463a042c08502be017c07f8e2c8287021411f814281fb002406f822d2b4a0ea4ae08061005a111c07e802701fe38bc0e54143a3b6237400640fd8012037c042808902bd01861d481530012037c11680612c8a01a479a95a50d2a1a3c012802106c65c4c08985b30d1501862a1815307220024116877b00c203f4b3e8363072a16dc2d986e10dd25e940c681431fb606847204143af4a0cfa07ec0092b821dec1e4853107cd01861098268801300242a18060801303f41d4800881fb03f42b5400980120ed20a0cc5f0b263212004c22d00c2099c1b1825f0ed2) (q (ReplayFast.packedGroup 6 0x5f404a8039249235bc96c805b1aaa166c298803d0b06051c04e812106fe002201ec59b015202ea01cc0350006002c19f80331b2e19e429092e306ee239c9218d07069a238401f4013800600cc005801f0756365c0098303156a15e42d7810a8027000c005833f0066365c33c80350a424b8c47887e306ee229400f819100b605ec0be8d550b3614c40098d070072160c0a3809d024200ee1bf81068027000c0058d970cf20cfc01a852100664b8c00988e6806b00cc001800b003e064419f8d970cf200ec01e8cc9006a35bc0248d0706e20ad49ea950f10924b0c96d87e311e605f43c280390d8e160cb368146809300d4001803d199200ec00f83ab00160cfc6cb82c106fa0e4cb3e964318660ea4090978902460de414893c0806b000c01e8cc9007600cc00f81971aaa15e401a403d8006002c6cb83911a0e00f401fc39707bd00f6001800b003e0cfc6cb837100761c5c01981990cf21db434f86af04464b0c9018ff90caa1bfc20c8d81101e00fc6b78457028d00ee001803b186600cc005801f0756064419f8d9724920584b1d839105820df4bc48cc9007a166cb5b80251b1a04840ed83790522460201ecd6f1aaa017c9d4403b87260a52019c00300160cfc6cb85750065007e001800b067e365c33c801f0092355401d8521114a0ddc01e805b8aea48fc2aa403b8006002c00f8d97007600f62cb83028077000c0248d5500160cfc00f801b0b16365c5678ad30a9e12ac2ba8555112621f401d839105820df41c9803d199203bcb21978918661cb408d850320f242441fa8193032a074a01dc54f0006002c00d833f0b1600ec6cb40498b36007a01dcd0702c203541ba83870241007e001857d003e14c42be852500160cfc6cb803b007b35540058d971ade15d448b8391199100ee12d81370afa46fc55a924d08da56240a38577151d007e001800b0afa149419f8d971a0e0dc42988d55003e33241a6884510fa2574019d2490605007e001800b0afa365c19f85311aaa341c1b8839718661a7c11186af108e212496d801f0aea15dc181924d028d007e33c876d1ff215544518303083246fa009d2432c59000e00987a102061e8c00192491ae1000e01e80130f42040c3d1854f003e342401d82c106fa02ac0798d830c3a000c02f8d5701de046c019810721a2151403993da80671e843d18103002600f400f8d09015600ec079854f0006017c6ab837d01de046c02d801b006615042a285ab0b5a019c2fc8a3480671e840818013067e0df4077967d01e6153c0498049028e15cc84e80c3006618547984049acfa1084024849d0096154c23240938f42040c3d180131aae12ac6c186770d7e0a3400987a10206012c19f81470ae600cc837400380761e8408187a30026007c68480ab2cfa00f417f8093000605fa049c7a30f42040c009803b003e342405580f31b0618741be8109051a024c079839306fa0b0438b877b044e018406980172aaa4f6c4fe410987260df42cd81070a6e14ec03380d3004a555451041078afa0eac01240ab807a1e8408180130f46007c684803b072610bc5f384b31b1e068c3d0810300261e8c00f8d0900760e4c2178be70522016c1be82c10a9e00f402f8d5701de046c255833f021202ac1d58143048204c4292891702e205e479040aba0b6427c00d909d02e205e483895f71e49016e3d081030f46004c5bb803d0f42040c00987a3003e342401d8393085e0df4160854f05fe590cbc4805b0346363c30981db0966465c5f385ed0c65016e02d87a102061e8c009801f1a1200ec160803d05fe0e4c1be854f2c865e24217877b00be355c07782b9023634dc82f908706c2076c63b849d1b1e051491386950671016e01e87a10206004c3d1801f1a1200ec1c9842f06fa0b0438b877b0a9e22544498899261621f43f596d51b1e530402f8d5701de046c4ae90b720be06242928751003602ac0c897850a5a04c201dc7a10f46040c009803d190a0cfc02d801f1a1214c401d83651bb6024e05083ab0b36009201dc7a10f46040c009803d190a016c29880a10f42040c009803d0f463214192801f1a12153c17f83ab07520e94b2190ff234a14541c9842f298a32e401d405b8a9e017c6ab82b10dfa1dc4390811b09560be441784270b9a234a00fc54f007a1e843d1810300260d3c0498531003e3214192805b0143166c2be405b80261e840818d7702c20ea41d290fe803f1e84081803d00260d3c3d180930a62016c2a7833f02c202846c785c70c261a6c00f858b0afa0eac35881072a1218cc8928fdb0ea214b488341078b16153c1a7816117ce5eec2ac83551a6e15442c180012cf1007e3d0810300261e8c0508d8f0d36153c1a7803d02c20cfc049805b003e2f9c2ac8d370203160c054401f8f42040c00987a31b1e184c19f8717096214c4a848387054618cc8928fdb22561d4420f85af220e4b842728a8b029a0d0400f40a18f42040c01e80130f46190c049c2b50ee2153c390805f1aae12ac0b593a30e9221ec4ae405b8f42040c01e82ff00260d3c15a854f0f462fe430d96d7108a024c321887d1aae041c4ae403d8f42004c08187a3249235c402d8d8f1996067468480a106620e5c19f842f002a017c6ab803d112a22649b492c32846186c1b297bb0d921a0457c82e8807b12ac38f81031a122b6c56b966d0fd2) (ReplayFast.packedGroup 6 0xe541bc8d27181602dc17d8cd4811f150c00185b30a86150426a85ad075216dc1d284c5001a023cb9e80f10ad20e5406980c5142e368408483791761023e2d685b30b6e159c06f8001022e4bbc1cd808e81bf041406f811783b21f1c0dc410581be0764893405f891235340fc8cdc807b071c2ba8104803f01cc4c840058af200140c28583028e0704001856f00be04bc2c882b911321f94961811706ca2244093837f020e02740be8191003e00f40b241178006017c002812f001a1c6c2bc81850b2207042c1814705724b6c47f94330276006c1c9816880bf00140e08583028e000c006801b0ade400c37c868500be045c00f8531034602dc0da81eb00765d4468141eba87e2f841bc809d1f061d447c941b58752007a0d1c6850006003437c9003072e0e440d997771a05017e2c18005028e000c00686f90af206141b287c300be0e9400f4185800606d4092403d86ca15e42b7825b025e04940a684ab007a0e440934117800a15e402f801b02d20e4400d8579000a017c0b48583028e070400180b702ca0eaca1e8117004a42dca1f811b1bb23e5a0b2c0b70ade001c0b28525024a245c0a641178af2001400d805f02d2590c0e08003001a0eac2d98199033600940d282c10752476c4a7811705ea056429186292f0d05a60e08003001a058472881690b660612002c5830af2459c001800d003600141b281a302d62d4c59e8b490df212120d1c00303d6068c0a641eb8732000c05b839b25de00342b781a3024a042409d8123122e163c15c874d2ee5068e1d2825a800b006c1cc839b25de000c00685790b060e540d1916702c202dc0f781eb0b660ea428981f103e60ad40fa861b108e2114985933d2db2048c37c800483eb117c60c41f38b1e33a2002c371056a4afc002910b09de21120f8c14d092a337c60886850df25dda0f7c00b03fd07ae2c1801b000e007c268826d11c5027e7a3910520d6027c88741e58cb619bc13041e382e23a320f0c14f08f9077e1e2910e833f1db49fd405980b2067a005c059001501fe02c807e81ff016407f414780b2051a0a0c0590281017e02c805e83a70164bdd409780b2025a022c0590089074602c85628397016413a409b80b2026a06ec05901b9072602c8d76838f016413f41c180b20cfa0ddc0590e1506e602c8e60836f016446441b380b210ba0d8c059192d035e02c80d6835b0164bbe41a580b24b920d1c0590f51067602c84fa832f01645ab419580b22ca20c9c0591699061e02c8b3482ff01645b4417b80b22d020b5c05916dd056e02c8c7c829b01646a7414580b2330a0a1c0591af504ee02c8c2c825f01646ca412780b23402092c0591ad1048e02c8d86824301641c7411580b2319a084c0591a5d041e02c8bde820701645b040eda89256b4a0b40d58a8a150403340cd8b7a11f42df40c38b3618f205dce2902de3692058c0b513a102b644b8e4a8157400c1d2839306ea340a054c00112f500d602e8034813f04cc0664095935232ba020c04102661ec2049cb6d17c10206a2c851680eb41c4896829b226d016602c8585016210e42e140598e1e476420f8b950162016409284e480b302c420f87870d265ea4711812f0b5e02b2025c14d024d012667c8769215e170201fc931215a475a01ed20f0d9d00e62c98591027500d6318818a802b040c5bb401387524ec2005c00301fe2d4c5b781a1016d002695f8c752985000e00984ed001200542a7858f00060bfc08d859f04f20e54a1e816120d5000e00980150b1e00d4005800900060ca41ca8bf7191a2c9c35783710aea496a00ac0350012000c01e85f3002a0ca413c80391951005601e85f3006a002400a81150073166401c4015807a1a6c01a80130012000c60d8395002a33aa01ec009000600f4a588d60807b00d40048599022a4bbc01cc15b00e900d61cd8008802700241cd80090006004c8b38c12802700241ca8013001200ce2cc92ef00e9004e00491670006002400583990026338469d8223056a52c413b8d470e322d2c0ed884306e24f5c0c396088027459c64f400b8012000c0058013072a3412009c0030016002401980030016004c6a980391b1600d40048399198e005615a801480730024001800b07360e646188cc70072459c6a94039856a4bbc2c586a70e6e1cb408d80391ada186c09c84ab108a074443e94410c0d00e62cc92ee806b0024001800b0d3e00ce1cd8c30802b1ebc99781db006620ca009d1670013492400180090f3e002c00a8121067e00d434e80131ada16442ee92470e0a1c8c9288d52802b000c005801300121e7c24e8421006a0cfc34e83911a0a00f46b68039072e00546188d5313162604076856f0a420d9447484651d5e506c57c809f09aa510c025403d893a16542bd96910b2e01641e385b88073000c3cf800b1b161c8c1c88d050d3a16448f284f906ca020447e88f91d5e0e5c57c9369244606a46188d7f14f2186c33b86c90bb500d6004800300161a743cf8cc7006a354c2c388fb10fa004ca3f8191198e4c8c24e8d6d026214944ae40358202004a019c6bb258d007e29880068027000c00580090f3e051c19f8013249235b2009c0090f3e1a74001800b0ae6164415c92db11fe0b344b784f91aa600546c540098006002c6cb8679067e007c0c883ab006600d429088a506ee4b8c47887e30026)))) (q (q (ReplayFast.packedGroup 6 0x20c0338819298e02241d5857d0262001403b80f100a2000c0068897124602f41d1924f028e165c23a8185012215ccaeb80b31ffe05b47154089875615f42cb861480cf014404183a3074e0eac0448131000e055c074800f1506019c2529462811301440308003001a020c49180bd07460e9c1d5808b072202247dd8ac11326060c0ad408987460eac1e880888117018402880831246000c1d183ab03620584560855d01130354007405180c2020c4918003017a0e8c1d383ab2a42022c0a495752b2a56241c8853703622e4c0b0805100ce58942ca856d028e02240d1815a811703dc003857d1506166c02883910255020e03080832a42022c00183a3074e0eac719869719760034070809b0e9e052453e8217082e011a046c0bd07460eac15181c1000a003a041c06100060e8c1d383ab011a003404180950262001c2be847701522f440f185d2812b0eac0a7811309a2035401094d1152d020e1d183ab1c661a5c04181d1114d0236030808b817a0702030c3a3074e0eac03081ed0116023474781df01b60a04041847709020f4403288df152e085c075801c811b022c0f68061017a0e8c1d383ab2a42025404c801d11c6020c046409981f20e8c1c88363075a04a2046c8e319761a5c01881d104b602340a080c6812b0e8c1d582a7054a0e4c031801d000e1a5a046d0e705ae408a045c89703da018404588b111e9022e49183a3074e0eac56083d119f601fc2a184990e6251ec2e0835129ca03c42f08475012102263db82d902ce17d2042c627040d0186030808507220aac15483a3074e0eac04487692c06022c03280072456590c94f841508d611bc23a928d08b9022e03080850076022603082ab0552018a042c0bd00c20a8c30b406180c2072a03dc539014101861c983a70756015202fc6a509560a2a02ac07f2b5e126201cc3a3074e04441794031841e06ba000c3a5000212b40ef85b5075243fc2d990f3221600c4884400180020d941e48039152e022c078815f0b7e11b42b284c50b7900e620f8dcd00030f242488061000216d400583ab1e763d0c1d48f4100623cf2000c3c900be01840a5800b092249241d580010b72073c3c183a91e7a080402a8f430ea23d1c27a813500a6149c16882d31116044c79c88d1005203d43d2845308e61e4401c85c10a3101861b2849102f2000406c814b079216d41d58061022613740148027004202fc35883930736072c5448095090e01ecad1809680c30d94248817900020364042806107260b0404680be810b002c9fc800480c31c5c1688365092205e400080d902960f241d4800b24920eac25680050e8a01bc3b4876525e252641cf8cc104d60a2403081d30072027c87d40618b6a2a24243405f895a0f2402f83ab0922002c78f81790002416c83385b520ca00c41d4905c80630ffc100875100620084a6782d12b2100c610080d9017e09ac0188c2080bf12b41e4805f1e4205c409f8f3080bf12b40b68179027e41e202bc09d01bd01161d283628017150c00185410316017c298801d0016066c2d685b3008a015c1d280a301120584887405780be14c4005801d0a82062c02285b300ae134c261819b0b5a16dc030877725de0e6c1d283bf091249841e48098808b06c451b804480c348ac0ec405f8a620e9400583ab00c20e543bd819b0b5a16cc2db816900ae0214afa943f2b7a0f248a58231079e008402f40858b660ea41d585b70b5a066c1ca80610016111c1c98165031605a42a1800301ba498404281b3018a06941068d6681bb026449c80dd0b2606da0b4c543038105962a58417038202160b280852bea3f6a0b2c0c5001a06946d04155945e11dc4ff406186fe16b403041178b165d2c0e34105813616f205ac5310b36156a00ec01d03fd02ae8708a67224d00ce00e8e4d03fd007601981c1116200cc08280ab022e00740ca80a52492065a00ec033038202d43988483003a05541d48cfa803b128c00e8cfa82ab00cc03f81c0816b045c3cf8b25006602d40e08b6502aa04b41c3834502ca23e4213924913962d4c374858d239630943168b3c82cb045c3cf8b2516ca1a842c341558d42055447d858682ab067c255924916a5045e019811682a71cd419d8717070e24ec9dc854b0c6903b615f8735067603b419040b5806602d408bc8b10381041600a80ab020a2caa05ac0ab016a00cc5958015020b06849248b58816b02d49248197015600cc0e080a51162065205ad2490f3e02ac06b83e916a500ce4ea8003001302ac0828399032a0e6c0e682230066065c2c78009031e106c05a8aa302f504161cc80ab016e00cc0d08b5281ff19e40aa40d38e6217a43b140ab81fe275459b8b310f3e061a020c1f70081023e3b48765082a0a3a016cb5302d615c459e400b8336150c2d984d50b6e002c04784c50b5a000c2278b49167a285c2c7922b16a5002e04784c50b6616b40168567000607045a48399072a002a04ec43f088247b2047c5b30756023c26a85ad03b9023e04795c1074a052c0578021022608cc2688023081250fc2d685410a86011c0a98003037e0cccb079499001a1e6c02c821d01560e7a047c14b0b661504023854309aa16b42db83a5011e084c12f800301a6285c4b1809d1776163c9248bc4813b027431c8907046e3e5406fc43b1f1d034e24a810903722ec4977839b0732) (q (ReplayFast.packedGroup 6 0x16c44c86f90e021bfc3f2800d18fe35f40be8543277231dc04980b701e606846814057806200b402c801f0322030c12d8d5100b61be437f800d0f4e35f403188b100fe240c63b80b7031a0ebc249846f10aa046c17082f7217901262988104806300b400f86850cfe018a016c05700621e440e0801f006201642a78049005a31dc5ae86ff01fe15bc2c8849f008e07a45b24049806202dc39380590b220124a1984f9039a2d9432183930039012600f9003006201642c888f9084e012463b8b3d239610dc5a4404991f2109c47e9369003e400c01880590b222d7407f86ff008e21fc59e40478a86160c02483a906960d241ce807e8063007c3ce800d00c2016400f8575016e164436688e700d24b8c3ce800d0e12153c037803103220d5c056851f01520584023806480df016400f8575016e164436688e700d24b8c6d68c5b008e337a034c5910c7e19144974065803e01642ba8c5b13162faa023c059003e1e740068543016e16442ba86cd113e0d142e882c106fa580402a87690352044401b819b0c1201cc02396490c5e3502031cd3118ee35f202cd24916a649240348ce900b20bfc03282ef00c634e400f839b18320dc42034069a49201941ca818480cb49240324067882201cc902406580de318c0348ce900ce35ac03181d900ca4b0c48084f91b82357a032c05900ca007a037c05900d233a415a80671ad6018c0ec8d3902361cb400f836b00de0c141918cfb0e62357c350898116a501be417933d244623ec9f492ea80d301a4191805900ce35ac03181d919f6126439886091abe13e447e930b272a01ba034c05900ce35ac03181d91a72046c39680691abe13e447d933d060e076c037c393183101a62a18063003e1cc42418cfb069601f408f83490975019e033839519d1019e3fa832300c634e402c811b0e5a007c15a8305105e488c032d3d516a5018e032839500c649240c24065a2ce492402c82ff05de018e9248b5300c314cc9d883a90b36041202fc7410592147202cd249194e0e64458818480af007c458900280ab003c1da403f801e0a1201cc01f27ba2dc201bc191006100ae3718764804701cc073401f804614c40118037001a007c015924902d6166c08283a9047a144a01bc8b1003f008c2cd8023003e14e4a06815b0e6600ac2be819b033201bc1d485ff019643f43b4821312d9007e0158023001a00dc02c859b007215f401d83ab0336066408383a923b600fc289899305ce056c28d944706fa007a01fd10505ce0d74afb851b19821f2a01cc531004500de8b380228057492409280230b22459c097402382d600ac09d803f025e1a940a685930e4a4dcc47c9223084e23f49b48023028a00e40ad8391024e48c430d884b006e041c3648eaf15f206a40a19249024a06acb3686cf0c8a04242b785df078623a201cc16b005604ec01f812f029a164c3928038807f008c0d640399252049c0118391028900de0b583872462041a015c023072e0512011c2ff0056008c097402ba49200aa018c593006e48b2015c12502d600ac018813a806f51fc3f3864b071100c60a680a50726049a015c125029a1e44352805f131651fc29285730322493c0844023816e05341ca94b1024e048c92481250b1e04e40ed839b0275006612d81c6801f019402883a3074e0eac0078019004603a420f802b054a0a0c0538063023a00e49f78c230ed21b8c08c810d0066178c05c8091152d00ae01180e9001e019402883a3074e0eacad782ad0ef2005a011c01900a2003c7268065017a0e8c1d383ab026215342a581e7073e03bc75780ed010a0cd200cc3ab001e01941c983a700a9003e032805107460eac007813101d200641c982c1002e0ab200cc3ab001e04c40748019000e000c006806500a202f41d183a700c201a4ad783510222023200cc06500a20e8c1cb97a11d5d003e011806507460eac00285310032003c00e40198a8a15040f38531000a008c00c800300ca014405e83a30756135406b801d073e03bc757820f006207844a380370bde3ffc02b814680470064001800d00ca014438b80bd07460e9c1d5877b0726253c160898f05ea005c01881bd03c214c426a8005021e00dc26280cd038203440a38523152e00fc3a78a8b005617f40484019800600340328051017a0e8c1d383ab0032008c1c982c112160bd400b852b0062078426884d5089e051c0e0803f0e9e2a2a011c02300a2019400c814f017a15040f3839e804701440328019029e000c1d183ab072e0e44757890b041e569c4a38023004e14c407780d702ba3a3a032c0d500ca000c006806700a20e8c1d383ab000e04c4034962306a2071401c40698a2a1e0c3f980fd23c5019615582a30552014405e83a3074e0eac032406785560a8c1548051017a0e8c1d383ab00ce01960a980c100ca018c1cf808f014e308c079811880cf019c154805107460e9c1d58003028a505c06a8131022212ea033c05107460e9c0b182a3017a0eac17f839f0ef601a44a780f32cfa08b412980f100ce000c0d9814301aa000c09786a5001a15f42c5925311fa4c2cb1e81f90245019e15582a900a20e9c1d5806500c6029c08c93ee80c3000c02c800c80bf04bc02f814c80a3018405e81c100c2020c491800307460e9c1d5800d00a2019c40c94c700ee263c0d2827d072e310c748407780c2) (ReplayFast.packedGroup 6 0x580cb9e806c801b066c0cc83a900161da42f4800d072653141c882e7074a003c9248025009a4b64b1d97872b8e1744b9e8043083e1222006c00b075200d43b44009800a4924004801d00060e441ca800d032e064c00a8195002e04b401b837d007d005e004801d072a003400a869d0326000c1c881950b0e23ec43e933d032e12ac392819d08d20ac46f581030c0a05fc3d79760801b002400e839500060e443cf8b2b001a04b41588701169e1cb45ac84ab033a11a400b8b6318ee2d0cba6889310fa5a143028b6a802f002400e839500060e443cf8b2b05621c045a7872d095619e42e288571156224c44f974d008e2d0a006c79f001200740018391072a0e4c00685d1039a2d8c0d48dc10dfe008a004c0030012005a011cb2b16d655a45b1401f8072166c00f835d08de001c1688b932196166444b84770b5616bc00d874500524ee425695991cf20bc40079411073e1da40aa804f1b1209ac0118ff1105a38140b78074804730e450089fb006200ec011803322a9008e0118913047241fc0c08fea8047008c7fd40319872280401e803100823c9c0c08f0080830cbc549883707ea1ffc7b88f2f14763da201ecf591e423d3c7aa8f4b07ea010201dc9fb187228040b780331c420b0c8a7912f152a25ca019c913065e08e441d91352e8a44ca018cf2b03023c0a00fc5ab0b5e00e4014801f126a1da440c83470975007e01c85af005200c40078285003d00c62d780390052225c0b0856100620152014c5ab003600a464490ca8053006c54185ab1a3d008e0c0910311ea42aa000cab500661ba401d83a5033600a4000800707260d8c32f86670ce2098c011841f0919008e01d803300020e94374800706c6199c1c9819b0052197c1318039001606641d486d901a61ccc3b485b9082a05d4b0a4001800200ec1d4800b03320e9401986e900461da401c4001806600ec1d486d90016000403880388003001401d800b0b7200a401986e9074a0ea494a84ad0db20eac0cd81991fb6000c306815102b2034c712862f01920004234403380760ea467d8038805300ec36d86e300160ea43b28038804f2f441e48e00803f22bcb9e81d68033150c0014013870e004a00bc033000d004e1bf8007852a00140288013083e3f6c00b8013004e001c3af8002802f009c00f8ab5002600a43bb8005002e00647284029800a009c0098055024200a412a841f0792007c45380071fb60c5c0014013804e007c55a8029002601241ee83c9015604140028017010e00f2024c7771ca202b4024803c803f00a401380130b16007c090825503a2016c002805d00b225d409884d515a10166009805b0052001402c805d8dc61b6c0e880e30b5612740578459004249bc3b2800280b700a42c5801f0242093412e805b08ea145a02dc0290792001402cc01303a2162c00f8121005209540138ad12a422b52014c027002600a414e801b0026009c0148ab517b6162c14e8007083e001400b8087026e071a02bc057239a22a4058405788de229a014c0270052015c01dc005031a000a014c013004e548401d8a97114e03ec1d0800f20b23f245218bd113fe262409982011e6e00bc0028029000611bc2d58745239a02c44548e8a8077009c01d801280af11dc014c02700fe00e200fc029004e007c009805711c6016400d80c680b338ec1e44057802600a4013803b89a2026a014c027003e004c54b86970c4254841e48e8e804f0014014801f0b6a0eac1d2802680571b6c0154029800a00ec1d4800b0b72128424e81990316015c089802901ea000c24c8631294a00b202bd47b19f2000a01dc3a5003e16bc1d58027000900e60018004804f43cc35f9108803f001400f8365000601541a4834b097601fa00fc01f07521fd4001401f80ae007c0e4800b0752580c01385b50f3e0ea41d5860d2762045a013c01307520d9400587692c06007c0e4819903360eac0e585670b72009c07385891c82084c3cf81e52c1e097c1e49701037600e40bb82d5224e164408a4039a03e3ec4137901c803f004c00583ab075207442d7801f00ae1da4013810b02ee00e2013c1990336002c1d581cb06ca044c01688b1004e0084b0d839f0452097a01cd0250d7e407a016c70909c1007eb01805680270014001801f0026007200fc01d00f6000a00bc1730005004634b829d0c020974040400d868a0df42e8805d00aa070c0c54009834e4ec403585d7016900160088395000a27540084005803e003402c8011002e0e6405b80050b1e046c13b859f0c4a43342ba8008801b004400b8399016e337c15a839b18224afc423884526164cf44ea94b1001a5b646a24017a2ce004600f8059002e00442ba805e802f007c00b806106e2017a00bc01f00be0de402d80170a62166c01d401786ca007c0168039058201642a78391016e1e0c0ec80630236541448b88990a4a1fac0c4819100aa005c1a184bb026100c63ae803080cb01e40724063805a3542030c02d1a05017e0168b7080b700b45f04057812e0702018c75903a900460168b71005a015c6a88101005a015c6a885310b3615f4018801100260012008c0cf096202b402f8010806300b469880571aa214c42cd80310e121b7c002813c806300b402b8d510a62166c0188059003e018400680050df216e497087850926139a02bc05700b200c4016801f0706))) (q (ReplayFast.packedGroup 3 0x840258112801b003400c857d003e107c3c780030e8a2a5c74583a1001e11dc61c8e011c0603ec4ff820120b23f245218f37005e015a009c00d0032000c009878f0029004e2be801f083e1a5c14e83450025005600c8003002e00fc2be82eb002700ac0098014802f00642be801f083e0b4454b82eb05e211bc00f841f015202ec0138c391d16000c3a2847701f6003c82c89db239a014a00ac47509b1000614a8000801b22c401c400b807200341d483930332002c0cd960304ce1da400080450bd2006c2d7859b11be4624016400d801a006c0cd81990752002c3b485e906be0e9400a85d127de019c2e040158036) (q (ReplayFast.packedGroup 2 0x1c272806500fa580a003c0010006003403f85430036052c005819b075233ec00382670932170420883a502b10006000800b001a01fc001400d801a16bc0058000801b107c00c857d003e004c003877b001a11d414e801109b1003600980070ef600642be8003001a038c71f847505be136428b80af0d1e) (ReplayFast.packedGroup 0 0x12001400180010036003403f87090a86)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38413 : (runProg 6 (evenMask 217) (s38413,get4 s38413 0) p38413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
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
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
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
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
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
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h13 h15 h64 h78 h79 h95 h96 h103 h106 h112 h120
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38413 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,Z6998,(R u1 Z5 1)⟩,⟨(R u4 Z987 4),(R Z4407 u120 120),Z7812,(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),(R Z5231 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2660,Z6150,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z176 1),Z3722,Z7212,(R u1 Z176 1)⟩,⟨(R u95 Z1163 95),(R Z4678 u120 120),(R u95 Z1163 95),(R u95 Z1163 95)⟩,⟨(R u103 Z2021 103),Z5415,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2759 53),Z6386,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z436,Z3886,(R Z7348 u13 13),Z436⟩,⟨Z1349,(R (R Z4780 u78 78) u120 120),Z1349,Z1349⟩,⟨Z2212,(R Z5582 u120 120),Z2212,Z2212⟩,⟨(R u57 Z2953 57),Z6720,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4185,Z7568,(R u15 Z710 15)⟩,⟨(R u96 Z1530 96),Z5079,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u106 Z2380 106),Z5861,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u64 Z3171 64),Z6827,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3548,(R Z7057 u13 13),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),Z4489,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5299 u120 120),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2683,Z6222,Z2683,Z2683⟩⟩,⟨⟨Z250,Z3776,Z7236,Z250⟩,⟨(R Z1208 u32 32),Z4698,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u112 (R u103 Z2061 103) 112),Z5479,(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,⟨(R u53 Z2817 53),Z6462,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z535,(R Z3986 u78 78),(R Z7388 u13 13),Z535⟩,⟨Z1391,(R Z4805 u78 78),Z1391,Z1391⟩,⟨Z2240,(R Z5694 u120 120),Z2240,Z2240⟩,⟨(R u57 Z3003 57),Z6749,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4248,Z7628,(R u65 Z843 65)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5111 u120 120),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u103 Z2438 103),Z5962,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨(R u64 Z3269 64),Z6861,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3589,Z7108,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1099,(R Z4605 u120 120),Z1099,Z1099⟩,⟨Z1942,Z5328,Z1942,Z1942⟩,⟨(R u53 Z2722 53),(R Z6270 u13 13),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z334,Z3803,Z7276,Z334⟩,⟨(R u121 Z1268 121),(R Z4718 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2163 106),(R Z5503 u120 120),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2882,Z6541,Z2882,Z2882⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4034 u78 78) u120 120),Z7423,(R u4 Z566 4)⟩,⟨(R u96 Z1431 96),(R Z4847 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z5803 u120 120),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u121 Z3041 121),(R Z6773 u13 13),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z903,Z4306,Z7671,Z903⟩,⟨Z1706,Z5164,Z1706,Z1706⟩,⟨(R (R u112 Z2505 112) u128 128),Z6018,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,⟨Z3359,Z6912,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3644,(R Z7180 u13 13),(R u68 Z160 68)⟩,⟨Z1124,(R Z4634 u120 120),Z1124,Z1124⟩,⟨Z1972,Z5389,Z1972,Z1972⟩,⟨(R u117 Z2742 117),Z6318,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3861,(R Z7303 u13 13),(R u68 Z372 68)⟩,⟨Z1313,(R Z4752 u78 78),Z1313,Z1313⟩,⟨(R u106 Z2183 106),Z5556,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2934 121),Z6630,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4141,Z7462,(R (R Z648 u78 78) u79 79)⟩,⟨(R u95 Z1487 95),(R Z4892 u78 78),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2334,Z5829,Z2334,Z2334⟩,⟨(R Z3099 u128 128),Z6794,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z941,Z4361,Z7721,Z941⟩,⟨(R Z1787 u39 39),(R Z5189 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2598,Z6082,Z2598,Z2598⟩,⟨Z3455,Z6936,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,Z7031,(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),Z4412,Z7838,(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),Z5249,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2666,Z6174,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z208 65),Z3729,Z7219,(R u65 Z208 65)⟩,⟨(R u95 Z1175 95),Z4682,(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R u103 Z2025 103),Z5426,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2763 53),Z6409,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3906,(R Z7356 u13 13),(R Z464 u42 42)⟩,⟨(R Z1367 u31 31),(R Z4784 u78 78),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2220,Z5586,Z2220,Z2220⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6729,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R (R u15 (R Z728 u13 13) 15) u31 31),Z4205,Z7581,(R (R u15 (R Z728 u13 13) 15) u31 31)⟩,⟨(R u96 Z1539 96),Z5085,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u106 Z2391 106),(R Z5865 u120 120),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3206 u128 128),Z6834,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R Z7064 u13 13),(R u65 Z32 65)⟩,⟨(R u117 Z1053 117),(R Z4499 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5306,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2695,(R Z6236 u13 13),Z2695,Z2695⟩⟩,⟨⟨Z264,Z3783,Z7243,Z264⟩,⟨(R u96 Z1219 96),Z4702,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2083,Z5485,Z2083,Z2083⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6482,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R Z544 u79 79),(R Z3993 u78 78),(R Z7393 u13 13),(R Z544 u79 79)⟩,⟨(R Z1417 u32 32),(R Z4811 u78 78),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R (R Z2264 u42 42) u48 48),Z5699,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z3013 57),Z6756,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z864,Z4257,Z7637,Z864⟩,⟨(R u96 (R u95 Z1638 95) 96),Z5129,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u112 Z2484 112),Z5974,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3317,Z6874,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3595,Z7126,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,Z4609,Z1105,Z1105⟩,⟨Z1951,Z5338,Z1951,Z1951⟩,⟨(R u53 Z2726 53),(R Z6278 u13 13),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3809,Z7283,(R u4 Z341 4)⟩,⟨(R u121 Z1277 121),Z4722,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2169 106),Z5507,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2918 57),Z6550,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4038 u78 78),Z7431,(R u68 Z581 68)⟩,⟨(R u96 Z1438 96),(R (R Z4872 u78 78) u120 120),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2284 106),Z5809,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u64 Z3064 64),(R Z6777 u13 13),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z913,Z4314,Z7680,Z913⟩,⟨(R Z1734 u42 42),Z5170,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6038 u13 13),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3376,(R Z6917 u13 13),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3671,(R Z7184 u13 13),(R u68 Z164 68)⟩,⟨Z1128,Z4640,Z1128,Z1128⟩,⟨Z1976,Z5396,Z1976,Z1976⟩,⟨(R u117 Z2747 117),Z6334,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3874,(R Z7316 u13 13),(R u68 Z379 68)⟩,⟨Z1325,(R Z4762 u78 78),Z1325,Z1325⟩,⟨(R u106 Z2187 106),(R Z5562 u120 120),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2938 121),Z6646,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z664,Z4165,Z7479,Z664⟩,⟨Z1506,(R Z4896 u78 78),Z1506,Z1506⟩,⟨Z2345,(R Z5833 u120 120),Z2345,Z2345⟩,⟨(R Z3103 u128 128),Z6801,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z966,Z4368,Z7728,Z966⟩,⟨(R u103 Z1796 103),Z5194,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2605,Z6102,Z2605,Z2605⟩,⟨Z3465,Z6944,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3531,Z7038,(R u1 Z16 1)⟩,⟨(R u68 Z1010 68),Z4417,Z7849,(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),(R Z5281 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2670,Z6190,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z218 65),Z3735,Z7223,(R u65 Z218 65)⟩,⟨Z1186,Z4686,Z1186,Z1186⟩,⟨(R u103 Z2029 103),Z5430,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 Z2787 117),Z6426,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u106 Z482 106),Z3966,(R Z7360 u13 13),(R u106 Z482 106)⟩,⟨Z1375,(R Z4793 u78 78),Z1375,Z1375⟩,⟨Z2225,Z5677,Z2225,Z2225⟩,⟨(R u121 Z2979 121),Z6736,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z758,Z4236,Z7586,Z758⟩,⟨(R u96 (R u95 Z1580 95) 96),Z5094,(R u96 (R u95 Z1580 95) 96),(R u96 (R u95 Z1580 95) 96)⟩,⟨(R u15 Z2417 15),(R Z5869 u120 120),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3211,Z6842,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3575,Z7070,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1067 117),Z4506,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1917 117),Z5310,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2707,(R Z6248 u13 13),Z2707,Z2707⟩⟩,⟨⟨(R Z279 u78 78),Z3789,Z7251,(R Z279 u78 78)⟩,⟨(R u57 Z1239 57),Z4708,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5495 u120 120),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6502,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4016 u78 78),Z7401,(R u4 Z551 4)⟩,⟨(R u96 Z1421 96),(R (R Z4822 u78 78) u120 120),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u112 (R u106 Z2269 106) 112),(R Z5704 u120 120),(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u121 Z3027 121),Z6760,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z888,Z4289,Z7646,Z888⟩,⟨(R u96 Z1646 96),(R Z5134 u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2491 112),Z5986,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3333,(R Z6885 u13 13),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3620,Z7135,(R u4 Z151 4)⟩,⟨Z1114,Z4616,Z1114,Z1114⟩,⟨Z1961,Z5357,Z1961,Z1961⟩,⟨(R u53 Z2732 53),(R Z6284 u13 13),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3833,Z7290,(R u4 Z351 4)⟩,⟨Z1288,Z4726,Z1288,Z1288⟩,⟨(R u106 Z2175 106),Z5526,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2926 57),Z6561,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4044 u78 78),Z7438,(R u68 Z589 68)⟩,⟨(R Z1469 u31 31),(R Z4878 u78 78),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2297,(R Z5813 u120 120),Z2297,Z2297⟩,⟨(R u64 Z3071 64),Z6783,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z917,(R Z4353 u120 120),Z7694,Z917⟩,⟨(R u106 Z1746 106),Z5180,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6050,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,(R Z6924 u13 13),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3690,Z7190,(R u68 Z168 68)⟩,⟨Z1141,Z4645,Z1141,Z1141⟩,⟨(R u103 Z2009 103),Z5407,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2751 117),Z6354,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3878,(R Z7329 u13 13),(R u65 Z418 65)⟩,⟨Z1331,(R Z4766 u78 78),Z1331,Z1331⟩,⟨Z2194,(R Z5573 u120 120),Z2194,Z2194⟩,⟨(R u121 Z2943 121),Z6674,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z668,(R Z4174 u120 120),Z7486,Z668⟩,⟨Z1510,(R (R Z4900 u78 78) u120 120),Z1510,Z1510⟩,⟨Z2356,Z5837,Z2356,Z2356⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6813,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z970,Z4389,Z7755,Z970⟩,⟨(R u4 Z1822 4),Z5207,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2611,Z6118,Z2611,Z2611⟩,⟨Z3472,Z6978,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,Z7049,(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),Z4477,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1871,(R Z5288 u120 120),Z1871,Z1871⟩,⟨Z2674,Z6206,Z2674,Z2674⟩⟩,⟨⟨Z237,Z3741,Z7228,Z237⟩,⟨(R Z1203 u32 32),(R Z4693 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2055 u39 39) u48 48),Z5453,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨Z2806,Z6442,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z506 15),(R Z3980 u78 78),(R Z7380 u13 13),(R u15 Z506 15)⟩,⟨Z1381,(R Z4797 u78 78),Z1381,Z1381⟩,⟨Z2236,Z5684,Z2236,Z2236⟩,⟨Z2999,Z6744,Z2999,Z2999⟩⟩,⟨⟨(R u112 (R u96 Z803 96) 112),Z4241,Z7621,(R u112 (R u96 Z803 96) 112)⟩,⟨(R u96 (R u95 Z1586 95) 96),Z5101,(R u96 (R u95 Z1586 95) 96),(R u96 (R u95 Z1586 95) 96)⟩,⟨(R u112 Z2430 112),Z5914,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u95 Z3256 95),Z6846,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3583,Z7078,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,Z4592,Z1088,Z1088⟩,⟨Z1931,(R Z5323 u120 120),Z1931,Z1931⟩,⟨Z2716,(R Z6254 u13 13),Z2716,Z2716⟩⟩,⟨⟨(R Z304 u39 39),Z3797,Z7268,(R Z304 u39 39)⟩,⟨(R u57 Z1251 57),(R Z4714 u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2121 121),(R Z5499 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z2876 64),Z6518,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4029 u78 78),Z7412,(R u4 Z560 4)⟩,⟨(R u96 Z1426 96),(R Z4840 u78 78),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u112 Z2274 112),(R Z5792 u120 120),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u121 Z3037 121),(R Z6765 u13 13),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z892,Z4301,Z7661,Z892⟩,⟨(R u65 Z1689 65),Z5159,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u112 Z2501 112) u128 128),Z6002,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3352,Z6905,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3637,(R Z7173 u13 13),(R u4 Z155 4)⟩,⟨Z1119,Z4625,Z1119,Z1119⟩,⟨Z1966,Z5382,Z1966,Z1966⟩,⟨(R u117 Z2738 117),Z6302,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3840,(R Z7299 u13 13),(R u68 Z365 68)⟩,⟨Z1305,Z4730,Z1305,Z1305⟩,⟨(R u106 Z2179 106),Z5530,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2930 121),Z6610,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z644,Z4122,Z7447,Z644⟩,⟨(R (R Z1473 u13 13) u31 31),(R Z4882 u78 78),(R (R Z1473 u13 13) u31 31),(R (R Z1473 u13 13) u31 31)⟩,⟨(R Z2320 u13 13),(R Z5824 u120 120),(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨Z3087,Z6788,Z3087,Z3087⟩⟩,⟨⟨Z930,Z4357,Z7713,Z930⟩,⟨Z1761,Z5185,Z1761,Z1761⟩,⟨Z2581,Z6062,Z2581,Z2581⟩,⟨Z3420,(R Z6929 u13 13),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3696,Z7198,(R u68 Z172 68)⟩,⟨(R Z1154 u31 31),Z4673,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u103 Z2013 103),Z5411,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2755 53),Z6370,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3882,(R Z7339 u13 13),(R u65 Z427 65)⟩,⟨Z1338,(R Z4770 u78 78),Z1338,Z1338⟩,⟨Z2200,Z5578,Z2200,Z2200⟩,⟨(R u57 Z2947 57),Z6702,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z672,Z4180,Z7512,Z672⟩,⟨Z1520,Z5061,Z1520,Z1520⟩,⟨(R u112 (R u106 Z2375 106) 112),(R Z5857 u120 120),(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6821,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z980 4),Z4402,Z7764,(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),Z5220,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2635,Z6130,Z2635,Z2635⟩,⟨Z3493,Z6986,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,Z7022,(R u1 Z6 1)⟩,⟨(R u4 Z989 4),(R Z4408 u120 120),Z7821,(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),Z5232,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2661,Z6154,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z202 65),Z3725,Z7215,(R u65 Z202 65)⟩,⟨(R u95 Z1164 95),(R Z4679 u120 120),(R u95 Z1164 95),(R u95 Z1164 95)⟩,⟨(R u103 Z2022 103),Z5416,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u53 Z2760 53),Z6394,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z440,Z3888,(R Z7349 u13 13),Z440⟩,⟨(R Z1363 u31 31),(R Z4781 u78 78),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2215,(R Z5583 u120 120),Z2215,Z2215⟩,⟨(R u57 Z2955 57),Z6724,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4186,Z7572,(R u15 Z712 15)⟩,⟨Z1531,Z5080,Z1531,Z1531⟩,⟨(R u112 (R u106 Z2385 106) 112),Z5862,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨(R u64 Z3174 64),Z6829,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3550,(R Z7058 u13 13),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),Z4493,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),Z5302,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2690,Z6224,Z2690,Z2690⟩⟩,⟨⟨Z251,Z3778,Z7238,Z251⟩,⟨(R u96 Z1210 96),Z4699,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u112 (R u103 Z2065 103) 112),Z5480,(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,⟨(R u53 Z2819 53),Z6470,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z540 u79 79),(R Z3987 u78 78),(R Z7389 u13 13),(R Z540 u79 79)⟩,⟨Z1394,(R Z4808 u78 78),Z1394,Z1394⟩,⟨Z2241,Z5695,Z2241,Z2241⟩,⟨(R u57 Z3010 57),Z6751,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4249,Z7630,(R u65 Z845 65)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5112,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u103 Z2441 103),(R Z5966 u13 13),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨(R u64 Z3275 64),Z6870,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3591,Z7112,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1100,(R Z4606 u120 120),Z1100,Z1100⟩,⟨Z1945,Z5335,Z1945,Z1945⟩,⟨(R u53 Z2723 53),(R Z6272 u13 13),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3805,Z7279,(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R Z4719 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2164 106),(R Z5504 u120 120),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2914 57),Z6545,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4035 u78 78) u120 120),Z7424,(R u68 Z574 68)⟩,⟨(R u96 Z1432 96),(R Z4848 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z5804,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨Z3050,(R Z6774 u13 13),Z3050,Z3050⟩⟩,⟨⟨Z905,Z4309,Z7674,Z905⟩,⟨Z1712,Z5166,Z1712,Z1712⟩,⟨(R (R u112 Z2506 112) u128 128),Z6022,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3372,Z6913,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3647,(R Z7181 u13 13),(R u68 Z161 68)⟩,⟨Z1125,(R Z4636 u120 120),Z1125,Z1125⟩,⟨Z1973,(R Z5393 u120 120),Z1973,Z1973⟩,⟨(R u117 Z2743 117),Z6322,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3866,(R Z7304 u13 13),(R u68 Z373 68)⟩,⟨Z1316,(R Z4753 u78 78),Z1316,Z1316⟩,⟨(R u106 Z2184 106),Z5557,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2935 121),Z6634,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4143,Z7464,(R (R Z649 u78 78) u79 79)⟩,⟨Z1498,(R Z4893 u78 78),Z1498,Z1498⟩,⟨Z2336,Z5830,Z2336,Z2336⟩,⟨(R Z3100 u128 128),Z6796,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z958,Z4362,Z7723,Z958⟩,⟨(R Z1788 u39 39),Z5190,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2599,Z6086,Z2599,Z2599⟩,⟨Z3456,Z6940,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3527,Z7032,(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),Z4413,Z7840,(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),(R Z5254 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,Z6178,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z212 65),Z3730,Z7220,(R u65 Z212 65)⟩,⟨Z1178,Z4683,Z1178,Z1178⟩,⟨(R u103 Z2026 103),(R Z5427 u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2784 117),Z6410,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z466 u42 42),Z3910,(R Z7357 u13 13),(R Z466 u42 42)⟩,⟨Z1370,(R Z4785 u78 78),Z1370,Z1370⟩,⟨Z2221,Z5674,Z2221,Z2221⟩,⟨(R u121 Z2976 121),(R Z6732 u13 13),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R u15 (R Z729 u13 13) 15) u31 31),Z4206,Z7582,(R (R u15 (R Z729 u13 13) 15) u31 31)⟩,⟨(R u96 Z1541 96),Z5086,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2401,Z5866,Z2401,Z2401⟩,⟨(R Z3207 u128 128),Z6835,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3570,(R Z7065 u13 13),(R u65 Z33 65)⟩,⟨(R u117 Z1056 117),Z4501,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5307 u120 120),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2700,(R Z6238 u13 13),Z2700,Z2700⟩⟩,⟨⟨Z270,Z3784,Z7244,Z270⟩,⟨(R u96 Z1222 96),Z4704,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u57 Z2095 57),Z5486,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2845 117),Z6486,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z545 u79 79),(R Z3994 u78 78),(R Z7395 u13 13),(R Z545 u79 79)⟩,⟨Z1418,(R Z4812 u78 78),Z1418,Z1418⟩,⟨(R (R Z2265 u42 42) u48 48),Z5701,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 Z3014 57),Z6757,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z882,Z4265,Z7639,Z882⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5130,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u112 Z2485 112),Z5978,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3319,Z6876,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3596,Z7131,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,Z4612,Z1108,Z1108⟩,⟨Z1954,Z5339,Z1954,Z1954⟩,⟨(R u53 Z2728 53),(R Z6280 u13 13),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3823,Z7284,(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),Z4723,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2171 106),Z5508,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2920 57),Z6553,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4039 u78 78),Z7432,(R u68 Z583 68)⟩,⟨(R u96 Z1439 96),(R Z4873 u78 78),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u112 Z2285 112),Z5810,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u64 Z3065 64),Z6780,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z914,Z4321,Z7685,Z914⟩,⟨Z1735,Z5171,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6040 u13 13),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3382,(R Z6920 u13 13),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3674,(R Z7185 u13 13),(R u68 Z165 68)⟩,⟨Z1129,Z4641,Z1129,Z1129⟩,⟨(R u103 Z2005 103),Z5403,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2748 117),Z6338,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z387,Z3875,(R Z7317 u13 13),Z387⟩,⟨Z1326,(R Z4763 u78 78),Z1326,Z1326⟩,⟨(R u106 Z2188 106),Z5563,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2939 121),Z6654,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z665,Z4166,Z7480,Z665⟩,⟨Z1507,(R Z4897 u78 78),Z1507,Z1507⟩,⟨Z2346,(R Z5834 u120 120),Z2346,Z2346⟩,⟨(R Z3104 u128 128),Z6802,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z967,Z4373,Z7730,Z967⟩,⟨(R u103 Z1808 103),(R Z5204 u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2607,(R Z6106 u13 13),Z2607,Z2607⟩,⟨Z3467,Z6955,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3534,Z7042,(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),Z4418,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),Z5282,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2671,Z6193,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z219 65),Z3737,Z7224,(R u65 Z219 65)⟩,⟨Z1189,Z4689,Z1189,Z1189⟩,⟨Z2030,Z5445,Z2030,Z2030⟩,⟨(R u117 Z2788 117),Z6430,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z487 u78 78),Z3970,(R Z7373 u13 13),(R Z487 u78 78)⟩,⟨Z1376,(R Z4794 u78 78),Z1376,Z1376⟩,⟨Z2228,Z5678,Z2228,Z2228⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6737,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4237 u120 120),Z7592,(R u15 Z759 15)⟩,⟨(R u96 (R u95 Z1581 95) 96),Z5096,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u15 Z2420 15),(R Z5870 u120 120),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨(R u64 Z3219 64),Z6843,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3577,Z7071,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1069 117),Z4508,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,Z5311,Z1924,Z1924⟩,⟨(R Z2713 u120 120),(R Z6250 u13 13),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z280 u78 78),Z3792,Z7252,(R Z280 u78 78)⟩,⟨(R u57 Z1242 57),(R Z4709 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5496,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u64 Z2867 64),Z6506,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4025 u78 78),Z7404,(R u4 Z554 4)⟩,⟨Z1422,(R Z4823 u78 78),Z1422,Z1422⟩,⟨(R u106 Z2271 106),Z5705,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3028 121),Z6761,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z889,(R Z4297 u120 120),Z7648,Z889⟩,⟨(R u96 Z1649 96),Z5135,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2493 112),Z5989,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3337,Z6891,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3632,Z7148,(R u4 Z152 4)⟩,⟨Z1115,Z4617,Z1115,Z1115⟩,⟨Z1962,(R Z5359 u120 120),Z1962,Z1962⟩,⟨(R u53 Z2735 53),(R Z6286 u13 13),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3835,(R Z7295 u13 13),(R u4 Z352 4)⟩,⟨Z1299,Z4727,Z1299,Z1299⟩,⟨(R u106 Z2176 106),Z5527,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2927 57),Z6562,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4045 u78 78),Z7439,(R u68 Z590 68)⟩,⟨(R (R Z1470 u13 13) u31 31),(R (R Z4879 u78 78) u120 120),(R (R Z1470 u13 13) u31 31),(R (R Z1470 u13 13) u31 31)⟩,⟨Z2316,Z5814,Z2316,Z2316⟩,⟨Z3072,Z6785,Z3072,Z3072⟩⟩,⟨⟨Z922,(R Z4354 u120 120),Z7695,Z922⟩,⟨(R u106 Z1749 106),Z5181,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6054,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3415,(R Z6925 u13 13),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3691,Z7191,(R u68 Z169 68)⟩,⟨Z1148,Z4646,Z1148,Z1148⟩,⟨(R u103 Z2010 103),(R Z5408 u120 120),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2752 117),Z6358,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3879,(R Z7333 u13 13),(R u65 Z421 65)⟩,⟨Z1335,(R Z4767 u78 78),Z1335,Z1335⟩,⟨Z2195,Z5574,Z2195,Z2195⟩,⟨(R u121 Z2944 121),Z6678,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z669,(R Z4175 u120 120),Z7490,Z669⟩,⟨Z1517,(R Z4901 u78 78),Z1517,Z1517⟩,⟨Z2357,Z5854,Z2357,Z2357⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6816,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z973 4),Z4390,Z7757,(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),Z5210,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,Z6122,Z2613,Z2613⟩,⟨Z3475,Z6979,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R Z7053 u13 13),(R u65 Z24 65)⟩,⟨Z1018,Z4480,Z1018,Z1018⟩,⟨(R u53 Z1879 53),Z5289,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2675,Z6210,Z2675,Z2675⟩⟩,⟨⟨Z243,Z3756,Z7232,Z243⟩,⟨Z1205,(R Z4694 u120 120),Z1205,Z1205⟩,⟨(R Z2056 u48 48),Z5475,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2807 53),Z6450,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u15 Z512 15),(R Z3982 u78 78),(R Z7384 u13 13),(R u15 Z512 15)⟩,⟨(R u95 Z1384 95),(R Z4798 u78 78),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2237,Z5685,Z2237,Z2237⟩,⟨(R u57 Z3000 57),Z6745,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u112 (R u96 Z804 96) 112),Z4242,Z7624,(R u112 (R u96 Z804 96) 112)⟩,⟨(R u96 (R u95 Z1588 95) 96),Z5107,(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R u112 (R u103 Z2432 103) 112),Z5954,(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,⟨(R Z3258 u128 128),Z6858,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3585,Z7079,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,Z4597,Z1090,Z1090⟩,⟨Z1935,Z5324,Z1935,Z1935⟩,⟨(R Z2717 u120 120),(R Z6256 u13 13),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u103 Z317 103),Z3799,Z7269,(R u103 Z317 103)⟩,⟨(R u57 Z1253 57),(R Z4715 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),Z5500,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z2877 64),Z6526,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4031 u78 78),Z7413,(R u4 Z561 4)⟩,⟨(R u96 Z1427 96),(R Z4844 u78 78),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u112 Z2275 112),Z5793,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z3038 121),(R Z6767 u13 13),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z895,Z4302,Z7663,Z895⟩,⟨(R u65 Z1694 65),(R Z5161 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2502 112),Z6006,(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨Z3353,Z6906,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3639,(R Z7176 u13 13),(R u4 Z156 4)⟩,⟨Z1121,Z4626,Z1121,Z1121⟩,⟨Z1968,(R Z5386 u120 120),Z1968,Z1968⟩,⟨(R u117 Z2739 117),Z6306,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3841,(R Z7300 u13 13),(R u68 Z366 68)⟩,⟨Z1310,Z4731,Z1310,Z1310⟩,⟨(R u106 Z2180 106),Z5531,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2931 121),Z6614,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z645,Z4126,Z7449,Z645⟩,⟨(R u95 Z1475 95),(R Z4889 u78 78),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R Z2321 u13 13),Z5825,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨Z3092,Z6789,Z3092,Z3092⟩⟩,⟨⟨Z935,Z4358,Z7715,Z935⟩,⟨Z1765,Z5186,Z1765,Z1765⟩,⟨Z2582,Z6070,Z2582,Z2582⟩,⟨Z3422,(R Z6930 u13 13),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3718,Z7199,(R u68 Z173 68)⟩,⟨(R Z1155 u31 31),Z4674,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u103 Z2014 103),(R Z5412 u120 120),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2756 53),Z6374,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3883,(R Z7340 u13 13),(R u65 Z428 65)⟩,⟨Z1339,(R Z4772 u78 78),Z1339,Z1339⟩,⟨Z2204,Z5579,Z2204,Z2204⟩,⟨(R u57 Z2948 57),(R Z6715 u13 13),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z675 u13 13),Z4181,Z7525,(R Z675 u13 13)⟩,⟨(R Z1522 u32 32),Z5067,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u112 Z2376 112),(R Z5858 u120 120),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6823,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z982 4),Z4404,Z7766,(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),Z5221,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2639,Z6138,Z2639,Z2639⟩,⟨Z3495,Z6988,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3503,Z7025,(R u1 Z7 1)⟩,⟨(R u4 Z990 4),Z4409,Z7835,(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),Z5233,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2663,Z6162,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z206 65),Z3726,Z7216,(R u65 Z206 65)⟩,⟨(R u95 Z1169 95),(R Z4680 u120 120),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨(R u103 Z2023 103),Z5417,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2761 53),Z6402,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z461,Z3889,(R Z7350 u13 13),Z461⟩,⟨(R Z1364 u31 31),(R Z4782 u78 78),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2216,Z5584,Z2216,Z2216⟩,⟨(R u121 Z2973 121),Z6725,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z714 15),Z4194,Z7576,(R u15 Z714 15)⟩,⟨Z1535,Z5082,Z1535,Z1535⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z5863 u120 120),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3183,Z6831,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,(R Z7062 u13 13),(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),(R Z4497 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1905 117),(R Z5303 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2692,Z6226,Z2692,Z2692⟩⟩,⟨⟨Z253,Z3780,Z7241,Z253⟩,⟨(R u96 Z1213 96),Z4700,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u112 Z2067 112),Z5482,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u53 Z2821 53),Z6474,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z541 u79 79),(R Z3988 u78 78),(R Z7390 u13 13),(R Z541 u79 79)⟩,⟨Z1398,(R (R Z4809 u78 78) u120 120),Z1398,Z1398⟩,⟨Z2242,Z5697,Z2242,Z2242⟩,⟨(R u57 Z3011 57),Z6752,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4250,Z7633,(R u65 Z849 65)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5113,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u112 Z2481 112),(R Z5968 u13 13),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨(R u64 (R (R Z3287 u32 32) u48 48) 64),Z6871,(R u64 (R (R Z3287 u32 32) u48 48) 64),(R u64 (R (R Z3287 u32 32) u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3593,Z7116,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,(R Z4607 u120 120),Z1101,Z1101⟩,⟨Z1948,(R Z5336 u120 120),Z1948,Z1948⟩,⟨(R u53 Z2724 53),(R Z6274 u13 13),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3806,Z7280,(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),(R Z4720 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2166 106),(R Z5505 u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2916 57),Z6546,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4036 u78 78) u120 120),Z7428,(R u68 Z577 68)⟩,⟨(R u96 Z1433 96),(R Z4868 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z5807 u120 120),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨Z3052,(R Z6775 u13 13),Z3052,Z3052⟩⟩,⟨⟨Z908,Z4310,Z7675,Z908⟩,⟨Z1718,(R Z5168 u120 120),Z1718,Z1718⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6030,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3373,Z6914,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3649,(R Z7182 u13 13),(R u68 Z162 68)⟩,⟨Z1126,Z4637,Z1126,Z1126⟩,⟨Z1974,Z5394,Z1974,Z1974⟩,⟨(R u117 Z2744 117),Z6326,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3868,(R Z7305 u13 13),(R u68 Z377 68)⟩,⟨Z1317,(R Z4754 u78 78),Z1317,Z1317⟩,⟨(R u106 Z2185 106),Z5558,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2936 121),Z6638,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4156,Z7475,(R Z650 u78 78)⟩,⟨Z1500,(R (R Z4894 u78 78) u120 120),Z1500,Z1500⟩,⟨Z2342,Z5831,Z2342,Z2342⟩,⟨(R Z3101 u128 128),Z6798,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z961,Z4364,Z7724,Z961⟩,⟨Z1789,Z5191,Z1789,Z1789⟩,⟨Z2601,Z6090,Z2601,Z2601⟩,⟨Z3458,Z6941,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3528,Z7034,(R u1 Z14 1)⟩,⟨(R u68 Z1006 68),Z4414,Z7844,(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),Z5255,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2668,Z6182,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z213 65),Z3732,Z7221,(R u65 Z213 65)⟩,⟨Z1182,Z4684,Z1182,Z1182⟩,⟨(R u103 Z2027 103),Z5428,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2785 117),Z6418,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z469,Z3914,(R Z7358 u13 13),Z469⟩,⟨(R u95 Z1372 95),(R Z4790 u78 78),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2222,Z5675,Z2222,Z2222⟩,⟨(R u121 Z2977 121),Z6733,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4222,Z7583,(R (R u15 Z730 15) u31 31)⟩,⟨Z1544,Z5087,Z1544,Z1544⟩,⟨Z2413,Z5867,Z2413,Z2413⟩,⟨(R Z3208 u128 128),Z6837,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R Z7066 u13 13),(R u65 Z34 65)⟩,⟨(R u117 Z1058 117),Z4502,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5308 u120 120),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2701,(R Z6242 u13 13),Z2701,Z2701⟩⟩,⟨⟨(R Z275 u78 78),Z3786,Z7245,(R Z275 u78 78)⟩,⟨(R Z1231 u120 120),Z4705,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u57 Z2100 57),Z5487,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z6493,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z546,(R Z3996 u78 78),Z7399,Z546⟩,⟨(R Z1419 u32 32),(R Z4820 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2266 u42 42),(R Z5702 u120 120),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3015 57),Z6758,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z885,Z4281,Z7641,Z885⟩,⟨(R u96 Z1643 96),Z5132,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2487 112),Z5981,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3323,Z6878,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3601,Z7133,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1110,Z4613,Z1110,Z1110⟩,⟨Z1957,Z5354,Z1957,Z1957⟩,⟨(R u53 Z2729 53),(R Z6281 u13 13),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3830,Z7287,(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),Z4724,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2173 106),Z5523,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2921 57),Z6554,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4040 u78 78),Z7434,(R u68 Z586 68)⟩,⟨Z1444,(R Z4874 u78 78),Z1444,Z1444⟩,⟨(R u112 Z2287 112),(R Z5811 u120 120),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u64 Z3069 64),Z6781,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z915,Z4345,Z7690,Z915⟩,⟨(R Z1736 u42 42),Z5178,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6042,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3385,(R Z6921 u13 13),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3675,(R Z7186 u13 13),(R u68 Z166 68)⟩,⟨Z1130,Z4642,Z1130,Z1130⟩,⟨(R u103 Z2007 103),(R Z5404 u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2749 117),Z6342,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3876,(R Z7321 u13 13),(R u1 Z389 1)⟩,⟨Z1328,(R (R Z4764 u78 78) u120 120),Z1328,Z1328⟩,⟨Z2189,Z5564,Z2189,Z2189⟩,⟨(R u121 Z2940 121),Z6658,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z666,Z4169,Z7483,Z666⟩,⟨Z1508,(R (R Z4898 u78 78) u120 120),Z1508,Z1508⟩,⟨Z2347,Z5835,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6803,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z968,Z4374,Z7742,Z968⟩,⟨Z1815,Z5205,Z1815,Z1815⟩,⟨Z2608,Z6110,Z2608,Z2608⟩,⟨Z3470,Z6960,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,Z7043,(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),Z4419,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),Z5283,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2672,Z6194,Z2672,Z2672⟩⟩,⟨⟨Z228,Z3738,Z7225,Z228⟩,⟨Z1192,Z4690,Z1192,Z1192⟩,⟨Z2046,(R Z5450 u120 120),Z2046,Z2046⟩,⟨(R u117 Z2789 117),Z6434,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z493,(R Z3977 u78 78),(R Z7374 u13 13),Z493⟩,⟨Z1377,(R (R Z4795 u78 78) u120 120),Z1377,Z1377⟩,⟨Z2233,Z5679,Z2233,Z2233⟩,⟨(R u121 Z2981 121),Z6738,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4238 u120 120),Z7594,(R u15 Z760 15)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z5098 u120 120),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u112 Z2428 112),(R Z5871 u120 120),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R Z3237 u31 31),Z6844,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3579,Z7072,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,Z4509,Z1076,Z1076⟩,⟨Z1925,Z5312,Z1925,Z1925⟩,⟨(R Z2714 u120 120),(R Z6252 u13 13),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z281,Z3793,Z7253,Z281⟩,⟨(R u57 Z1248 57),(R Z4711 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5497,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u64 Z2868 64),Z6510,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4027 u78 78),Z7406,(R u4 Z555 4)⟩,⟨Z1424,(R Z4824 u78 78),Z1424,Z1424⟩,⟨(R u106 Z2272 106),Z5706,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3029 121),Z6762,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z890,(R Z4298 u120 120),Z7649,Z890⟩,⟨(R (R u96 Z1658 96) u128 128),Z5137,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u112 Z2495 112),Z5990,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3341,(R Z6901 u13 13),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3633,Z7161,(R u4 Z153 4)⟩,⟨Z1116,Z4618,Z1116,Z1116⟩,⟨Z1963,Z5360,Z1963,Z1963⟩,⟨(R u53 Z2736 53),Z6294,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3837,(R Z7296 u13 13),(R u4 Z353 4)⟩,⟨Z1300,Z4728,Z1300,Z1300⟩,⟨(R u106 Z2177 106),(R Z5528 u120 120),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2928 57),Z6602,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4046 u78 78),Z7440,(R u68 Z592 68)⟩,⟨(R (R Z1471 u13 13) u31 31),(R Z4880 u78 78),(R (R Z1471 u13 13) u31 31),(R (R Z1471 u13 13) u31 31)⟩,⟨(R Z2318 u13 13),Z5815,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3076,Z6786,Z3076,Z3076⟩⟩,⟨⟨Z924,(R Z4355 u120 120),Z7706,Z924⟩,⟨(R u106 Z1752 106),Z5182,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2560,Z6058,Z2560,Z2560⟩,⟨Z3417,(R Z6926 u13 13),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3692,Z7192,(R u68 Z170 68)⟩,⟨(R Z1151 u31 31),Z4647,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u103 Z2011 103),Z5409,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2753,Z6361,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z422 65),Z3880,(R Z7335 u13 13),(R u65 Z422 65)⟩,⟨Z1336,(R Z4768 u78 78),Z1336,Z1336⟩,⟨Z2196,Z5575,Z2196,Z2196⟩,⟨(R u121 Z2945 121),Z6682,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z670,Z4177,Z7502,Z670⟩,⟨Z1518,(R Z4902 u78 78),Z1518,Z1518⟩,⟨Z2358,Z5855,Z2358,Z2358⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6818,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z976 4),Z4397,Z7761,(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),(R Z5218 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2623,Z6126,Z2623,Z2623⟩,⟨Z3489,Z6980,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R Z7055 u13 13),(R u65 Z25 65)⟩,⟨Z1023,Z4482,Z1023,Z1023⟩,⟨(R u53 Z1888 53),Z5290,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2677,Z6214,Z2677,Z2677⟩⟩,⟨⟨Z248,Z3763,Z7234,Z248⟩,⟨(R Z1206 u32 32),(R Z4696 u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u112 (R u103 Z2058 103) 112),(R Z5477 u120 120),(R u112 (R u103 Z2058 103) 112),(R u112 (R u103 Z2058 103) 112)⟩,⟨(R u53 Z2808 53),Z6453,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z517,(R Z3984 u78 78),(R Z7385 u13 13),Z517⟩,⟨(R u95 Z1386 95),(R Z4799 u78 78),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2238,Z5686,Z2238,Z2238⟩,⟨(R u57 Z3001 57),Z6746,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4245,Z7625,(R u1 Z814 1)⟩,⟨(R u95 Z1597 95),Z5109,(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R u112 Z2433 112),Z5958,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u64 Z3265 64),Z6859,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3586,Z7080,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,Z4601,Z1093,Z1093⟩,⟨Z1937,Z5325,Z1937,Z1937⟩,⟨(R Z2718 u120 120),(R Z6262 u13 13),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u103 Z323 103),Z3800,Z7274,(R u103 Z323 103)⟩,⟨(R u57 Z1254 57),(R Z4716 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),Z5501,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2878,Z6537,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z563 4),(R Z4032 u78 78),Z7418,(R u4 Z563 4)⟩,⟨Z1429,(R (R Z4845 u78 78) u120 120),Z1429,Z1429⟩,⟨Z2276,Z5794,Z2276,Z2276⟩,⟨(R u121 Z3039 121),(R Z6768 u13 13),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z899,Z4304,Z7665,Z899⟩,⟨(R u65 Z1698 65),Z5162,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u112 Z2503 112) u128 128),Z6010,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3355,Z6907,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3641,(R Z7177 u13 13),(R u4 Z157 4)⟩,⟨Z1122,Z4629,Z1122,Z1122⟩,⟨Z1970,Z5387,Z1970,Z1970⟩,⟨(R u117 Z2740 117),Z6309,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3854,(R Z7301 u13 13),(R u68 Z367 68)⟩,⟨Z1311,Z4732,Z1311,Z1311⟩,⟨(R u106 Z2181 106),Z5554,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2932 121),Z6618,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4130,Z7450,(R (R Z646 u78 78) u79 79)⟩,⟨(R u95 Z1476 95),(R (R Z4890 u78 78) u120 120),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨Z2325,Z5827,Z2325,Z2325⟩,⟨Z3093,Z6790,Z3093,Z3093⟩⟩,⟨⟨Z938,Z4359,Z7719,Z938⟩,⟨Z1773,(R Z5187 u120 120),Z1773,Z1773⟩,⟨Z2583,Z6074,Z2583,Z2583⟩,⟨Z3427,Z6934,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3719,Z7200,(R u68 Z174 68)⟩,⟨(R u95 Z1160 95),Z4676,(R u95 Z1160 95),(R u95 Z1160 95)⟩,⟨(R u103 Z2016 103),(R Z5413 u120 120),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2757 53),Z6378,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3884,(R Z7341 u13 13),(R u65 Z430 65)⟩,⟨Z1340,(R Z4778 u78 78),Z1340,Z1340⟩,⟨Z2207,Z5580,Z2207,Z2207⟩,⟨(R u57 Z2950 57),Z6716,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z676 u13 13),Z4182,Z7528,(R Z676 u13 13)⟩,⟨(R u96 Z1527 96),Z5072,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u112 Z2377 112),(R Z5859 u120 120),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3158,Z6825,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z984 4),(R Z4405 u120 120),Z7797,(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),Z5226,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2644,Z6142,Z2644,Z2644⟩,⟨Z3496,Z6989,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3505,Z7028,(R u1 Z9 1)⟩,⟨(R u68 Z999 68),Z4410,Z7837,(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),Z5234,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2665,(R Z6170 u13 13),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z207 65),Z3727,Z7217,(R u65 Z207 65)⟩,⟨(R u95 Z1172 95),Z4681,(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R u103 Z2024 103),Z5419,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2762 53),Z6406,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z462 u42 42),Z3891,(R Z7351 u13 13),(R Z462 u42 42)⟩,⟨(R Z1366 u31 31),(R Z4783 u78 78),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2219,Z5585,Z2219,Z2219⟩,⟨(R u121 Z2974 121),Z6727,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u15 Z723 15),Z4198,Z7578,(R u15 Z723 15)⟩,⟨(R u96 Z1537 96),(R Z5084 u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u112 Z2388 112),(R Z5864 u120 120),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3205 u128 128),Z6833,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R Z7063 u13 13),(R u65 Z31 65)⟩,⟨(R u53 Z1043 53),(R Z4498 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1907 117),Z5305,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2694,(R Z6234 u13 13),Z2694,Z2694⟩⟩,⟨⟨Z254,Z3782,Z7242,Z254⟩,⟨(R u96 Z1216 96),Z4701,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u112 Z2071 112),(R Z5484 u120 120),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u117 Z2843 117),Z6478,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z543,(R Z3992 u78 78),(R Z7392 u13 13),Z543⟩,⟨(R Z1415 u32 32),(R Z4810 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z5698 u120 120),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u57 Z3012 57),Z6753,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4252,Z7636,(R u65 Z851 65)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z5114,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u112 Z2482 112),Z5970,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),Z6872,(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3594,Z7118,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1103,(R Z4608 u120 120),Z1103,Z1103⟩,⟨Z1949,Z5337,Z1949,Z1949⟩,⟨(R u53 Z2725 53),(R Z6276 u13 13),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3808,Z7281,(R u4 Z340 4)⟩,⟨(R u121 Z1274 121),Z4721,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2167 106),Z5506,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2917 57),Z6549,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4037 u78 78),Z7430,(R u68 Z580 68)⟩,⟨Z1435,(R Z4871 u78 78),Z1435,Z1435⟩,⟨(R u106 Z2282 106),Z5808,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u64 Z3059 64),(R Z6776 u13 13),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z911,Z4311,Z7676,Z911⟩,⟨Z1724,Z5169,Z1724,Z1724⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6034,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3375,Z6915,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3651,(R Z7183 u13 13),(R u68 Z163 68)⟩,⟨Z1127,Z4638,Z1127,Z1127⟩,⟨Z1975,Z5395,Z1975,Z1975⟩,⟨(R u117 Z2745 117),Z6330,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3873,(R Z7310 u13 13),(R u68 Z378 68)⟩,⟨Z1322,(R Z4756 u78 78),Z1322,Z1322⟩,⟨(R u106 Z2186 106),Z5561,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2937 121),Z6642,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z663,Z4157,Z7477,Z663⟩,⟨Z1505,(R Z4895 u78 78),Z1505,Z1505⟩,⟨Z2344,(R Z5832 u120 120),Z2344,Z2344⟩,⟨Z3102,Z6800,Z3102,Z3102⟩⟩,⟨⟨Z964,Z4365,Z7727,Z964⟩,⟨(R Z1790 u39 39),Z5192,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2602,Z6094,Z2602,Z2602⟩,⟨Z3462,Z6942,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3530,(R Z7037 u13 13),(R u1 Z15 1)⟩,⟨(R u68 Z1008 68),Z4416,Z7846,(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),Z5257,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2669,Z6186,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z214 65),Z3733,Z7222,(R u65 Z214 65)⟩,⟨Z1185,Z4685,Z1185,Z1185⟩,⟨(R u103 Z2028 103),Z5429,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2786 117),Z6422,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u106 Z476 106),(R Z3958 u120 120),(R Z7359 u13 13),(R u106 Z476 106)⟩,⟨(R u95 Z1373 95),(R Z4791 u78 78),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2224,(R Z5676 u120 120),Z2224,Z2224⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6734,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R u15 (R Z731 u13 13) 15) u31 31),Z4229,Z7585,(R (R u15 (R Z731 u13 13) 15) u31 31)⟩,⟨(R Z1551 u78 78),Z5090,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u15 Z2414 15),Z5868,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3209,Z6840,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3574,Z7068,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1059 117),Z4505,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1914 117),(R Z5309 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2706,(R Z6246 u13 13),Z2706,Z2706⟩⟩,⟨⟨(R Z276 u78 78),Z3787,Z7246,(R Z276 u78 78)⟩,⟨Z1235,Z4706,Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z5494,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2847 117),Z6494,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4001 u78 78),Z7400,(R u4 Z548 4)⟩,⟨(R Z1420 u32 32),(R Z4821 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z5703 u120 120),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z3026 121),Z6759,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z887,Z4282,Z7644,Z887⟩,⟨(R u96 Z1644 96),Z5133,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2489 112),Z5982,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3331,Z6879,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3613,Z7134,(R u4 Z150 4)⟩,⟨Z1113,Z4614,Z1113,Z1113⟩,⟨Z1959,Z5355,Z1959,Z1959⟩,⟨(R u53 Z2731 53),(R Z6282 u13 13),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3832,Z7288,(R u4 Z347 4)⟩,⟨Z1282,Z4725,Z1282,Z1282⟩,⟨(R u106 Z2174 106),Z5524,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2922 57),Z6557,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4042 u78 78),Z7437,(R u68 Z587 68)⟩,⟨Z1447,(R Z4875 u78 78),Z1447,Z1447⟩,⟨Z2295,(R Z5812 u120 120),Z2295,Z2295⟩,⟨(R u64 Z3070 64),Z6782,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z916,Z4346,Z7692,Z916⟩,⟨(R u106 Z1743 106),(R Z5179 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6046,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,(R Z6922 u13 13),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3677,Z7189,(R u68 Z167 68)⟩,⟨Z1135,Z4644,Z1135,Z1135⟩,⟨(R u103 Z2008 103),Z5405,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2750 117),Z6350,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3877,(R Z7328 u13 13),(R u65 Z415 65)⟩,⟨Z1329,(R Z4765 u78 78),Z1329,Z1329⟩,⟨Z2190,Z5565,Z2190,Z2190⟩,⟨(R u121 Z2942 121),Z6666,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z667,Z4170,Z7484,Z667⟩,⟨Z1509,(R (R Z4899 u78 78) u120 120),Z1509,Z1509⟩,⟨Z2348,Z5836,Z2348,Z2348⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6806,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z969,Z4388,Z7746,Z969⟩,⟨Z1818,Z5206,Z1818,Z1818⟩,⟨Z2610,Z6114,Z2610,Z2610⟩,⟨Z3471,Z6976,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,Z7048,(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),Z4420,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),Z5284,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2673,Z6202,Z2673,Z2673⟩⟩,⟨⟨Z230,Z3739,Z7227,Z230⟩,⟨Z1195,Z4692,Z1195,Z1195⟩,⟨(R (R Z2052 u39 39) u48 48),Z5452,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R Z2805 u120 120),Z6441,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u15 Z500 15),(R Z3978 u78 78),(R Z7379 u13 13),(R u15 Z500 15)⟩,⟨(R u95 Z1379 95),(R Z4796 u78 78),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2234,(R Z5683 u120 120),Z2234,Z2234⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6740,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R Z4239 u120 120),Z7595,(R (R Z784 u32 32) u48 48)⟩,⟨(R u96 (R u95 Z1584 95) 96),Z5100,(R u96 (R u95 Z1584 95) 96),(R u96 (R u95 Z1584 95) 96)⟩,⟨(R u112 (R u103 Z2429 103) 112),Z5872,(R u112 (R u103 Z2429 103) 112),(R u112 (R u103 Z2429 103) 112)⟩,⟨(R u95 Z3255 95),Z6845,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3581,Z7077,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,Z4510,Z1087,Z1087⟩,⟨Z1929,Z5315,Z1929,Z1929⟩,⟨(R Z2715 u120 120),(R Z6253 u13 13),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u15 Z289 15),Z3794,Z7254,(R u15 Z289 15)⟩,⟨(R u57 Z1250 57),(R Z4713 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5498,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2869,Z6514,Z2869,Z2869⟩⟩,⟨⟨(R u4 Z557 4),(R Z4028 u78 78),Z7411,(R u4 Z557 4)⟩,⟨(R u96 Z1425 96),(R Z4825 u78 78),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u112 Z2273 112),Z5707,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 Z3036 121),(R Z6764 u13 13),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z891,(R Z4300 u120 120),Z7650,Z891⟩,⟨(R u1 Z1663 1),Z5157,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2498 112),Z5998,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3351,Z6902,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3635,Z7167,(R u4 Z154 4)⟩,⟨Z1118,Z4620,Z1118,Z1118⟩,⟨Z1965,Z5362,Z1965,Z1965⟩,⟨(R u117 Z2737 117),Z6298,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3839,(R Z7297 u13 13),(R u68 Z361 68)⟩,⟨Z1302,Z4729,Z1302,Z1302⟩,⟨(R u106 Z2178 106),Z5529,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2929 57),Z6606,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z595,(R Z4048 u78 78),Z7441,Z595⟩,⟨(R Z1472 u13 13),(R Z4881 u78 78),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R Z2319 u13 13),Z5816,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3086,Z6787,Z3086,Z3086⟩⟩,⟨⟨Z926,(R Z4356 u120 120),Z7708,Z926⟩,⟨(R u106 Z1755 106),(R Z5183 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2576,Z6061,Z2576,Z2576⟩,⟨Z3418,(R Z6928 u13 13),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3694,Z7197,(R u68 Z171 68)⟩,⟨(R Z1153 u31 31),Z4648,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u103 Z2012 103),Z5410,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2754 53),Z6362,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3881,(R Z7337 u13 13),(R u65 Z424 65)⟩,⟨Z1337,(R Z4769 u78 78),Z1337,Z1337⟩,⟨Z2198,(R Z5577 u120 120),Z2198,Z2198⟩,⟨Z2946,Z6694,Z2946,Z2946⟩⟩,⟨⟨Z671,Z4178,Z7509,Z671⟩,⟨Z1519,(R Z4903 u78 78),Z1519,Z1519⟩,⟨Z2368,Z5856,Z2368,Z2368⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6819,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z978 4),Z4398,Z7763,(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),Z5219,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2634,Z6129,Z2634,Z2634⟩,⟨Z3491,Z6982,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,(R Z7056 u13 13),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),Z4484,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1891 53),Z5291,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2680,Z6218,Z2680,Z2680⟩⟩,⟨⟨Z249,Z3775,Z7235,Z249⟩,⟨(R Z1207 u32 32),Z4697,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2060 103),Z5478,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u53 Z2810 53),Z6454,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z529,(R Z3985 u78 78),(R Z7386 u13 13),Z529⟩,⟨Z1387,(R Z4804 u78 78),Z1387,Z1387⟩,⟨Z2239,Z5693,Z2239,Z2239⟩,⟨(R u57 Z3002 57),(R Z6748 u13 13),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4246,Z7627,(R u65 Z840 65)⟩,⟨(R u95 (R Z1605 u79 79) 95),Z5110,(R u95 (R Z1605 u79 79) 95),(R u95 (R Z1605 u79 79) 95)⟩,⟨(R u112 (R u103 Z2435 103) 112),Z5961,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,⟨(R u64 Z3266 64),Z6860,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3587,Z7105,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,Z4604,Z1098,Z1098⟩,⟨Z1939,Z5326,Z1939,Z1939⟩,⟨(R u53 Z2721 53),(R Z6266 u13 13),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3801,Z7275,(R Z328 u79 79)⟩,⟨(R u121 Z1265 121),(R Z4717 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z5502,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z2879 64),Z6538,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4033 u78 78) u120 120),Z7421,(R u4 Z564 4)⟩,⟨Z1430,(R Z4846 u78 78),Z1430,Z1430⟩,⟨Z2278,Z5795,Z2278,Z2278⟩,⟨(R u121 Z3040 121),(R Z6769 u13 13),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z901,Z4305,Z7667,Z901⟩,⟨(R u65 Z1700 65),Z5163,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u112 Z2504 112) u128 128),Z6014,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,⟨Z3357,Z6910,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3642,(R Z7178 u13 13),(R u4 Z158 4)⟩,⟨Z1123,(R Z4633 u120 120),Z1123,Z1123⟩,⟨Z1971,Z5388,Z1971,Z1971⟩,⟨(R u117 Z2741 117),Z6310,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3859,(R Z7302 u13 13),(R u68 Z371 68)⟩,⟨Z1312,(R Z4751 u78 78),Z1312,Z1312⟩,⟨(R u106 Z2182 106),(R Z5555 u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2933 121),Z6622,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4134,Z7451,(R (R Z647 u78 78) u79 79)⟩,⟨(R u95 Z1485 95),(R Z4891 u78 78),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2328,(R Z5828 u120 120),Z2328,Z2328⟩,⟨Z3098,Z6791,Z3098,Z3098⟩⟩,⟨⟨Z940,Z4360,Z7720,Z940⟩,⟨Z1779,(R Z5188 u120 120),Z1779,Z1779⟩,⟨Z2585,Z6078,Z2585,Z2585⟩,⟨Z3451,Z6935,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z175,Z3721,Z7211,Z175⟩,⟨Z1161,(R Z4677 u120 120),Z1161,Z1161⟩,⟨(R u103 Z2020 103),(R Z5414 u120 120),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2758 53),Z6382,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3885,(R Z7343 u13 13),(R u65 Z431 65)⟩,⟨Z1341,(R Z4779 u78 78),Z1341,Z1341⟩,⟨Z2210,(R Z5581 u120 120),Z2210,Z2210⟩,⟨(R u57 Z2951 57),Z6719,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z677 u13 13),Z4183,Z7567,(R Z677 u13 13)⟩,⟨(R u96 Z1528 96),Z5074,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u106 Z2379 106),Z5860,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u64 Z3170 64),Z6826,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u4 Z986 4),(R Z4406 u120 120),Z7805,(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),Z5227,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,Z6146,Z2649,Z2649⟩,⟨Z3498,Z6997,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38413 ok38413)
