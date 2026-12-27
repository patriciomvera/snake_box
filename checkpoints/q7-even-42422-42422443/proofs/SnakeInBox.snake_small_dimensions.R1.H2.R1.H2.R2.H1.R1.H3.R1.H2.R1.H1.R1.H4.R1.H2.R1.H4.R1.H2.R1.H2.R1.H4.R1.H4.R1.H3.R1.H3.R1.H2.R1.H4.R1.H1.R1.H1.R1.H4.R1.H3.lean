import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s16048 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1026916379263664174) (lf 90119) (lf 90119)) (lf 9002839869819446395028) (lf 57731273252903) (lf 3441009)) (node (node (lf 11610988683) (lf 1080983764853325914) (lf 11610988683) (lf 11610988683)) (lf 1548473) (lf 8523735143) (lf 810743599498428462)) (node (node (lf 11476983971) (lf 118756785979406) (lf 11476983971) (lf 11476983971)) (lf 5167947789) (lf 7986798679) (lf 126452763508820)) (node (node (lf 95119232770189) (lf 114361960628286) (lf 95119232770189) (lf 95119232770189)) (lf 66526426882133) (lf 3162391) (lf 14630469686))) (node (node (node (lf 1335443) (lf 1116991671688134708) (lf 1335443) (lf 1335443)) (lf 11511308765289750265880) (lf 136905372803303) (lf 3391869)) (node (node (lf 10134659219) (lf 1022418281489170468) (lf 10134659219) (lf 10134659219)) (lf 918844288368394372) (lf 13577312605488510795824) (lf 98964972666932)) (node (node (lf 1368103) (lf 6936714444521079078934) (lf 1368103) (lf 1368103)) (lf 1071978771065127054) (lf 136905641107641) (lf 125353386082400)) (node (lf 91277957943850287122169894) (lf 6376087579) (lf 3309873) (lf 786516))) (node (node (node (lf 581639) (lf 963872580610719802) (lf 581639) (lf 581639)) (lf 9224218816401005428890) (lf 811051) (lf 12080685108)) (node (node (lf 10134634630) (lf 15235268670) (lf 10134634630) (lf 10134634630)) (lf 5973286981) (lf 2007251) (lf 8926265398)) (node (node (lf 7046897705) (lf 101166076067876) (lf 7046897705) (lf 7046897705)) (lf 5973385299) (lf 1720444884026638398) (lf 1144046255673950320)) (node (lf 16174686383) (lf 1567305452923551820) (lf 3350935) (lf 136355548954736))) (node (node (node (lf 1384581) (lf 1026940568519524436) (lf 1384581) (lf 1384581)) (lf 34638576148527) (lf 7584194661) (lf 837764097616855084)) (node (node (lf 12550627467) (lf 101164465455116) (lf 12550627467) (lf 12550627467)) (lf 1679563) (lf 8121131093) (lf 1080966174076698682)) (node (node (lf 11611234467) (lf 118759067680816) (lf 11611234467) (lf 11611234467)) (lf 135804653084887) (lf 3195149) (lf 11677630510)) (node (lf 33538930286629) (lf 1859779) (lf 3277145) (lf 1080958476085788716)))) (node (node (node (node (lf 286731) (lf 1144009971320225838) (lf 286731) (lf 286731)) (lf 34638441930775) (lf 135805189808295) (lf 3391859)) (node (node (lf 9961448974183116652550) (lf 1144039658134208608) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 4765294659) (lf 17114734831) (lf 918829990421299246)) (node (node (lf 88253503491431971867082756) (lf 6493947549655459119124) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8707800064226900869260) (lf 16712130775) (lf 136347495596039)) (node (lf 130303739076749) (lf 66526963769429) (lf 3293463) (lf 12482936890))) (node (node (node (lf 1089541) (lf 9371981916323250487348) (lf 1089541) (lf 1089541)) (lf 16711622825) (lf 136904835899593) (lf 3539325)) (node (node (lf 10403111059) (lf 15235072038) (lf 10403111059) (lf 10403111059)) (lf 12027664485213765386246) (lf 1085498367919587536) (lf 1026919680013271092)) (node (node (lf 1035920284480454790) (lf 101165136543766) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 12396644407632368042000) (lf 1121531563521802424) (lf 139646903238752)) (node (lf 131403519221927) (lf 1126021967331868826) (lf 3408183) (lf 16643981396))) (node (node (node (lf 1630343) (lf 9150548933142830039098) (lf 1630343) (lf 1630343)) (lf 4094124077) (lf 1941707) (lf 1089620)) (node (node (lf 3825410071) (lf 15235334214) (lf 3825410071) (lf 3825410071)) (lf 7047159881) (lf 2023635) (lf 126452897726518)) (node (node (lf 15637749927) (lf 96768163708966) (lf 15637749927) (lf 15637749927)) (lf 46734814781461) (lf 1148555359906676926) (lf 11543167020)) (node (lf 16174686377) (lf 140202699612375) (lf 3260741) (lf 810742496564248620))) (node (node (node (lf 1006739467) (lf 131948912312404) (lf 1006739467) (lf 1006739467)) (lf 12819325103) (lf 7315693613) (lf 94563637493767)) (node (node (lf 1269901) (lf 114358605185036) (lf 1269901) (lf 1269901)) (lf 1663171) (lf 958517) (lf 112159246417996)) (node (node (lf 12550791339) (lf 104465953177656) (lf 12550791339) (lf 12550791339)) (lf 122609976631447) (lf 3326221) (lf 139649654702126)) (node (lf 93091568025198314593337380) (lf 107598678076773038304280644) (lf 3375461) (lf 981879283209945132)))) (node (node (node (node (lf 1138821) (lf 1144013269854765108) (lf 1138821) (lf 1138821)) (lf 93696104730989123407855638) (lf 1908841) (lf 3375481)) (node (node (lf 5435957263) (lf 16845488142) (lf 5435957263) (lf 5435957263)) (lf 14161584323) (lf 1958119) (lf 1026916381478387758)) (node (node (lf 125906229436579) (lf 91269397528596) (lf 125906229436579) (lf 125906229436579)) (lf 14966988999) (lf 2039929) (lf 119855693693018)) (node (lf 8707655931444491223180) (lf 103972048137830297449857048) (lf 3244315) (lf 126456320278586))) (node (node (node (lf 565253) (lf 117654187327542) (lf 565253) (lf 565253)) (lf 33539064422427) (lf 9150634525732254580904) (lf 3441023)) (node (node (lf 10182981044251920580612) (lf 16845766704) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 15503909063) (lf 958515) (lf 1116991672560844852)) (node (node (lf 3288670247) (lf 96767358402586) (lf 3288670247) (lf 3288670247)) (lf 1728595) (lf 2056411) (lf 1117018060839911524)) (node (lf 8781505959233624260750) (lf 6510305365) (lf 3211577) (lf 14630518874))) (node (node (node (lf 204817) (lf 112156629172300) (lf 204817) (lf 204817)) (lf 1548475) (lf 1958091) (lf 1106016)) (node (node (lf 5973155865) (lf 15235481688) (lf 5973155865) (lf 5973155865)) (lf 15638012103) (lf 2056371) (lf 918836587491065914)) (node (node (lf 12416589993) (lf 104464745218086) (lf 12416589993) (lf 12416589993)) (lf 5704818709) (lf 3383707) (lf 119858310889516)) (node (lf 3959857203) (lf 6510338137) (lf 3227975) (lf 94564442882092))) (node (node (node (lf 11476770955) (lf 1117018059967332436) (lf 11476770955) (lf 11476770955)) (lf 139650796044462) (lf 16175177933) (lf 1026915281966759980)) (node (node (lf 1548437) (lf 91268994875406) (lf 1548437) (lf 1548437)) (lf 14698504331) (lf 16443547829) (lf 1026932874152804428)) (node (node (lf 1417261) (lf 107764756545596) (lf 1417261) (lf 1417261)) (lf 135804116066455) (lf 3260687) (lf 119858847760436)) (node (lf 101716973740181) (lf 128108474179749) (lf 3359079) (lf 95663954509870)))) (node (node (node (node (lf 1335431) (lf 918833286473154612) (lf 1335431) (lf 1335431)) (lf 66524279136309) (lf 66528037642341) (lf 3473785)) (node (node (lf 1204243) (lf 1022435872601735188) (lf 1204243) (lf 1204243)) (lf 97926681115941660810297348) (lf 1958063) (lf 1144009971790233646)) (node (node (lf 6641602578041397330052) (lf 7969822183543728963604) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1071978771065159878) (lf 13872496543863466033208) (lf 1080983766262743130)) (node (lf 1433647) (lf 136354006221000) (lf 3375405) (lf 119860458373196))) (node (node (node (lf 1613957) (lf 126450683084854) (lf 1613957) (lf 1613957)) (lf 11584834533905444192282) (lf 893027) (lf 8926167047)) (node (node (lf 98966046916740) (lf 16845832248) (lf 98966046916740) (lf 98966046916740)) (lf 5436416071) (lf 13651122103079349665842) (lf 112159112134710)) (node (node (lf 3825541157) (lf 6936723459416915230756) (lf 3825541157) (lf 3825541157)) (lf 14698602707) (lf 2089087) (lf 1080990363332509798)) (node (lf 11216124826914795094032) (lf 745549) (lf 3391803) (lf 16107044960))) (node (node (node (lf 79791760605869320014184452) (lf 981896875395989580) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 1548469) (lf 2056363) (lf 16644087928)) (node (node (lf 1270064576834265106) (lf 82472767504396) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 14564335817) (lf 9224480056518695862450) (lf 1026922978548154426)) (node (node (lf 3154485291) (lf 104465416306736) (lf 3154485291) (lf 3154485291)) (lf 103367511405016791359471638) (lf 3260681) (lf 98967723868206)) (node (lf 12148170899) (lf 827491) (lf 3424599) (lf 981879282807242796))) (node (node (node (lf 13624270987) (lf 1035945568885276758) (lf 13624270987) (lf 13624270987)) (lf 12819308721) (lf 15906480301) (lf 1080958477495304236)) (node (node (lf 2617548835) (lf 104463134605326) (lf 2617548835) (lf 2617548835)) (lf 5167996941) (lf 8121147447) (lf 119855827861588)) (node (node (lf 33538124849165) (lf 122058407919676) (lf 33538124849165) (lf 33538124849165)) (lf 9076798002144061472918) (lf 3227925) (lf 139650057355316)) (node (lf 134702322458773) (lf 8707908163813707907236) (lf 3539307) (lf 8043699246124900122670))))) (node (node (node (node (node (lf 155655) (lf 1080959575597416494) (lf 155655) (lf 155655)) (lf 9002857884217955877012) (lf 108203214782563847118798886) (lf 3457393)) (node (node (lf 13758734477) (lf 1144034160576036954) (lf 13758734477) (lf 13758734477)) (lf 1548465) (lf 7449927727) (lf 95666437537838)) (node (node (lf 12013854883) (lf 122055320911886) (lf 12013854883) (lf 12013854883)) (lf 114912724033677) (lf 7986798647) (lf 131950321729620)) (node (node (lf 103915460059277) (lf 118760007204926) (lf 103915460059277) (lf 103915460059277)) (lf 53332287348809) (lf 3211543) (lf 786486))) (node (node (node (lf 1597587) (lf 981883681256456244) (lf 1597587) (lf 1597587)) (lf 11511308765289616048152) (lf 136905372803301) (lf 3416479)) (node (node (lf 10403094675) (lf 1022420480512458788) (lf 10403094675) (lf 10403094675)) (lf 8412634141899923931268) (lf 132507191877809) (lf 98961684070407)) (node (node (lf 56628540203047) (lf 90170020102166) (lf 56628540203047) (lf 56628540203047)) (lf 1712209) (lf 136904835801273) (lf 131950321729632)) (node (lf 97318524510375) (lf 6107586587) (lf 3375413) (lf 15301640276))) (node (node (node (lf 1171591) (lf 102261024522298) (lf 1171591) (lf 1171591)) (lf 1548349) (lf 13355938164704931299370) (lf 1089590)) (node (node (lf 117657878806662) (lf 16845881406) (lf 117657878806662) (lf 117657878806662)) (lf 7047028805) (lf 2007219) (lf 9060483126)) (node (node (lf 11342766245) (lf 7010609514903689986084) (lf 11342766245) (lf 11342766245)) (lf 48933972369477) (lf 1148555360443678942) (lf 1144050653720461432)) (node (lf 11879686313) (lf 1826911) (lf 3547567) (lf 139654620758136))) (node (node (node (lf 1646725) (lf 1080983764853276756) (lf 1646725) (lf 1646725)) (lf 69823216705591) (lf 925805) (lf 918828890909671468)) (node (node (lf 14698111115) (lf 103363488743436) (lf 14698111115) (lf 14698111115)) (lf 13758980291) (lf 8121131061) (lf 1116994971095728186)) (node (node (lf 12550774955) (lf 122057602613296) (lf 12550774955) (lf 12550774955)) (lf 122610110881943) (lf 3244301) (lf 117659421818926)) (node (lf 33538930286613) (lf 1859747) (lf 3342681) (lf 1116987273641623596)))) (node (node (node (node (lf 548875) (lf 837768490630168628) (lf 548875) (lf 548875)) (lf 31339772698647) (lf 9076870068535266394310) (lf 3424627)) (node (node (lf 95667109314694) (lf 1080990361923141728) (lf 95667109314694) (lf 95667109314694)) (lf 5570601027) (lf 1974511) (lf 95666437783598)) (node (node (lf 88255274414891845003001860) (lf 84672327663636) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1062963875027697804) (lf 17114783975) (lf 139646903238740)) (node (lf 130304812884109) (lf 103971162662587912732344344) (lf 3326231) (lf 117660227125306))) (node (node (node (lf 106501) (lf 1144016568389681206) (lf 106501) (lf 106501)) (lf 136351858458792) (lf 136904835899561) (lf 3359103)) (node (node (lf 12013723795) (lf 16845684774) (lf 12013723795) (lf 12013723795)) (lf 98531217821732469624815622) (lf 1085498367919587504) (lf 1026919680147488820)) (node (node (lf 1035923583082487942) (lf 103364159832086) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 14027432137) (lf 1121531562716496056) (lf 139646433230855)) (node (lf 131403519221903) (lf 1126021967331803290) (lf 3424567) (lf 17046683732))) (node (node (node (lf 139271) (lf 981886979791339578) (lf 139271) (lf 139271)) (lf 4094074925) (lf 1941675) (lf 1106004)) (node (node (lf 5972893719) (lf 16845946950) (lf 5972893719) (lf 5972893719)) (lf 13490512069) (lf 2023603) (lf 131950321729590)) (node (node (lf 11879653541) (lf 101166210285606) (lf 11879653541) (lf 11879653541)) (lf 5973385285) (lf 9408965512754617893054) (lf 102266124582956)) (node (lf 1080961229026328744) (lf 17114587355) (lf 3342661) (lf 9371756731943835041836))) (node (node (node (lf 1812045835) (lf 139646433230932) (lf 1812045835) (lf 1812045835)) (lf 17114325179) (lf 893005) (lf 94567060373548)) (node (node (lf 1548443) (lf 81373390077966) (lf 1548443) (lf 1548443)) (lf 1794251) (lf 7852564533) (lf 981896877879017548)) (node (node (lf 11745452171) (lf 7969876246530466807864) (lf 11745452171) (lf 11745452171)) (lf 118211661586583) (lf 3162383) (lf 12080037940)) (node (lf 93091568025198314593337364) (lf 107598678076773038304280612) (lf 3391845) (lf 1144008871808598060)))) (node (node (node (node (lf 1204357) (lf 9371783757939645825076) (lf 1204357) (lf 1204357)) (lf 93696104730988573316399126) (lf 62129454243941) (lf 3408249)) (node (node (lf 3288473613) (lf 1022407285298987028) (lf 3288473613) (lf 3288473613)) (lf 1613893) (lf 16040911023) (lf 1026916381612605486)) (node (node (lf 99517413531813) (lf 6936768486617095995412) (lf 99517413531813) (lf 99517413531813)) (lf 14027382927) (lf 66527500640313) (lf 119855827910746)) (node (lf 8707709976289488486540) (lf 14564376776) (lf 3277083) (lf 136351925076026))) (node (node (node (lf 1155205) (lf 1035945568885194806) (lf 1155205) (lf 1155205)) (lf 11584834534455804051498) (lf 9150666052579047833768) (lf 3473791)) (node (node (lf 83418980840614172431630340) (lf 1022420481854636088) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 8486466154191170060422) (lf 974947) (lf 1116991671687872519)) (node (node (lf 3825541159) (lf 101165404979226) (lf 3825541159) (lf 3825541159)) (lf 5839167571) (lf 2056379) (lf 1117018059967332359)) (node (lf 1450033) (lf 6510305357) (lf 3277113) (lf 136354072559706))) (node (node (node (lf 598033) (lf 1026932871938080844) (lf 598033) (lf 598033)) (lf 12685107381) (lf 1958059) (lf 15301910628)) (node (node (lf 1269787) (lf 16846094424) (lf 1269787) (lf 1269787)) (lf 14027399365) (lf 1859795) (lf 102263507550266)) (node (node (lf 15637815465) (lf 101166881374256) (lf 15637815465) (lf 15637815465)) (lf 1761367) (lf 3178761) (lf 11543511084)) (node (lf 3959873587) (lf 6510338129) (lf 3260743) (lf 9371783753541599313964))) (node (node (node (lf 13624254603) (lf 1080990361923141716) (lf 13624254603) (lf 13624254603)) (lf 12819341497) (lf 16175177901) (lf 1026915282100977708)) (node (node (lf 1548429) (lf 96766553096206) (lf 1548429) (lf 1548429)) (lf 1679437) (lf 8523817079) (lf 1117004866700378188)) (node (node (lf 33538393350181) (lf 108864268189756) (lf 33538393350181) (lf 33538393350181)) (lf 9076798002144061571270) (lf 3326223) (lf 12080382004)) (node (lf 99517816152213) (lf 134705543946405) (lf 3457383) (lf 837765193840148526)))) (node (node (node (node (lf 1597575) (lf 981883680853753908) (lf 1597575) (lf 1597575)) (lf 66524279136297) (lf 132506789404901) (lf 3187075)) (node (node (lf 1543675923) (lf 15234924564) (lf 1543675923) (lf 1543675923)) (lf 97926681115943860034904068) (lf 1974385) (lf 98964972421172)) (node (node (lf 8412490009117514285188) (lf 101165002326036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 999913480043151502) (lf 136905775456441) (lf 1080983766396960858)) (node (lf 34637904994343) (lf 16644776136) (lf 3457325) (lf 13690994764))) (node (node (node (lf 122887) (lf 131948912312374) (lf 122887) (lf 122887)) (lf 9224227824150620029098) (lf 892971) (lf 136348368306183)) (node (node (lf 10256632912558071889926) (lf 855787289937690684) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 5973286983) (lf 2023669) (lf 8926167094)) (node (node (lf 7046766629) (lf 91270471270436) (lf 7046766629) (lf 7046766629)) (lf 14430134467) (lf 1720444884563640414) (lf 1117019160351539302)) (node (lf 11879702701) (lf 794709) (lf 3440955) (lf 16643981408))) (node (node (node (lf 1106053) (lf 1026932871938179148) (lf 1106053) (lf 1106053)) (lf 1548461) (lf 1663147) (lf 783720902088310828)) (node (node (lf 1270064576834265098) (lf 90169349013516) (lf 1270064576834265098) (lf 1270064576834265098)) (lf 15638077641) (lf 2007157) (lf 1026922978682372154)) (node (node (lf 3959791659) (lf 107763951239216) (lf 3959791659) (lf 3959791659)) (lf 122610110882003) (lf 3293449) (lf 11677384750)) (node (lf 12550824099) (lf 843875) (lf 3178841) (lf 94564443127852))) (node (node (node (lf 1155085) (lf 1080981565830070358) (lf 1155085) (lf 1155085)) (lf 1564857) (lf 7584211047) (lf 1116987274514333740)) (node (node (lf 11208532131) (lf 107761669537806) (lf 11208532131) (lf 11208532131)) (lf 5436448837) (lf 8523800679) (lf 8926265428)) (node (node (lf 90673421238059478307651620) (lf 127555966140476) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9076798001593970114710) (lf 3277077) (lf 12482723894)) (node (lf 6936804533563976614036) (lf 9003056068993060733092) (lf 3285391) (lf 918829987938271278))))) (node (node (node (node (node (lf 548871) (lf 963865984212058158) (lf 548871) (lf 548871)) (lf 9002857885867424645268) (lf 131407277777063) (lf 3482023)) (node (node (lf 918828891447050372) (lf 1035953265466703968) (lf 918828891447050372) (lf 918828891447050372)) (lf 1515697) (lf 8523735087) (lf 95666571755566)) (node (node (lf 1351717) (lf 127552879132686) (lf 1351717) (lf 1351717)) (lf 1062963875027697860) (lf 17114800375) (lf 131950455947348)) (node (node (lf 97318390243469) (lf 127556100358206) (lf 97318390243469) (lf 97318390243469)) (lf 66526963769431) (lf 3227927) (lf 15435874358))) (node (node (node (lf 1597603) (lf 8855419039062914973748) (lf 1597603) (lf 1597603)) (lf 12416622761) (lf 132506789388489) (lf 3441021)) (node (node (lf 12013707411) (lf 15235055652) (lf 12013707411) (lf 12013707411)) (lf 1026930679425286276) (lf 132507057660081) (lf 98965106884660)) (node (node (lf 783718705347707014) (lf 91269531746326) (lf 783718705347707014) (lf 783718705347707014)) (lf 62128917192781) (lf 1121531563521933528) (lf 136348368306272)) (node (lf 97318524510351) (lf 50033349713947) (lf 3424565) (lf 15435874388))) (node (node (node (lf 1237127) (lf 1116994970223018042) (lf 1237127) (lf 1237127)) (lf 33539064504365) (lf 1958125) (lf 1105974)) (node (node (lf 14362534022) (lf 15235317828) (lf 14362534022) (lf 14362534022)) (lf 5973352521) (lf 2056439) (lf 125353251864630)) (node (node (lf 11879653543) (lf 103365099356196) (lf 11879653543) (lf 11879653543)) (lf 48933972369429) (lf 1148555360443678910) (lf 95669054717996)) (node (lf 132503030833321) (lf 69825498701911) (lf 3195205) (lf 783720898799976492))) (node (node (node (lf 1646761) (lf 125351037239380) (lf 1646761) (lf 1646761)) (lf 69823216705583) (lf 893029) (lf 94563637493765)) (node (node (lf 14698373275) (lf 104463000387596) (lf 14698373275) (lf 14698373275)) (lf 14698520779) (lf 958565) (lf 1144016568860000314)) (node (node (lf 11611234443) (lf 127555160834096) (lf 11611234443) (lf 11611234443)) (lf 119311441649815) (lf 3260685) (lf 11677728814)) (node (lf 31339638464533) (lf 1876069) (lf 3277149) (lf 963864884700430380)))) (node (node (node (node (lf 548883) (lf 981883680853508148) (lf 548883) (lf 548883)) (lf 34638307581975) (lf 9076870068535266394278) (lf 3473779)) (node (node (lf 1140973581) (lf 1144046255204073568) (lf 1140973581) (lf 1140973581)) (lf 13356277955) (lf 16175194287) (lf 963865986829303854)) (node (node (lf 99517413499043) (lf 90169885884436) (lf 99517413499043) (lf 99517413499043)) (lf 1062962225558880396) (lf 17114783959) (lf 117656804655190)) (node (lf 6936768500368374268044) (lf 103972048106303450790821912) (lf 3162395) (lf 119859250413626))) (node (node (node (lf 172037) (lf 112156629106742) (lf 172037) (lf 172037)) (lf 1531963) (lf 136905372803273) (lf 3383707)) (node (node (lf 14161207443) (lf 972874283179769904) (lf 14161207443) (lf 14161207443)) (lf 127008023060679) (lf 1085498367919390896) (lf 1035926879268028468)) (node (node (lf 1384489) (lf 104463671476246) (lf 1384489) (lf 1384489)) (lf 16174948557) (lf 1121530463204868280) (lf 1035953267547095140)) (node (lf 8781505959783715651750) (lf 1126020317460381850) (lf 3473719) (lf 14362083414))) (node (node (node (lf 204807) (lf 963882476215369804) (lf 204807) (lf 204807)) (lf 12685107381) (lf 1958115) (lf 14630821978)) (node (node (lf 3825410069) (lf 15235416144) (lf 3825410069) (lf 3825410069)) (lf 14027399367) (lf 2056419) (lf 136348368306230)) (node (node (lf 12416524453) (lf 7231970444888118886438) (lf 12416524453) (lf 12416524453)) (lf 5973385237) (lf 3195139) (lf 11543412780)) (node (lf 1466419) (lf 17114587351) (lf 3162439) (lf 837764092583657516))) (node (node (node (lf 1812062219) (lf 1035953265466703956) (lf 1812062219) (lf 1812062219)) (lf 17114325167) (lf 892973) (lf 981879285692973100)) (node (node (lf 10403094669) (lf 82472901722126) (lf 10403094669) (lf 10403094669)) (lf 1663115) (lf 16712114405) (lf 112159112298572)) (node (node (lf 12550758563) (lf 118759604551736) (lf 12550758563) (lf 12550758563)) (lf 122609976533143) (lf 3211535) (lf 102266661453876)) (node (lf 93091568025196665124454420) (lf 107598678076771388835266596) (lf 3457381) (lf 810743596881182766)))) (node (node (node (node (lf 1335429) (lf 918833285667848244) (lf 1335429) (lf 1335429)) (lf 1515577) (lf 66527500755045) (lf 3424633)) (node (node (lf 5435957261) (lf 1022418280415428628) (lf 5435957261) (lf 5435957261)) (lf 55531042086981) (lf 2089199) (lf 1035923580733145134)) (node (node (lf 125905692598437) (lf 96766955749396) (lf 125905692598437) (lf 125905692598437)) (lf 14966988943) (lf 13872496543863466164312) (lf 1026940570734198874)) (node (lf 8707709974640019669132) (lf 16644776150) (lf 3260709) (lf 139650460008506))) (node (node (node (lf 1220741) (lf 119853210615862) (lf 1220741) (lf 1220741)) (lf 11584834534455804051482) (lf 9150666052578913616040) (lf 3539327)) (node (node (lf 10182981059645284720644) (lf 882806688678707256) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1646665) (lf 974899) (lf 1144013270325116980)) (node (node (lf 7046766631) (lf 103364428267546) (lf 7046766631) (lf 7046766631)) (lf 6107619411) (lf 892989) (lf 1144039658604183652)) (node (lf 26941189365777) (lf 794715) (lf 3309881) (lf 15301640288))) (node (node (node (lf 598041) (lf 1080976068271833164) (lf 598041) (lf 598041)) (lf 12685107373) (lf 1859787) (lf 15436128358)) (node (node (lf 1270046982567772170) (lf 15571116136) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 14564270277) (lf 1859763) (lf 981886982274367546)) (node (node (lf 15637881001) (lf 7231970450385677025328) (lf 15637881001) (lf 15637881001)) (lf 52232775720983) (lf 3211529) (lf 136350985551916)) (node (lf 12550840499) (lf 53332690018385) (lf 3342663) (lf 918828887621337132))) (node (node (node (lf 10403045515) (lf 1117019159478976596) (lf 10403045515) (lf 10403045515)) (lf 12819341489) (lf 15906676941) (lf 1035922481221517356)) (node (node (lf 103364428988556) (lf 101164599672846) (lf 103364428988556) (lf 103364428988556)) (lf 5167996997) (lf 8121147495) (lf 1144026464464650316)) (node (node (lf 26941055082509) (lf 114361826410556) (lf 26941055082509) (lf 26941055082509)) (lf 8191327264458147414166) (lf 3178773) (lf 126455917625396)) (node (lf 101716973625493) (lf 9003074085041039229124) (lf 3359083) (lf 837765194645454894)))) (node (node (node (node (lf 1204363) (lf 98962489638964) (lf 1204363) (lf 1204363)) (lf 66524279136281) (lf 136904835916005) (lf 3219847)) (node (node (lf 1812111379) (lf 15234940950) (lf 1812111379) (lf 1812111379)) (lf 125907840311491) (lf 13577312605488510992464) (lf 837768495663366196)) (node (node (lf 8412526037914533249156) (lf 103364025614356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1071971074081079438) (lf 136905775325369) (lf 1117012563281772634)) (node (lf 26941189316623) (lf 1794139) (lf 3522861) (lf 14362001492))) (node (node (node (lf 188423) (lf 139646433230902) (lf 188423) (lf 188423)) (lf 9224227824150620029082) (lf 909411) (lf 11543814188)) (node (node (lf 10256777027746147745798) (lf 16845865020) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 7047028807) (lf 2056437) (lf 117656670355510)) (node (node (lf 3825606697) (lf 96768029491236) (lf 3825606697) (lf 3825606697)) (lf 14698569923) (lf 1720444884563640382) (lf 1144040758115811430)) (node (lf 132503030849709) (lf 794701) (lf 3473723) (lf 17046683744))) (node (node (node (lf 1384583) (lf 1144026463994642508) (lf 1384583) (lf 1384583)) (lf 12685058221) (lf 9224444023323630321834) (lf 810742499852582956)) (node (node (lf 12550627475) (lf 6936723446222775697420) (lf 12550627475) (lf 12550627475)) (lf 15638143177) (lf 991349) (lf 1035930177802911802)) (node (node (lf 3959808043) (lf 108863462883376) (lf 3959808043) (lf 3959808043)) (lf 119311441748119) (lf 3326217) (lf 102266258800686)) (node (lf 12550824083) (lf 1876195) (lf 3211609) (lf 1026915279752036396))) (node (node (node (lf 9887652990688889487364) (lf 1144031961552781398) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 1564849) (lf 8523751535) (lf 1144008872278605868)) (node (node (lf 11476967587) (lf 108861181181966) (lf 11476967587) (lf 11476967587)) (lf 44535388872717) (lf 8523800663) (lf 9060483156)) (node (node (lf 90673421238057828838834188) (lf 107764890763326) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 1777753) (lf 3293461) (lf 13690830902)) (node (lf 9002857885867424759972) (lf 9003074083391570215076) (lf 3375473) (lf 8855355985369596788782))))) (node (node (node (node (node (lf 155659) (lf 8855419035764380090414) (lf 155659) (lf 155659)) (lf 34638441930791) (lf 128108608413863) (lf 3359091)) (node (node (lf 1215980696489771014) (lf 1080989262411497568) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 104466222612656) (lf 16175194343) (lf 837765197128482862)) (node (node (lf 55528894341157) (lf 82473304375316) (lf 55528894341157) (lf 55528894341157)) (lf 936861435992506508) (lf 16712130791) (lf 136348368306260)) (node (node (lf 130304007577765) (lf 114362363281476) (lf 130304007577765) (lf 130304007577765)) (lf 53332287332425) (lf 3277079) (lf 17046683702))) (node (node (node (lf 7158066364012550996100) (lf 1144013269855109172) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 16711622837) (lf 132506789388457) (lf 3473789)) (node (node (lf 14161191059) (lf 16845668388) (lf 14161191059) (lf 14161191059)) (lf 1026932878649892996) (lf 132506789224625) (lf 981883683739484212)) (node (node (lf 8486285992611741450374) (lf 96767089967126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 62128917192777) (lf 1121531563521933496) (lf 139646433230853)) (node (lf 97318524477583) (lf 1126021967331868874) (lf 3473717) (lf 16107044948))) (node (node (node (lf 1368199) (lf 963872581281824826) (lf 1368199) (lf 1368199)) (lf 4094124085) (lf 1941731) (lf 12483338298)) (node (node (lf 1677910037) (lf 16845930564) (lf 1677910037) (lf 1677910037)) (lf 7047094345) (lf 2023651) (lf 126452763508790)) (node (node (lf 12416524455) (lf 104464611000356) (lf 12416524455) (lf 12416524455)) (lf 5704933445) (lf 1148555360443547838) (lf 98967589650476)) (node (lf 16174686381) (lf 14967070935) (lf 3227973) (lf 810742494550982700))) (node (node (node (lf 109962438164612) (lf 126450683084884) (lf 109962438164612) (lf 109962438164612)) (lf 69823216672815) (lf 7315693645) (lf 94566926155820)) (node (node (lf 1269909) (lf 107761535320076) (lf 1269909) (lf 1269909)) (lf 13758980235) (lf 958549) (lf 112159112200268)) (node (node (lf 11745452195) (lf 103366441533496) (lf 11745452195) (lf 11745452195)) (lf 135804250415255) (lf 3293453) (lf 136351119769646)) (node (lf 33538661720085) (lf 57731139018789) (lf 3318163) (lf 9150548925446248644652)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98962489393204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 93696104730989123407855654) (lf 9076870067985174806694) (lf 3252619)) (node (node (lf 3288473615) (lf 15234875406) (lf 3288473615) (lf 3288473615)) (lf 13624713411) (lf 17114718439) (lf 981880385204600878)) (node (node (lf 125905692565667) (lf 6936723450620822208532) (lf 125905692565667) (lf 125905692565667)) (lf 1062963875027648652) (lf 16577781975) (lf 1035945571099918422)) (node (lf 8707709976289488486564) (lf 103972048137830297584074776) (lf 3195163) (lf 12483035194))) (node (node (node (lf 303109) (lf 6443139126) (lf 303109) (lf 303109)) (lf 34638710399003) (lf 136905372803241) (lf 3408255)) (node (node (lf 10182836929063844724740) (lf 15235153968) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 127008023044291) (lf 974965) (lf 1035926879402246196)) (node (node (lf 2751782949) (lf 118757322850326) (lf 2751782949) (lf 2751782949)) (lf 131955422757064) (lf 2089211) (lf 1080989263820882020)) (node (lf 8781442908838841073806) (lf 9224371956382669815962) (lf 3178809) (lf 136353804124246))) (node (node (node (lf 598023) (lf 981896874993287244) (lf 598023) (lf 598023)) (lf 12685107373) (lf 2056431) (lf 1089632)) (node (node (lf 5972893717) (lf 14496325720) (lf 5972893717) (lf 5972893717)) (lf 14564270279) (lf 2056403) (lf 139646903238710)) (node (node (lf 15637749925) (lf 103365233573926) (lf 15637749925) (lf 15637749925)) (lf 48933972254741) (lf 3416479) (lf 117659287601196)) (node (lf 3691421747) (lf 139652943790294) (lf 3211591) (lf 981879282806997036))) (node (node (node (lf 9597722763) (lf 1080989262411497556) (lf 9597722763) (lf 9597722763)) (lf 140200551866543) (lf 16175177957) (lf 94566926254124)) (node (node (lf 1220749) (lf 90169483231246) (lf 1220749) (lf 1220749)) (lf 14698504387) (lf 16712114357) (lf 112159246516300)) (node (node (lf 12550758539) (lf 104466221613116) (lf 12550758539) (lf 12550758539)) (lf 135804653068439) (lf 3244303) (lf 12080283700)) (node (lf 101716973740197) (lf 134705812644037) (lf 3539301) (lf 8855247898978539700270)))) (node (node (node (node (lf 1597573) (lf 8043699249423435006004) (lf 1597573) (lf 1597573)) (lf 31339772813353) (lf 66528037642343) (lf 3449251)) (node (node (lf 5436219409) (lf 1022420479438716948) (lf 5436219409) (lf 5436219409)) (lf 97926090784102505085681668) (lf 17114718383) (lf 1116988374025961518)) (node (node (lf 125906229502117) (lf 7231952420594004721684) (lf 125906229502117) (lf 125906229502117)) (lf 14966907023) (lf 13872496543863466164280) (lf 1026940570868416602)) (node (lf 8707709976289488437388) (lf 136354006221000) (lf 3309861) (lf 13690896460))) (node (node (node (lf 1351813) (lf 125351037239350) (lf 1351813) (lf 1351813)) (lf 11584825526706189451290) (lf 909421) (lf 8925921287)) (node (node (lf 12147925139) (lf 15235219512) (lf 12147925139) (lf 12147925139)) (lf 4899528773) (lf 811059) (lf 102263507337270)) (node (node (lf 3288670245) (lf 104463939911706) (lf 3288670245) (lf 3288670245)) (lf 6107586627) (lf 208914994790460) (lf 1144039658738401380)) (node (lf 62125695688749) (lf 745557) (lf 3359035) (lf 15435874400))) (node (node (node (lf 598057) (lf 963882476886474828) (lf 598057) (lf 598057)) (lf 12685058221) (lf 2056395) (lf 16107217008)) (node (node (lf 1270064574753816586) (lf 16846225512) (lf 1270064574753816586) (lf 1270064574753816586)) (lf 15638012101) (lf 1728691) (lf 102263507648570)) (node (node (lf 1400875) (lf 103365904662576) (lf 1400875) (lf 1400875)) (lf 48934106488855) (lf 3227913) (lf 139649520484396)) (node (lf 12148170915) (lf 6510288977) (lf 3342673) (lf 963864884029325356))) (node (node (node (lf 11476787339) (lf 1117024657037197396) (lf 11476787339) (lf 11476787339)) (lf 1564861) (lf 15906676909) (lf 1035922481355735084)) (node (node (lf 1335331) (lf 103363622961166) (lf 1335331) (lf 1335331)) (lf 42336231399437) (lf 8121147479) (lf 119855693643860)) (node (node (lf 33538393350157) (lf 118759872987196) (lf 33538393350157) (lf 33538393350157)) (lf 9076770979996205891734) (lf 3195157) (lf 136351522422836)) (node (lf 134702591025301) (lf 9003074085041039229092) (lf 3457387) (lf 918829987132964910)))) (node (node (node (node (lf 1597579) (lf 1026919677798547508) (lf 1597579) (lf 1597579)) (lf 11511025036863824265240) (lf 128108608659657) (lf 3375485)) (node (node (lf 1812127763) (lf 16845553686) (lf 1812127763) (lf 1812127763)) (lf 125907840344261) (lf 13577312605488510992432) (lf 918833288956182580)) (node (node (lf 8412526040113757855876) (lf 104463537258516) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1071978771065159822) (lf 136905641238713) (lf 1144034161046044762)) (node (lf 34637770711055) (lf 6376087627) (lf 3457327) (lf 14630469716))) (node (node (node (lf 319495) (lf 918836585008037946) (lf 319495) (lf 319495)) (lf 9224227824150619963546) (lf 909355) (lf 11678031918)) (node (node (lf 84023517546404981246148614) (lf 12751495230) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 5436416069) (lf 2007267) (lf 119855693643830)) (node (node (lf 7046832169) (lf 6936804524210208047140) (lf 7046832169) (lf 7046832169)) (lf 14698569875) (lf 1720444884563509310) (lf 1144040758250029158)) (node (lf 11879702697) (lf 696397) (lf 3522875) (lf 136354877866086))) (node (node (node (lf 1646727) (lf 119853210615892) (lf 1646727) (lf 1646727)) (lf 1564735) (lf 1941613) (lf 94566925910060)) (node (node (lf 14698111123) (lf 96766418878476) (lf 14698111123) (lf 14698111123)) (lf 1663051) (lf 8121131109) (lf 1035930177937129530)) (node (node (lf 11745468587) (lf 114361021104176) (lf 11745468587) (lf 11745468587)) (lf 122610110881991) (lf 3178765) (lf 112161863598126)) (node (lf 1482805) (lf 1892579) (lf 3227993) (lf 1035922479140995116))) (node (node (node (lf 9887797105876965343236) (lf 1026940568519573594) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 12685090993) (lf 7584210991) (lf 810743599364210734)) (node (node (lf 12013838499) (lf 114358739402766) (lf 12013838499) (lf 12013838499)) (lf 5436448781) (lf 8523800631) (lf 125353251864660)) (node (node (lf 97318390292645) (lf 108864402407486) (lf 97318390292645) (lf 97318390292645)) (lf 53332287348821) (lf 3326229) (lf 688182)) (node (lf 9002857885867424759956) (lf 1892455) (lf 3408241) (lf 95663954755630))))))
set_option maxRecDepth 524288 in
private def p16048 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x56c11985b70c5a232c345493f8da20efc369493b806600dc49086090cb9248612f88d78ca600cc01b860909d200e4139865b0cc219c438b84650aa11cfe260835d0a51194e39f865291a718a44d04655806e251a329c037006622ac32186530c7a092c3204653807209cc3298061002a016c01b80331156049438a863d0c82041c32a48cb89ca11941ec85e90b460fb41a881ec8cab00dc31f86550246094449c48c789ca22e623285368e2b0f7c38a48ab838e058c0c845818a0a1602453c3d90bd216641f5817b113f10440d984aa90b324fc490820b1271166e302859a8fa7251448e81e512cd1f2e08389408e7f094c01a803709de26b238bc15d13391c56210850708ad1bde08389448c5714dc4ec862a8aa315442db44cf806a00dc26746eb82ba09841194609838e182236fc035006e1b222f6c035006e075412982028b4f07a42f686050b4d1b6e0198037037a057c0c846c9844e1abe12c80da8d1b048c49d461b838e186a339c403099a08ca30dc0370066182612d81968bb7275c2de456b8c2e0cc42b54581891215122acc62d0b6e08ca2abc033006e12ac229819088af121c20643f5891a0704255427387ba13b421183f48033006422b832d04e5133e113820084e714c413944c58c0a17b222bc019006600e42988457061209ce13986e707721bda139c531035f0efc1db86ea8337183c2ab8058803309cc00c842f035e066c03344bd8bb6129e30d858088b3188c30484b8835f006413984c5097a19cc29484a7035e08a2227c55900b106be46988b1099e131422c844f008a010c0238049113e224445581af11960ddc0ce83570d191aae2ee85778c3a15da349c7cb048e1f4a33bc3b50ced19ce29184a7085e19cc033468590be0efc42c467787720edc4284673889e010c22c8047035e011445c88b1113e2244455820b033a1a12305c09b017916ae30b85aa8bbf185c2b5c60b0971158630785de89a3186c2b544cd941616f20cdc457089e066a13fc61d0ac1066e0218049063900660cd8273089e12ac00c80370072235c45383e7118d09e612482470cb9006625e84c50a4e054429784cd089e14cc03389cb00320124206822704fe071c13c84d10ce61b7c39f86af0d9219dc083824704c6250a339c8d711561004465419b84e61334262844f097a066c21184ab07ea149c1fb81510072019c00c84d182a2089c0e381188337066c139c4c5089e12f421684a903630b64292419b8362066c29988bd044e09cc11486d9048e1aa2139c6db048e1aaa0d8c19b098a12f4293842f085a22f41398247036109ce29986db0db2019a0d8c4d1097a06c40ff8249006a09cc339806684e711640e380ef032506c635586a900cd066e25e84c50336149c216842f143214c41398531076e06c2139c865076a21820d8c7170e2a019a0cdca1b084210b40aa8a1908b2113c139827f118622c44df81b1115606b40cd8690836314bc39b8533045206c436d82650d2515662ac80b10bf615ea50dc44f04fe12aa0d8c459089e272c033804303611cde39a873700cd2866262844f097a108c255827f0a4d07260e480668a9714c424a82eb0a9613241d34a078a620eac1d48451140d285e50083ad08ba0cfc19e8165142b05840134a1383ba076c1714a118a5e142c2478544941f098c1bc49fd93fa15122ecc6170bb116fe2e185be941b16b4505c6050be5277613189dc8c5718ac2db853d096a08ca504c9b30c3d281e264854a940b094407289fa940703944d74a0188aa134c1d6498d85d611724c5c2d700cd05be299816f048226340ed81dd05cd163630d858c840b081402c416f8a66116c0b6816f131516d62f385b493ff101c21849fd899608ea2fbc5f70885188628685428a9f153c31045518aa2187c29b49fb8a6605a4134823e93ef11e44fb49f982c609544fbc08303250de627f853e86eb0de4264837493eb121427f82670a7927ce245845c93e3278c4f7c4fb090214f24f6c3df09220ac4287840e939b0b844e649eb8292050c1fb45f58aa217d422149e98886187c31685f485cf0bc4177802685c70b9c171802693cf0f841f1802693cb263c2fe49cd88f227324f1c9d90c552786318853a93bf020c0ca49dd83a608ca4edc15d03a608e24ecc62d0c3d275e302859e93ab0494249812893a7028405c45b3808e049424989c0880b088402c85b3040b17ec2ac41fb808e10140d4812681b707ec261820481b3036c00380d8814b029c05284d893a3075411d436186b60d8426c49cf81f6046a4e6c53302c611724e5c047028e019a4e4c2e508b9271e02482d100cd271607780f30405270e13d828512b126f602389bc9383050c02380fb025126fe0238147137b04a400a80669377011c0a2812a8b9b186c2e649b98a5e14144dbc49704da1512114c22900cd26d616d8066936718b42db49b183a613fc11c899f0a7926264c483ae935f14cc0b1824f047d266e1ec84eb08d2266a4d6c1d5040526ae1ee83f4935314c417283ac932f14c44cb49a7853a009a4d2c53106720f1c17583a6934714c419c83c705d60eba4d0c4e908da092c29b499f8c5e16e631185b8933b0744119499b820e0fb24ccc2510475265e1758339075d26560e982369327076c0944991851a0b2c27682a4931f18b4315498d875a135c120498b875a262619e833f004d) (q (ReplayFast.packedGroup 6 0x182e24b81690c15235e0ea81fe8aab09542aa48b9822e11dc1fe416f81ca05ba455c2e50db9229e0b1823a913f058c299473f85ca0e9a299c24d0a65150e285848f0a851b7623c80830615194e32986dd02491cf64f185368927124c205471f81ca09440b746dd81f60fda36dc2dd08151b260a481248d6b0a5c2e080588d5b174c308429f88ea0a7c4d5407580ea022a2d0c54f0c2515560b1824088670554219454d84a609020dcc5550b4206e205fc0bf094e1532354c1bf00cd152613684970a911a7628685a28d1b14341e686168387070c03340a981520302316c1530865188e28286168637114418d461d851a0aca30bc4950a8518561c08514832318240c8460f8a62285a03bc04300ed183629889888c1714bc4fe460784c626c2302c4c90e7d180e01e860a880b11cc20245fb88e622aa2fcc15100cd17de23c89de8be309844ed43e987b20fa2057c02d015d042e017810a821300bc084429780620a5a14cc031053101f6015807c80ff00ac03f40bf807a02fa05ec03d017902ee01e80ba816700b4059408980760222043c03b010d02d601680b4853700c414d40b1805a02c2155c04105550aa602082a888070f6c20145eb8c4617aa2adc62d0ab5174e31685f08b9317ec2e445958bf616522b2c5fb0ac915c62fd85708ba317ec2e945c78c1e171a2c2c60f0b0915e630785788b87183c2e8459d8b8616722f3c6050bed178e30286028b97185c30a45a58c2e16922e0c5c10b95175e2e085e28bab17042eb45c58b8217522d0c5e70b41165e2f38596801f1874007458f8c3a17122aec61d0b1d12e630684b88ab7181c25c44438bf2110a02cc55d00b115562ad80588aa7155402c454d8aa60162007c54d001d19ce08283ec87d70f641f543ed87b20fb22c0c52f0b01133e27784ce88af0f7c22b43f5865a0fd2014c4710051197623c89f88a970f2c2a546218a5e18820fdc14503f516ce0a185b28cab011c4ea465387ba27aa31bc03513a514ce29989d08b6f050c4e745a38a5e26da092c0470249049e02381268253011c09442b380920aca2a3c52f0a8d151629785448a9314bc2a445438a5e150a095c0470255046e01b811a875714c41d543a98a620ea21d7c531075d0e9e29883a6875b14c41d6440f87be103a061c0450185031602280c48117010c04540858066021205cc0350171030602280c087ef0f741fb43fb87ba0fea206c3df0819102e1ef840a823300dc08c411f806e047a08ec03702390a8e01c82a2854300e415042a580720a92153c039054d08ee299823a847b14cc11e423f8a6608fa120c53304810fe61ee83f887fb0f741fe427388de09ca0bbc531140105ce01c899080f305dc0b988da80ef022c03b807908b916664b289610a26254a296c4bf098e1492295c469020e05ea240c52b097614b21fac48b05c20c7a014c48b065a12b200cc01900c200dc02d803500520fd421086370902090c2cc84fb844e036a240c035006e1b2400c806100b600a41fa84210c6e26e401c82730ca611b427d86d90d521b14396873502b613a4131848089f701841fa842100c626f402d81c1091a18dc4dc865d035a055c22d86470ce613ec34d82630b4513ee27283d908da041c0e88655114e098c31686c70b6e181c27d82370972034c1d18331075a1afa339c4e507b211b436786b50e7a073c2818107114e18b42db8607132a12e406983a306620eb438f465d89ca11b41fa8421091a26e412f865d0c8d168e23684e50b4619760ad86550d6a1ab4240c4810c5519560ad810703a2156445345a3806e168c34e46538032018402d802907ea108431b89b90db6197433a86610cfa13a432f826313e200e413988b90ce118de0e0848d02d209a40d68993133100a601a80370d9200a230dc26504c21b3a304c65f0cb6098433045f387b6120c2818636832319d432f865b0cc20f6c24185030246057433940298032194c01c82730b3200a42c081910cfe1aa434e86b508ca167e272815d0369064600c80290b02194c2cc803904e613a40c8846d0b3e1a4436c873502b206d613281b48b3f00643298599005206442c081070b3e17cc343869904c619522f9c5f30c11167e00c86530b3200a40c8868300321604304859f0d6d182601b85a3820e251a0c8c03904e6064430d8670832313a42c086530066016c00a803700c211942d181250e2a182432d86870d321a540e3819104c612040ab862a8c13194c46b85f384c2099c37245a3806600dc30485810ca6235c2d1859f84ca1b3a014c6530b3200e4139805b002a018412f8029024a1c542f9867f0d521a7435683d902ba074c2cf82328be7016c03080150ca6166401481250e2a097c01c827312421a3434886d90e5a056438b83db0b3f048c28184830b7a18142cf85f30916068444f84028d1b194c2cc80291242073c12f81070d1a250c343468d8ca616640148921020e005423684e900b60184092825f02b21a3438b85b70c5a122c453468d820e1c5401b868d0db91826304865a8c6f048c20145a3806600dc30486608b3300cc01b8243080a09e434e824b0cc110160e381968053194c49d80290d3506d6242862a805311b412f803904e600a428884e90d6e1b1431b868302ba074438b83d9020e16dc31685e90b32168c1f583ed02f607a40f6813f058606d406684049287) (ReplayFast.packedGroup 6 0x80a517ca2f08da1f6a517c46310d2071c235802910a110de21b843b13d528ae2f9886685470a8c00f80848233052c08c437587ae0dd2481c2a112060a92110c5130441288624c831c93a30fc408e45c7813a033c4e8429f8b6e076c278829e852f03442898390800b00c42e3819b000a0a5a302c27f00d1159e0a989b4833b067443843f583ae009a1f9c0fb0acd0dd615f834b05f60fcc14b41a588e20b841fa8077834a01da1b9c3750a1218141b946358c6a150211ac62f0b7208d250cc4611479283619c83c9074d27fe2318a3893cb0574303470981361c22061c36d0185241617f806980d224124dfc51107352656284839a920b023403f490388ea0fda0c0c18108b9177601882bf0409175616780668ad3147429080a4865301fc2b485d50651065e2be85b5044506360c6844b032d0e361c68a0d0bb90fce1f9838a920304a432a840a880f101c09448ff85120aa247ec2d705490b2e14682cb054123ee16a839291e3025417e807e91df01ac03f43cd8a1a0f342a348ed82aa019a475c0c9028202ec2c4c2210b6a1622384c0c7142e1c222b6c08d0ad922ce17d82969147053c4e3439985b20e62006ca2f0169001e00680070602170403f41f7860201fa0f8c28f054507be0f7811c80e702e40f881f709b101c6038807308b922861f882a2912f0b5c50c41db8286076a227c02d089d225601680cf058a113a449c03300cd22464fc80d70b9f01442c9856500fd163e15b828905520a5c2c785ce8d0b137429b41ab8cee1a141dd83bd109d06960d281ab08b9223e04e83511459222e1ab80bc910f02740f280ae910b0a9401180b8827700bc065803d059204ea355c09d019e0d3405886ab07150da61b480ad0185042e09780f90215165e063859690eb00c4160820490e301b404446398c72228445981e7112921b620b886c8e67078c06680ae8e13026c05d46c985b20e6a359c1e7137d01be037808a8d4701ac03e46398c72225c0f088928c73078c0f288a28c6f066c2a985630aee28822f0c46113c9104e438841310e912f60658355017a12f41c54525811a08121f7c3ef110a106444543ef882a105c443437187ba0f8415241c5838a0554255436b85a60c0c19741b1898e12fc16d81b085a3053408e41f981c6037c01340b388fa13cc29e404f89e22652001c03d000623b2026c2cf072d000e1b5804111fa03141b2890105a207e4475800311f605cc146852509e20fbc1b88904800707e447582d1008223f40628365120200fc478834f0c72000c351804500ce272c0a188f503ca23ba001c34f06a60014001804d009e077c059857b0afe17242eb8297077a0e2a0fcc2d1008223f4062836512020dac01f88f10c6e07e40fb84ef09e223bc47a852511f61784482814913fd178628983e70e65149614682a485a3010447e80c506ca24041b6890306a600fc47882ad05a20b3416589c1120a23fc47d88ef07aa0f9c1a58005009a013c1c5829907e717242f0437186d600fc4788a2b11ea144c38486b3069e079447d88ef07e60a921b5c88f1122010447e80c5018202ac1b5837109b1102605080c28477101c204852483b703ec08c416d83b605b411d440f881e1b242054a5d88ea0a741fe4a5b88f20652521c4df1485295e2828a5694b313fc29e4421890e1084254453b8e7a14ea52bc26b0a892956010812494a7106428a45eb8bd61452528c53d087e08ca1a2c5a50b96177c0f583450a31180628b85cb0c0118862448620949f179c25c4a4d829e047a525c15b0465292620881b3093d279623e84f30832279429e4a47899607f251dca3b0c65291608b8477031d27664ec8630948710641f445eb8bd6184a520c49d07ae145251fc26312dd28f620983e89477178c24f4a3989d2091c29b4673852619ca51bc0d30471265623b899493cb279424e4a35946a1f661dd83b50fb110be217801900cd28d63ed83b70fd104260f281088b8702b405584d88ae717142b9430f8ac6170c1544307861e11241834a33815e28c610f8a2f8b6a15f2516c2b7051202c451382969457051c115430b8896116c18541f583ea02e2514c4f107f90c862e2858a86370c6c19045c1852e17042b447e7944e02c23f1c7e307120e143eb47e38fc60dfc3f34a278b8215fa512c44908b6063a511ca0b097128661f882a48b2f026c50c45678286049202ac05500a6015c08485970afa159c510c0af000e01f250fc3530725287630580b0943702740584a198c06285e2c18a0d8aee02c2500c5970af927f6146861d083a0a922b6c0690ad926de05789b7017927c603480888adb021c4f8856c93f3027c06b80bd0b0a16424f8c27f00fd12de06b858d0abd12ce25984b713d714f44f1c99f0465277e0a5811c931700e44c549db85c21b724ecc5cb0a2d156e2ad861093ab027c05d49d380da021a4e8c34d0161273e23684e70a6d1876165861c937f03e408449bd815e26de2bb8582827704ec10249b184d609444cec23d047e132c22985448c1715942bd426f84de182a108c1cf0421264608384eb07d51c5e123871684d3094c4c8416984d205a24ccc50509de089c2944995822e0fda4c9c1230be62834107499183aa08f20b4c1690a6526262e585189287020c23c815f0376064a49dc12312a1248624a854491b7116c0c9423583a608d2095c1470255))) (q (q (ReplayFast.packedGroup 6 0x1fac02788268373098c1308809038206e412ec9cf077e1fac4a1885c8373126c1c0833304c61cac393826103a613e427086270c4a166c2ec85cb0bbe0e5c30a83d9088210e44568209043a086c10c841111120d64413804f08de0af427887eb03720fdc1248093020a05f20e2ca830f06098c3de412b8256211c4d28346835b092c39e412b82560d1a0b3c46f154d04ae2a581670a62138428889a5072a097427c812b117e260c1c0887b10fa296431883410bbd04ae0958487091a096c23981c713ae0a1c53c84ab05b60714208841b00ce1c8438683d90ab504ae12e848d04b6071c1438511072a23044c181ad07022014095893b10f11236288839509721f944c142b186720f1c15889a2835b1234532815f144a27040d644ad891a25aa1f4c15f1489059e27084b503a6074436086c3101e09641f48a83107a25bc12487d102ce20ec5308837016e20b20b3c1d307d22a0c0b3883c87d3074c12ec511072a2a84418416783a6074440782590d861b0425a853109c220b41f4883907be121c4b5825d0a7e14f41e184850756059c3f8425d88e214c4319862f098a153c4e787d104ba29a404184650ce50fa612c86c30d8227bc319862f098a153c4e787d1010602dc2028837020a10545354347950e0edc1f4884b097220d427c87e9110617ac12d8a3f1102091c1a3882287d3212c25c83b7106a1c4c38887e907d2096c23981c709120a1c25584ad038a26d241ac3b71069211e28883951542211a425c3b71096074c41a45eb949e212c25c87e913b606aa1f4ca4f09f2212c440846309721fa41f4825b104608641238a3911762a321f4c881068f096425c87e90e221c4c27081ab155602dc1f4887f06820d1c22c44b982b609244e78a090465116620c85eb14850fa623187110e26138425c85df08b213143128613139e1fa405b887f08320fa2555c7110e260f6445d887f049202dc3f44a4f83a62a1a287c99f04710ac628782b113d702a41bd44038246100a2adc4e10666156a4f0c265090a05744f5439f949e177c1cf89e0868710641ec84f309c218cc31884c50b960d0c2ef4aa9936617a2553c41b09552a9608388ca82d71234298847102d52a8e23789aa95430e044c143af81c60bc41d74a9f942a071c22989f6836b09240ad846d036919ce3398404953b0b9450649cf8492273a54dc15f09312a664bb897b0a26259a310c3c90c412a5e28684d8905b0efc41642a194e20a8254ac33907920eba549c45b0759080e01b803504052a461e58546951f121439e4a8d88f61892545c4850a7929462dd863114a112ce22084b2951325dc4b8834f12392a1e1db884a94cb12345324a8585aa0e6a0d2c1a500512a0e28683c90a8d185e1e586168fcb0e043f2425d8fa21b0c3608a15106d06f612e81bc82d70b944d48177067a0cfc0b5845c86130cb41708308837b06f40af89f693b70cb44ed49bd8136031c4de4a81832a0c322adc4f70ab618521b0c361072929c601c803707f90a8653882a087d314541a583e885cf0b9c22a84d885cf075c1734a7f87ea1362280c4e7066614022a6c1d50a9929f6283840a868714541a18a4288f713e40e78344880711ec20b84f50805094e129816e937b26f405d4a7b88ea0fe2280c3db0a0105ae0b58167004d2636041830b13ed18562708614872f13841cb44998932263248cc2951485185627b86148a0314042ef440d891e142c206434589c20d1248bc919122d0656224845b032929e601b803303190486090840c854328a415083f6939322e402782a185ae0a824b5c471139124661a6835112d5245e48b834b1231145e0918516934f13c44d34a77888a11441824a7585aa0a92539c5070819269e23a89ab134e0fda538c111004d1b6e14782a0872f13dc1c08518809b0e5c02686da8bfb0c8c18345d38ba617f2356c4990359145e27a847b082e100c3568516934f04444d349d7838e11cc25645ad82ba074c091820f0342275c2d64a6f928e05e44724a478976291a530ca3b14c22762536c411093d29ae23284e507d50b9e26b81d905ce0eba1d5ca6b03f20ea41d5833f05e2009a535c33d05de0e9a534c2e50106299e23c830c88c3118420c84c50bc6290c17d849c81db036c512818d01da0eb24ecc41913b202ca21ac155086928ee23e84610166106451d455988ca091c27481d1118e1cf430f843f0ab129960af847308b9277e23c8a5b13be064a300c601093d14ae1258159036e2684295859d0c511cf639e853c94c728e45048716949707441228a4a900706ec0e3880294c306cc10a828690db1064436442f843213e428b442d885a10ba51ec46314790e36067838c9467033451940b784ba02da110c0d1044112ce21e84b294bb074c52e4a13891e284a52cc47d14b10a7e01b829e852f0b2414b4887819a221a445c09113a51ace065888a825f04bc35941c588e60712084c139021127f616b89fc93a3053c4e841ef829a07ba450c2d71141101e0a484069487118452149f1811a27c24a1c25b1285180e0638602800700ec0014a5f85aa0dc245cc4f1117116ce07d85b28b6f00dc2db4a5d82b6098c1194a138a16103a1fac1d907e909061718a1301ba090251ec73d14b1285604183dd05ca183c186845d01be038c14e8a1482cb034c30740b789e2045c2fb8a5d02ca058401381d9016e) (ReplayFast.packedGroup 6 0x14443f0847d016618cc31885e30b96290420883f71356044414e83ab03f226a419884d70672177c1b087e3119d038e26e842f05e6097413184f90a6a0eec33487dd0cca0f6414587e101bf037c50789ef078a1f7c15887d681bf199c33582e50a62074c31986310bbe0cc44d48333086e038c06f81570f8a279c2564117807e10bc3ec8081807e0ef40408165051a13e40c7811702be22e41a389c905220bbc199815702ba29140e387fc82bf045c12e824702be00fa08bc18f0102059412e8247007e0a3427c808314d200e40de8117016e10141dd8704837b0b9404181bd02ba0d0c19980d3067e084e05c80f4837b29a401c89430a6211dc3f78681153d063e040816504ba091c26e803f051a13e4109818f109e205c1c4804f068e10441c08514831f11dc041818f09e2045c53884050e3602da040c03f077a06f423283d902ca137401f828d09f2074c10e81ab0462283c04086330c6215ac21b4231878a0eec4d2884c8103074c27c803f037a0a3426e8165043a06ac1ec8a0f0c620eec2ef880310aa1b9c37487f7066211cc040421d843a0b944558a6905a60a94148833302ae05744fb83bb1005087623c8083128611941da83d9043a0e5c31984c5075e0b7c1dd830d0ce6218a10ec3b513b6201a0dec03f077a084c01f84f9077606f2109c3b5007d057e1dd88148103057c040418f93b620920b2c25d048e137401f828d04c613e423e80b308c618cc31883b5077a0eec2f185cb02ca2904208847d031e013c0dec3a710a621840ae82e5115629a419982d3067a0a920c7c6a11036205440f86a50a6222ac23c8323142a128422981b313ed059605986310b9617841eb83a8807f098c0b280b30c5e153c4ff803f003610bc3ed403f84c605940e984f9016618c42d5803f0036063c0de84630c66178c23e828d0426034c42f86fd0df620744328477074a114c22d860e8427098c0b281d309f202cc31885ab007e006c0c781bd08c618bc2dc86330bc611f4146823902ae20741d28864831f074c27c826309ba0ee40b284630a1e006c23e828d042608c41d1839f07b2063c01a86fd103a19dc05b88648427074c13184dd07720594231801b016618bc2dc86330bc611f414683430472055c10983a50439084e3f68943103100fe01f803d0425087613180b30c5e16e431885cb0c66131427c81d3068608e422085df066e0cd41d389d90bc2290c1d4821d06e90e9e429894310010e960278a49148906f626e80b30c62172c31984c508fa13e451d89d90bc2290c1d48461012e087410d88750bca0f020c7c0d301ea020c3cd40818326020429882eb09320eb406f89e682cb06f40c78165085e1bf437d87db04ba0ee41238851016e20720dec3b7031f0594146826309f20d041d3885f04ba10bc23782470fb620740e38439009e0fa4319841108361ffc5058a2a82cb0a3413184f903a610bc0b2818f074e28bc3ed886509ba15641dc81c707b2207442889f7037a055c3ff8485072e0d0c3198631074a179a0c7c3b702cb10bc1468341031e0e9c42f86fd0df61f6c42881c708e6250c17289f70ffe114c0b28342831f0a341a0842f04c613e40e9843307b2137c23383a710be1f6c29881c708e610e43198631098a177c19884370ffe057c0c7810507d6105443383df093110e629889ef072e219c3ff83df153510de0ae83af05be0cca219c34110c90e961d285de885f092412e43af890a05742f341e983d216ea193c4e3085d0a2e13180b30c66131431884f903a60f6426f8a3b13b2178452185df012e087410d832705161ad21d4c4df14a50e9e00d8868851b090c12ec4f909ba061e0e98263086e14dc12e828c82ff05fc0c3845c870318444c783bf072e1fe21acc3db144617ca1a1c48513c90d0600d87828423086410842a188de13c4150428d886e1cf212ec61f087e26cc4ee41a58916069200dc3b7003609443d8864f0ca205ba0e2c4730955059e24381668037006c0e2412b81a617c2076c4bb0c2d006e246812b04be14441d3825b04ba09b43c781d30682006c3dc846306860d640278117139222e416b8025067a0a3450984330c5a03b21a1c7b507b210642ad8438803704ac12f83390a1a0f241d787b908c60d0c00d83598eca298c3b9401b8672272445c80170036009417783590c190d0e259853f08fe057423183c906720f6450683a905be034c22185bf0be10d06095826d09f2097c27082e514d2283401c82930f72118c32887650f5a298c1c0877308b202dc3da425d874e096c2468531025609c40af8943037612d41a0888d10ba097431384c5123222241ee847709310d0609584b503a609c40af8341148a1ee4095825f14b20d0c29fc3bf10b5143e23e8a3c8243123c285812086830d043c741e98b4a07a21a0c773048e0d0225ac3bf107d0e9e095825f0f1e0e9c3a944b3877e1fea246c12b04be1e3c0e984b90ea6276c23dc3bf0f3510e61df8856874f074c25c4359859627aa095c3b70f6204ac12880e5047a135c1ac439784ce2a2a1acc0e5152608fa1a3c1bb07d10d0610c826303a613cc52884b308f50cce13181d3074e0eb41e180d30a1e14fa0dcc343016504ae095878f037207161db87b08373152c3c18511038a0e5427084f903a6098c43e8333070206e444688cf08c6177c2ad8625082210644e78a391112)) (q (ReplayFast.packedGroup 6 0x136c27384e507fa1bfa109c05b0022118c23e8033007227d431985e30bfa12820d6c4750c7e004402d81bd0a4a093c231847d04261aec35084ff04ce06b2109c0110936016c0de824f036e094423a8061039600d401c821312260d444aa421380b606f4292824f04a200cc009824b076e1384109424f8cce0eec33741bd806600dc0b1824f14b5016e0de805b077e1bea0dec05b0dd906be13283a280b70eec1de86e68023004427d4017849611ac1ec8107002e266c17a830108c2110a00bc24b08d617a42f785f50b3a0be40be4011837a11ac0d78475007214f400884ad002e09cc35087070d16199c12584f3090a1cf413386ba802f06bc23a868b0a7a06bc3338011035e1bfc0d7801704961a8200bc159090a06f40d788c7074e189c262801705ee266c3504017918e187c4c789f50c4e166c0de815908d605f4083869a802306bc29e81bd05e6004429284750d16199c37f84690da5004602d80130022005c150453d806600dc12d84048a7713f41e2853a837b06bc0de84fb835e1c0a1d1c15d074506b627481ac837b00cc01c81bd0dcd13c626e84e90d6112b627486a0835f06bc27884ac822f11bc08b44f1806600e425ac3bf09e112b636581af835e0eec391437d807209cc00c847108e609e405989b3077e12b429e8aa50de109e601a8037048613ec13c4345806e00e423783f9022e10442f9873a835f11d427f81af06fa1a5c01f868708ea1a5c2738033006e00e403085fb0cb61494115867f1342092c10c8625068a262208bc0370072045a1bec475003211c41df8688835f06bc1df837d096a14f600c84710dbe1a7a25ac3bb08250df64fa862f0a9e0efc27f803900c2077c4d084b504560df43798a690cf512d64fa862f0a9e0efc4d08019095b11c4239866286fb18c42e584e7006a00e410c851906fa245a0d7c475006600dc25684b5035e0edc34786a70e3a27d401f862f0daa153c2fd89a10cd906be00c8471035d14d601c82730e2a1cb2296c25514f1149607685ec895b1b7c256846d0a4a00fc1db871c8a4b13fc27384750a4a090c126868704ce2a3a292c0ed006a00dc4d683b70da912b60768035006600dc256803f0a4a26b433084050dc1149612b824d0cc112b601980370f8219ec12b840488eb12b423a8711076e192225ac3b70e3112b61dd864888eb2814256863d0c8e12d432484e70c86061e27f818687fb00dc01c847507f913c60de86b889df19e438a8674869f0efc36843458b4a08640e7834503d60d3c45a44e181ca1a9a05fc03d017d137e20b872c896b12d44dc870b07761ca2256c25b095912d632484b38cb2006c32144af88ca11b433844ad837629e201dc02b00761492255c1091402221a24cc455088e0c3224bc9a503550f8630588ee857b0af4102438f8f760d0440e4371918a297c46283e106e2111c22684a90a5a234446688d507ae0e3a1b8c3711189037e06380de88d311a4124859e80fb159403e437185a60dc21f0c3dd07c223f21bbc4c709a60114024837687df115422383ee871f0e3c3dd43ef81de0c340d5438f87ba0f7c1f7422188aa111c110438b87160cfc1c7442d888e10b2246c2490ead121e13882868803235445484011191119e4088247105511862ce817c831f063c5548a4a8867055421944598d26092c124881288af05240934441898e12fc294443f83ca28ca21cc3e307c210e221ec8a5116e079444d443983f205da21bc14b023510be21787ba88670b6c1d2442f868221aa20dc2d900cd104e1a087ba87ef0d0437d43eb86721cfa1bdc50d06720dea1f4c03711450dee022804906f50f0606589f88773028406043af809217520d0c48303410ea6124815b04ca0e8e24283a285e303b4298845505e229fa173c0ed0a620ce41e4850d05ce2a521d3c3d908ca27a446342378aa208da1d2c3df07ba10c21d1c62b074612c44f143a38a7a12bc315439f84c629620d0c26101c6048c2ed81a0872f292c2df88d28713118c53141e983a21c5c12384e903d10e060aa822a86eb053c08d429d853a0c32199c1cd06e90b7e00d878081db0ccc16f80ec86eb057451b40ed86ea03b43cf4375876a1e82129c479150103b60768252868f03944d8425384a60d1c3d5433585ca0cd21b0c03f0efd0d0e1a1884282f705f4049817a868f0b7c199433f87120d02129c33304a60d0419f4343807e20ba19fc7a104a70cfc1dd86490c961e241da82530f3d0cfe199803f067b0eec3bf433389de0ccc3d441878492061a19bc32d05c20cd6238830486670eec27787ba866311f42a0431987761ea2184c4ff030d0b7e1dd83408563125c2a2428d90de21dc20a8872851721b4209425d86320b3c15941a385b623b2080c1450202068c09242398a420d7426c423192c224541a7895a84430cb4182421d828208820cec08f033907be12b8346837b11c4184418f88d226420b5c0ff03dd057e112815e82cb11a44c881070b4d057e0a780da82af142c30b411788360fe2088c06d13f1006e1dd801a81c7074c37540df813626da059c15d04650206170830c807f00fc217808101660ef41dd87d48167020412e8247085e137401f826309f2074c08b85350776038c3e484f10166037c335847514e20b9422083db087a181c19987df01a6132420d816b0ca6115a059c66b08ea13c453883dd0a62) (ReplayFast.packedGroup 6 0x2be1e4837a802303b44e2400b800e0b740a98066800b026c057400185fa00142b1807f0002002c00841918a9e16e40e88a39087608ca0c7c6510776192a0bec3b507761be20bdc3510136031c516416586e20a4c11040f981f212aa0acc0ed040104861b180c4822f045c19f87bb06fe1eba08bc7a10f3a0e143d44107818203141b785c281c7001c1144087800e068a031c5710ba2021c00582a880c30a2415b829880b70a241a888b280730b541cd83930a421474291856900e607d419d8902806f0e6c1c9851d0ad20d6c03940358b9616ac27c8219064e083c208812080671ef43c182630f1d006619f841306fe212200ac0cb0179004e00385670bf2149a008c03105fa0afc35a40078026001c0838011049212cc333828500b500460098011118e187c4d9810708ea0a841dd86bb01c61a2a009c1170da60eec36b4007800e00d401b86ae8023045c00880070db203b41fe893e8023001c0088475006a00cc00a8037007201840318159003222e439b825700b6049436280db080a06cc1308215044e10d4397840d08fe004c396401982b2001c01b803902f60594514867104921b1407185bd0b7e178c31486850e620064397847f036e05f20b2c1650ce2197c0c7867b0036199a0c7c0070cbe074c01b803901da0fec208811708ea09e420e819082cb05ec00386df02c905f600384cf0996089c076849f0822149a0b2c24902b211d400a8061024a05f42ff818f0342098407185bf0c5214dc26e81650e610686362846f0d95063e00380ed00220184031849b08fe06dc24f820308221cdc398840d042505f62dc854f01c614dc26e86cc82f7001c01b803908be28a42574165806e00e400380ed07f61044514846f0962137405987c10b7a107450586cb0be61ce208bc525000d041e36f80078c82001c00881070e82045c37289ff002211d40838699022e1b94320861f1366186c38b41178022001c08387410c82045c39481650cfa06f41de86f482cb004423184750d3211fc4d0852b0c4e1cd42f184a1093e0c9420881ad0de9045e00884750d3206cc0db852d0cf9041e23a863f022e059408381b3036e14b431e4165822e190423a863f08c6190c323826114c5057612f8016822f001c32b4107800e195c3208107022e0564231825f14c6141413586170dae0ed436a415988ea18fa08bc463020e190423a811702b21a0c00d868a82b3118c12f84e914c611fc23a801500c209ac09286b7043213e428b86010f221044206411784be11d434b8a6304d61b8a083c1170a0a152c08382a0822f2a443278107876a193200bc5050a89004e28185ac800f001c00c84730c82004c23a8251002e196c32f86090cce19840e7837c802f018423a8015024a1c5400c847308e200e413981070da61a2c38086ff0dce093c00b4107820e160412f801908e211d41a783bf03a20df43444107802211d434c86cf0dca073c30d837c800f004c12880070c82004c1218011006e00e4030822b020e056436286cd0d9e1adc237811707f218840e886bb0d8e104435e83db0ab505660e78165043213e4031815907360cfc4b64107820e05740b2c4750d2e1b8c39880e3099a0d120aec1cf043213e400d815988ea00dc01c86ff0da61a2c237811707f2098438084111325041e35f83b70d75001e0198039000e12d435d40078c8213ac1f280130486004423a801500c2018c0e78125000e1a6434b84890432041c0b281590cb5041e00884750d32104420a840d0d29001e030822b0c82073c27583e50026090c00881b90e8618ec37184650342057407182610cf616f42dd89b3031e041c262859b0b4a232c1f681ed03d205f40bd82c3019a085c003844e837300440dc86e508ca186c53141b9843200dc0d087cb08ca11d43048a630cc1068624483e508ea0054030806302b311cc4eb81c70aae10c4285840f0622150a009c0130c8200642228033006e10140ac801104f2092c3308a570cf9056600c8471007209cc0198037080a11d400a8061024a1c540d086830cbe1b1435c86c702b2005e24180168343073c0308475002a049438a8019088a00e41398033006e101424d8011034219f432d84ef0ce2295c091819112720f9c4a641a180c211d400a81250032111401c8273002200cc01b806303721cdc29a869114ae048c36c88dd127205d40d041b9806e1bda009c033006e101423a8013002a01840dc86b10cf6092c278812504561b340e781cd0e62041c0608858839b11d434b8035006e00e4237811707f21c1c39d84110a06048c1ac894d0692243a0dcc64100c208ac0dc80610456018c1cd896704321aec19f8976837307340dc42f592ae237c0bc893c85430fdc39241a182ba0682109c21309bd093e23a815d02b6196a0c7c7310dc6063c33d42138832105439c4203806e00e453883fb08be29b20e6c035006e07840f1890c837300d401b894103ce246a0dac1d113c106b601b803914f5016e12d8a788023016c1278011035a06e40e681b5036e084c35b41cd837206b402d824f08ea1a1c0c386828373016c23a803903721a2c32d83b714d21a3a0dcc1ad00b60044231803700720a8435b86bb0cbe09940d78a6308f2090c34d8a2901da080c36f86c5039a06e436642a180b6093c008847d006600dc1338213147a06cc121818d0cc200fc13c867a849f)))) (q (q (q (ReplayFast.packedGroup 6 0xbba0b5c00702d505fe003817e80e3001c0384107800e041a01bc007006d073600381cc8517001c4e6424d800e2992039c00700e508a600385c28363001c26c417d85be1eca059c2890555020612681ac80bf0d843c44049890a02ca023c5310451004e22f840e802304e41a440078026001c02f839b008e001e1bd800700261b22003c011000e0dc4149833703550046040801107ea0122040c00706e20a4c1f7401187ea001c0098371052613541ee83e30356108c182849906ea10cc07980110c720e3c02ec3b51035012604088d4808f0ddc009805d0092011c02283df11a2227420083d9119105de16c82028103004c1ee83df0516004c1ee83df0519004e009837105260a5424c80e902ee05f2009c1b1084a0dec16c8067088e0dc414984c7097e004c293842d029e020407783ec884b11040d8c1b106f50fd62128370852b0dc41ee846b05290fb61b8889b06a2144426384d309aa12fc1fa889b116e10f41f641b18362038a212c34b06a222621d2c36d0189017602f805d07491066209820908850726229844b0392109425482d315450fde4a8841912590af64bb83d712e907d628683f703e904d609a82bc888708344a543d587aa25820c5c02d0335060e0c1818b08b90d661c283588167099422180b28937138c1ac449585262862248c4dd0a2900d60e780348913174c24e4483892229ca23dc97712560d544bc44778982132429344758f1a091c3b842f5827a023c17a4473908a0e144204445888a1d9a212c427084a019a235c3bb077a1ba2234c51f0a361362230c4a308c107a610481e884031e3c3de875304021d9208fc185023d106e0a981fd0836072a230c4a5038e01c2031c35700c50dbe3b4836f0f2906d612381b484f3068c52384d704f20eb222fc3bb077a1e5a22dc45b0eda092c3a5445b848e09243a34423884606aa22ac13f040911363e1878700361eaa224c47313e511163b0801b0eb501de245832d00ee00a2211c3710526020c24c423788da056c11b431d85aa108a14ac6fd0e420a54377407780ee0c72221c5bf0c6910fe059823302b61d1221dc209123510e6286854684cf0a64133875c88630a2415b82aa885f180c05e809f1211018e30180630b0d0dee1b88293060a0dea215c1ff0d590dee00381aa80030254000429984c20dea02dc2b700b502be057829880270b64009422988ee08a2120c45b04810ede4d2823984721ec41db87a084730eec1da879e82ab019c11c815487c313b4215852682fb05f437e83b70e2506f63dd81bd085d0e664ac89270412254a176c09507c1047e0a5811b023d0b8601182a4856701e4351425d8122025c479401f85c215242188543092a0e64159808b003e0bb412e4435812602544af42f194ea225c178443185c2188a211c2d9060d0fc64ac892712920fc448a440f88f61e82170c2e1072b0b641c942e1872a26e4211840f00de0b840d288fb04e629dc18e4423881e23ec183441d818e0334494441b85c228820c9c47903251066106820b12d1104e4968925040e24a2208c2270345029629380a500e5103e1e581aa881b24541a8895a82b315b447941039382040c0ac4305888e1154182411b8342046c06d432f8472068218fc4f709f213d4419431b82a60cba174c2e114cd062622488da830306240c042458eee1e4c122875485670c6c1678495063e0c6c17482b2801b04e40f2800c880b078c00643fd808e051403343f9819a033c4b643f7889a15121fac8b1115e13621f8c20d0e110cbe02180668103020419743ed827a0036066800d04450f9e04f84bc857b010415e43db819a28c405a43d986ae1c3a17cc22505f10c9e17d888e857f0afc1448326875f222c2b981b283e703b40f984d88757289c0304125828a04921d4c77d04ce1d7a17ac0cd089d05d60ba82ff05f6239a0bac987060223a2000c2bf000101e617a807902e90e9e169832e869f0ecc034420188da0ea20b5c2d50a3a14840b5834f09b107ee14488b283e300b431b417f81f607ec02382d707e216dc0bf820103e1040e0818128802f125400b43a387e229321bfc0470292019a1bec76b04ce1d621bdc2630ed10dbe13282610f0d0696032839282cb05940d2430989d2091c184411b83ae046a177c33903e909e61778278846b08d41cf4359843213e428c4155829e05540ac434f85220a92053c3ad014e02e20a8c151029a06321a4c09d087d0d160d181d702490d0e04d87328683032c15d835707150cee04a88ee8323091c0c8432791e20bf42e0432587ba13b426c42f9850e052c0d142f78a0e1074178c4ed0a4d0b9e20987a080e301c404242e38106065436e42c38a0a14a2027c423009d0aa61e183ea81ab027c06a42a1841626f2097c12f03ce16542bd8004800f001c21c4299800e0b9a13cc00705e109ce00383ae849f001c4d34243800e0eaa120c007048102de00380b68473001c1fa4229800e2852110c0070e3d05be003816e83f3001c0fc4217800e159a109c0070d51070e00381c28407001c2fc41c9800e0722100c00705c507fe00389ca83fb001c4e34027800e009a033c00700cd05d64718175128907d62978a9683db001c20d41e9819202ea0e6c509047106f61a083428073297c01c4005818e00120dcc09d0e6506ce15b88fe835b03b446b41a381da07f20d0c0ed03fd) (ReplayFast.packedGroup 6 0x2ca003c0e70002258419183d704a9000602289271162000400f8957000e0b644e181ff00ba25241068043122a03bc073803911be24c44ad806b045e0c0406a85910b2616142b280bb00a201fa021c001003e001c4e18045124e0b640ff8949041a255c3228060803f0a04000400792ae00040038045124e017400f88df01d203bc4988915138609ec11780c700860d4c03280b107e215d40ff858d05aa0b3c06c895b12ba0ecc0bd406591f61032021c0c7085e165c2c183b10529007e4af82ff003e0564003895f07a6258c1af895d06a60bfc02e8001008a249c45889a500860ec42cb858f0109010e000827b12be0bfc03d81810f3224c418e830b085601d200fc95f05fe01744ab800707a6258c022892702b2010c18b895d003e0f3c1ce81811262039c48a806102f60b544ad400192a600040328957008a249c043891503c6287c06f408780ba254c0008045124e032400380ef01ce237c498806b010e0e841d9896307260d4c05e858304fe0d3c03f88f3062a10d2043c0ef11be039c498806b0002011449380c9143e27e2000c045124e032400382d905aa0b74167805d12be256c4b2895d05f605040bd891501de039c46f8931010e0002032c045124e09dc032839901e20b5448a840d0e11021e1d8818080cb254c032804504ee0e64322806680cb0114032812d04ee01744df8086800f0114003828104ee0e643c140078ca203744af800705b2019c0758953029a054403c875281d7194406e895f000e237c16c895700c22454073893100d6011449380c907260d4c07089f880c3019c0968045124e031c1cd851101c6254c0f181970685001e16c806701de001c206839b00c2038c4a940dd8ca2011449380dd12a603ac4ab80f301de24540f182a10ee6252406d815f034227040a185b3099609cc20540f392ae0c8c46f82ff0f360c2c0c98753049609243b9878f035a039c2a640eb8646017407580f31262237c0c080e1873a08e206ec2810646194406e879b05f6256c16a80e3073503764ab88b101ba0384183803901e90386041875304f6092c124877304d21e3a06ec9570ca222c4074831d060e0c2c0c9875304920e6c03c824b0f1e148c0b5877301ba038412740b3924e0c441ab895c815b23cc18889d304ba257a043c927019208544ac83990b1207a2003c36b0916001a042c95b00722452030c215025a0194022892701de2454079895703c610141ed8511041625240a4839b0b3101760228927013e026c1208930808b02a40fa895f0772245402280cf019a25844a982d9010901161dc8915126202740fa895f008a01744a9808712ca021416c8060810b24c41408957138608bc13d83b9122a01140338225029a030449e80ab03ce08f43b6406192c20b2448a82d3059a256c118895d016215d42bd85cd0b9201840628353071a1054059405d87722454498809d03ea257c10a805d056a0b6416d82d312c208c42cc838d06a6031202ec931045615d42e6804500ce042c4ad805d034a0d4c1b281b312b90176085895b008a019c498822b0afe175c2be85b5042a0ee448a809d12c208c4160810f01820314011801d015a0d4c1c5838d0b3208640a7837f02aa24f44a480f9040e05c44ac827700f202144d4805c8217042c062410f8022087449e814f12c9042e14e893106a6258402281f512be019c115857b0b2a08541dc8915013a0a8c087834d071a16640a7837f127a25240f2810b07ca0b8406042a392c2258c15183d105cd0a8e284852902e60dca14ec04500ce0edc0d2422b8772245404e81f512be02c420685c705a608ac4b041f5877224540548931013a07d41408953019a03cc46f82ff0676158c2bc80b10b8e10344b082d504570edc1c941f583ea0ee448a827b12a6255c054893103720314115836312c215fc2eb836d12ba0aec1a980cd07ae0e2a115c963008a0ee40fa891504f6254c4ab80c10046007419781e307a61dca0fac28712b2255c05489311162030406280ab015a08f411581b103ea041c1b3803307aa258a115c0c10042256411783b9122a03b4115893d03ce1db2115c0ed029a0b44276822a852b157406c428b85b60dfa12ac95f058a24c407788df086a01ac17f83288483039c48a41c5943a24120c0c43500d60bfc25b807e82cf0e8403583c082c7249c1aa830482c30d343d0412f862a23ca087c2bb00e30c444ae400786060b4c36d830305a60a9c458830305a601c414a8161030224f40038957049a07140b88167084e115c4a4898b008a249c09780ef122901c6038846f0545009e145845104aa009c0b185f7021e009436e808306560a94174402784aa020c23c837502c6277c120837701c20a7401343778cba09f44d7437583ba03742aa437188fe105c244840286c3270407d865514f9057e16e815f00cd0916122801b04321dba1a2c2e508b50cd61dd87a2865b1efc00d87a4845308a406042e5828a0d120b2c351016101de196847105ca10840b28077066a0f1c30e4257803e26620dec25f002d043612b81d7021a10440de434587e60d121a4c46d0a6d0cde11c89a900250c16065809b0c060d3450b42ef80361daa0bec17d0f3d084627c8210830727b44144007800e060a16fc00708d107ce00381f28557001c2304077800e01da14ac0070891029600380a48303001c0c0428d800e)) (q (ReplayFast.packedGroup 6 0xeb407681f3014a002c0c68079146901ce16a8a7505e213b41f080bf120501c6020800300e225e44bb83531256039c0b3893480e303bc471897706a6011c15e8059000624ac065809f002a160c13f831511ee0d3c088405981ce24d2029c2c1056e25dc1af897280870c444b9400d92ee000c495835306ae00344b9402f869a2472006c61d02e627f411d84828007010c062800d00060ee4017404b862625ca017c91d126a25dc0178978808700344bb800312f2039c48e83d102c1010607788e2805f034c4cb83a1069a1e7a006c8bd018a0d4c1b2836706ba25cc0608023013202ac0508043123a25c40068967019a05942ba85cd0365003645e80c5018202ac00682d9039a0e6a006c003018a0d944b98975057202a4020835d06ce0d4c45e80c10772008c055891d005a00bc13e8001012e010c4b881b30b8a09ec4b3800d019a0162021c2d514ea0c941cd402f92f225d44b78439047a0f4c01940038242000a006c967026604f40a0813901fa253c4ab897b128a028c4b840038006003408e88e2801b000c017800d12e500be18b88f7005702440a4400d805e25c403889670152000c0778935123a02744bb834d0056255c0688043064e0f944ba811f01aa251454c800c805f01c44b380a9000603bc49a891d013a25dc1a6802b12ae171c2bf85d7117a00bc4ba82bd01220a5c47b897b05ae0c6a017c30305560e9a015c91d0096014c17a809701f5000e4bb802b11c603bc48e834d015224d448e809d00e2259c068800312e6010415d844f027a04e407e8957128a25c408f83e50085000e0548935013a01c44b380d1062e0534001844f025a05040fe897a805701c44b3897701a202a449a807312e60db40a680c30812026448e831112ea00ac0a182fd12e200bc07e844e805700ac4b3897701a22a24017831701fa0b2c47b855305e61812039c0a9126a00ac038896712ee034402082bb00e608142bd83b90b8e2472039c0a9126a01ac0388967027a05041dc80fd12ae25ec0aa80d512e901c645e8071129e09ec039896e80e3041c07684c309760da40a380c1074a01c4010890080e701cc47b80a9126a01b40478003117a041c07684c306d2067c0ae80890ade04841dc807112ee24744bd80cf0592062a047c08f02b105760988159850a255a039c0c506c625dc1b6897305760d4c0548935117a041c25d836902a61aac48e80a100e505564b88a89057d054e18a82bc82a30c5c47b40fd92ce04e407e8944829b0b140a4c31112e9041618a897881fb259c45e8133027a05044a7895701fa25ea017c04100060c5c4b9401f819200f409c802f020a039c077893511c6027c08e801f0aa6253c13f83fd0565047604a808d01f725d418a88f681e30d4c4bc80e7126a03bc04f899711c60e840d5806b01ae27e417985ce8147028c078828512cd028e00589770296028405183e901aa24ac49a8a5512e625d40d38357075e23da078c00b12ee034410a82c10132007401180fb0526052c48e80f11512076c08e818507ca238c18087e70535050e1768a1a825f052c03340fd912e008c0bf407d8d660c8403e40e3932a0e4a03ec3570861015607d8406804b054c05f400985aa002c4e883a3029e009407e80e303262282002c03d027207940f8800500aa15ec004807c821f1fd41dd87f2821b0f2c3114027831e009a085c18f02ed03e60c781c881e7063c13c40f1831e0cba075c18f03d9038e0c788928017063c00540dd831e088206cc18f03f103560c78216817f063c4c540b7831e084a059c18f038502b60c7820280cf063c0334087831e038a042c33d008d01fe4a7820b12cd007e064801e80f706dc000407784b62632038c2df0701006600c847280cb28e42d0849a80c309243e3405d8f760eec410404984520d9c062404780ba1e3c3d082e709ce011c4dc80490ea60924030823900261ee429880768093011c4a18012808f019402387b700921d9402e878f00f601c43b9407b80920b9c28280ed1332089c29382dd0d1a0e4a038c7a103a21c5c2dd868d0a021eb2032c2e7037a0122023c04905ce123c0ae80130092123c3b282e7008e1dcc11c8a9d04ad011e3d0805d0f1e19440e88a630972119411c8753008e1ed2024c05d0f1e1d943d087bd00ca1dcc0e88247077e1e6c0da84fd0f5a0124154823880cb0b9c11382590f7a1d9402e8201021a01943dc81c7090d019602e878f04ca01943da82e701da1e84273865100e21edc28382650472004c2988a691156090c16983c3054a0cc4148862f066e06c42dc833280e327bc11c80130c6629a4262849480cb194405b801280c31e0c019850f0f790176328825102de08e2022c1d90341010e1d580b0803f04cc10580be800f068426582e50926040a000c045124e00044b080cb00ba001c48a804312c601841ab895d069a019449880e9062e237c00f88f3038a257a032c045124e00044b080cb00ba001c48a834d016215d4268806106ae25740218963062e02b2030c007122a00044b08045060a249a021c007122a00044b0804502c5001e0008961008a249c07780e711be24c4035800712c60d541d083c0800f001c4af80ef11be039c498806b00ba00044b08045124e007c1e080150b0609fc021834f025d010e003895f008a249c02e800112c2007c00a858b0bae0d04038401f808a) (ReplayFast.packedGroup 6 0x116201cc1e3019a254400a8133024602a40628937037215f42da8223007e060a00eca111376254409187748033001c141828504fa00ca006c007005a0a0c142827d0032003400e803385ca007c00a401d83c61d6200cc007050a09f44b4400785060a1413e8007003200cc00180390152030400e80ab011608f44a5893311ea08bc0cf810e807309f41428283000e006401980388063141401882c28073110c4944033824a26ec0b68a1104ce0dba00cc283000606ec141828504fa00640d081ad09960ac401d8033006f0eec3c440198376001c01682850032079c4a0802f0232252c010820d018224a2018c00b0a4d00660dd8283050a09f400c8539006e1d1c0b689fb023203a44a0817911c1006614181bb0ef209bc22d4007805a0a0c142827d041200c40dd800d03c600e4003808102da27ec08c80e90e8e248c0bc88d8800f0a141418031001a06ec00389b90b46132c0d08244800f0a141418031005a00340f18039037606fc1048033006e068406d811b01fe00ec00384cb037e0a1413e8413035204a417b804d003224ba003c0310376003401681e3006e06fc14282830236036c0d080ff0072082413e8413025202dc156841f000d00ee131848c807302a4062801f13f61a7401bc76d04c61de2018c02d0062078c0064031840e0824141828504fa00c4040816d06fa04943bc899d01522492018c283050a09f401b8261053228443ac89bb006100de141828504fa1db41728031803e104a016c02d00620a14103891a805b244413e891f005a0a0c142801f005e0a0c001802d0152242c1178285123609f4080823f01b624340f0876c806309f448f402f87e606ec0ed402d84fa247c48382850875005600a892c805725a44c185131309008e11e81dd0181007e1dc8045018100561058950801f10a4240400d8506000a004c083031a0b8c12982d30165000e0048977000624ac006847b06ae25cc0a8800912ee000c495800d06ae25cc23d802b001d00360048977000624ac00683051239003e004800f057a005447b800912ee000c495800d123a007c011806312e5008e007800912ee0c44029401f801e00244bb800d123a000c4958383070e165a00ac00912ee003c029800f0012054a007c00912ee003448e800f069a000c495800d0b2e2472007c00912ee000c495800d123a026c01e847b06ae25cc0078015112a052200ac0031256003448e809b018e003c058857f0bae00244bb835712e6015c1c887090436259c1428001026204fc09b894f12f601544a2400f801225dc006802e8013003c4bc8009002a25d41e987a0801f002400a8975000624ac006891d0136031c007801f00ea03a447b81c511c5007e0078009002a25d4001892b001a247404d80c7016215d4268893501ea01bc44588f6801f0664004801512ea000c495800d123a026c063803d016215d42bd84d10b92003c07488e3012a27c447b831712e60ae40fd844f12e204b416a8066801f000c495800d123a026c0638009016215ec2e4857509a2165c1a98199002a25d449a800f11ee0c5c4b982b903f623ec4b8400f812221c2004c00d123a002416a800e801300544ba80031256003448e809b018e0e4c1cd8353017a161c00f800901bd007e001892b001a2474063802d007a02b4291800112f6025c16384548013077c001892b001a2474063802d007a259c3e9812f0002025c09e82050bba0b1c4b8800912f5005616c839b010e259c16c8067002a000c495800d123a026c1cd8511003e253c150820b0fa623ac0a7897a803f0dfc23b8336802b03a4471839506a6000c495800d123a026c063849705e602f42c1827f00d223dc18a83eb0471003e1a88970801b0164001892b013e003c006802312e100360068975003e000c49588fb12ee0054359804308f5008e07788e300d6003c001892b013e00344ba801f0062157c2c680d7074225e4011800d12ea000c49586b3008500c6180800d12ea000c49581f700d2014404988f70176255c01889770d66012a018c00d12ea000c49582d902160ff403f400f801a25d400f800f00470e544bb400f8b06157400788f7000624ac04f800d12ea03bc471806b01ae0e84082400f801e0234020400f80da000c49580cb0b0e15c42c1809f001a25d401e88710332008c4ab80d512f604ec4a2814b00ce0b4c166897112e600c4144807d026a003c1ff894f01ee049a011c0031256032c2b8800d12ea06744a7828b12f60b2409f803b0081003600680031256039c49a809f0646007c07788fb11c625c4183817500d623c42af858d008e035c1d88796801b03bc4bb82c511c6025417f8323057a039c49a88ef0ac61584001892b12ee032c3d082e707160d2c0068970803f039c0118971003e25dc1608003125624d401c897900e200dc1f34071803e25dc01c805387a225e201cc003125624d404f801f004625c41a980ef11c601ac4bb8003125600542c1827f023a07da01bc01f12ee008c1a58970803f008c4b8801f059e25cc14482d912ea0ad4073893506a603bc471806b061e23c200fc0e7126a008c4b8803106a6000c495803d117a03bc4718301007225e401b8053023a259c00f88ef019225142b1819b025e04f4000403980d6027c1d08890804722f403882d501ce000c4958a850072038c07880ef06b601cc011828f0172))) (q (q (ReplayFast.packedGroup 5 0x93400ec01d0f4d001e12c8006805f00bc1358920807b011c01dc3bb0f5500e61248236800f089c00340338496000a000c275000100c61e58a06805f132c1358251047a039411c402d882e118c2018371141618641eb849080571e243bf876f06121eaa014c26d0889009e1968784804b048c3c8402384c629744cf837880430174177876e803f113411c80dd0032017c00ec3bb008d006618c87ba801311e4041825b01ea0014004807703120c341698067022604544424011832216a4108400d80260014014400b84c608d2003c287000b002c00680070506000c002801d00220d1c1da80188023004412582470f9900763e8824b101d0066406824b0f9d00361418003000a002c0068007050609f445384cb1241002e0028007050a03b4018833d05cd001e1418003000a09f4003800b0ed6092c3a48a03002b009c0d54007800e0a0c0018005050a09f400a801903761dec12487488033077c00182e500320dbc3bd82650eb500664b4892d12a20324099821f0b5e16c425385770686247c07389d5126d00561418003000a0036006876a80230184405400d848e1dea005c0ed05060a1413e816d02d2227c29981d505f2068c0e580f9086d001e1418285003e001c141800c800f011c05482830006002c002828504fa06ec1dc801f08ce03d40c28083000e0ef41d4400f87761dba006c00308b6002e141827d0019001e48f8969128e004449b4005800a0a0c142827d01ce0ee4005816d13f60494003400b84fa0a1400283b9000e0a0c00180e7001e002c0dd81a708b60ff411c801301e60a7c195841a80170a0c001827d050a00141dc8007001e051407780e705ca072c1f9800a801f0a0c14281c703820d12005c1950012029c0d5400788320fda002c02d05060a1413e8007001602040b6800d000625a420e892d07ee040409281a7005e08fc47c894701d22394537808d0009003605480228017002c00680b7037e001c0168283050a09f40018969019a078c00c800f00ba007c49680150686040c2be841f0b6a26140a08222801f25a4461842909da003c02482d504e600541b083fa80330a141418003001a06fc0dd811b08b5002e00680b7037e001c0168283050a09f4005802b05aa09cc075800312d226044be897f019a078c1a88018801700340df8007005a0a0c142827d0016035401281fd000625a41fc8983130225f44bf81e3067e006605a857b0b92016a006c007050a09f44b482830006001c0168283050a09f4006803303c61db2006c02d03c60334006800704fa006400e803907e604944a3802101ee04e4060892d068615ec2be85950b6a04241118171007e) (ReplayFast.packedGroup 4 0x1e2c4d085a106b1004e26e81910c260d641cb874e802308640e784dd002610fc0c880110b76184c2d2849b06b20c140f540138432073c27c802f021e1d2c4d086250b5600d4012820e801f00bc22d827700050026003800b005e0024010825b008e000c12380368013011c0048007001600bc12d8003076a11d2003c00d010a004c0038019002a0c7c0078047077608e43d2802d0052152a00ac23902ae003a009c00f000e011c070801302fa143407680af051a0f2400a81d7055e0362009c019079a021427c8027005a00a2007c01f000f001c1db82570079002e023800700750026003810d0079001e02383bb0efe00ac0058249000e1d341cf862f0b72004c4a1800902561d82005c239001e0ce4003802b0efe002c0698336801f011c015800708c606bc23e800f00461e7429d84e50ec207bc19a4023808e00ac011877e800f011c19e83b7000e00ac023803f001e008c0218318804700cc273879d0e9a0f141248022800f00ac02380070066139427387a28067061c1dd874c800f00ac023803f045a08e4298800f0a720bac0208271000e0c62015c23901ba00dc023400f801e011c1dd85390055005619c89ea801f005406e800f008e0ed412880330ea1005606e8014803b0ed43b8400f801e011a006c00d0039010e027801c8083)) (q (ReplayFast.packedGroup 3 0x1e4c3aa81d10072034c01883b50f65000e000802f04be09b400187450e960e24006400384da001412f802f1342187c4d98a4b001a01ec0874001805e116c02e8747001a26e400b8759000606dc000400f801600bc003800908b6011c26e800f0ed61db43a381d30692056c01c861f01a626cc119825f00620072007c4dd008e0024005802f000e003c008877b0e92074401c80d3076a00c43c04011800e002c0048047001e00bc22d801500220f340094011802209843a2846d00ca0e141e68762802b002400d801513421d3200ac00b0d3a144431285cb022e126a009c4dd0029004626e802f00221a7400980158e96) (ReplayFast.packedGroup 0 0x47000e002c004800f000213a40178003002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16048 : (runProg 6 (evenMask 217) (s16048,get4 s16048 0) p16048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  intro h15 h46 h62 h64 h78 h80 h91 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u96 (R u80 (R u78 Z787 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 Z796 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z798 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z800 78) 80) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have good : Claims4 f s16048 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5271 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1338,Z2623,Z3828⟩,⟨⟨(R u78 Z262 78),(R Z5819 u112 112),(R u78 Z262 78),(R u78 Z262 78)⟩,(R u96 (R u80 Z1644 80) 96),(R u53 Z2817 53),Z4192⟩,⟨⟨(R u65 Z849 65),(R (R Z7030 u64 64) u128 128),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u46 Z1942 46),(R u57 Z3013 57),(R Z4570 u106 106)⟩,⟨⟨Z1108,(R (R Z7786 u64 64) u128 128),Z1108,Z1108⟩,Z2245,Z3422,(R (R (R Z4958 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5379 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1419 u32 32),Z2697,Z3874⟩,⟨⟨(R u65 Z415 65),Z6358,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1760 u106 106),(R Z2883 u64 64),(R Z4274 u106 106)⟩,⟨⟨Z917,Z7205,Z917,Z917⟩,(R u103 Z2028 103),Z3094,(R Z4652 u112 112)⟩,⟨Z1151,(R u46 Z2299 46),Z3550,(R (R (R (R Z5014 u15 15) u79 79) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5542 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1498,(R u53 Z2732 53),(R (R Z4058 u15 15) u79 79)⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R (R Z6598 u64 64) u128 128),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,(R u4 Z1833 4),(R u121 Z2933 121),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u4 Z990 4),(R (R Z7521 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u46 Z2137 46),(R (R Z3235 u61 61) u64 64),Z4718⟩,⟨(R u96 Z1217 96),(R u46 (R Z2370 u14 14) 46),Z3613,(R (R Z5051 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5762 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1564,(R u53 Z2754 53),Z4134⟩,⟨⟨(R u78 Z633 78),(R (R Z6838 u64 64) u128 128),(R u78 Z633 78),(R u78 Z633 78)⟩,(R u117 (R u103 Z1900 103) 117),(R u57 Z2949 57),Z4406⟩,⟨⟨(R u117 Z1056 117),(R (R Z7681 u64 64) u128 128),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2221,Z3373,(R (R (R Z4927 u15 15) u79 79) u106 106)⟩,⟨Z1299,(R u121 (R u117 Z2550 117) 121),Z3729,(R Z5153 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5297 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1347,Z2659,Z3835⟩,⟨⟨(R Z304 u39 39),(R Z5842 u112 112),(R Z304 u39 39),(R Z304 u39 39)⟩,(R u1 Z1663 1),(R u117 Z2834 117),Z4206⟩,⟨⟨Z885,Z7056,Z885,Z885⟩,Z1973,(R u121 Z3028 121),(R Z4579 u106 106)⟩,⟨Z1121,Z2254,Z3428,(R (R (R Z4969 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨Z35,Z5411,Z35,Z35⟩,(R u96 Z1438 96),Z2706,Z3879⟩,⟨⟨(R u65 Z424 65),(R (R Z6446 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1787 u39 39),(R Z2906 u128 128),Z4290⟩,⟨⟨(R Z967 u91 91),(R (R Z7247 u64 64) u128 128),(R Z967 u91 91),(R Z967 u91 91)⟩,(R Z2052 u39 39),(R Z3101 u128 128),(R Z4670 u112 112)⟩,⟨Z1162,(R Z2344 u110 110),Z3574,(R (R (R Z5018 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5556,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u62 Z1509 62),(R u117 Z2740 117),(R (R (R Z4082 u15 15) u79 79) u106 106)⟩,⟨⟨(R u4 Z554 4),(R (R Z6650 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u4 Z1838 4),(R u121 Z2937 121),(R Z4352 u91 91)⟩,⟨⟨(R u68 Z1006 68),(R (R Z7577 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2145,(R Z3261 u128 128),(R (R (R Z4906 u15 15) u79 79) u91 91)⟩,⟨(R u96 Z1226 96),Z2439,Z3637,(R Z5078 u106 106)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5770 u106 106) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,(R u96 Z1581 96),(R u53 Z2760 53),(R Z4151 u106 106)⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z6873 u64 64) u128 128),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,(R u117 (R u103 Z1909 103) 117),(R u62 (R u57 Z2953 57) 62),(R Z4476 u106 106)⟩,⟨⟨(R u117 Z1064 117),(R (R Z7704 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2228,Z3380,(R (R Z4936 u15 15) u79 79)⟩,⟨Z1310,Z2581,Z3775,(R Z5165 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5326 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1364,Z2666,Z3858⟩,⟨⟨(R u4 Z341 4),(R (R Z6100 u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u65 Z1694 65),(R u117 (R u103 Z2844 103) 117),Z4230⟩,⟨⟨Z899,(R (R Z7106 u64 64) u128 128),Z899,Z899⟩,(R u103 Z2008 103),Z3052,(R Z4622 u112 112)⟩,⟨Z1125,Z2268,Z3445,(R (R Z4974 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5474 u91 91) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1455,Z2716,Z3883⟩,⟨⟨(R Z462 u14 14),(R (R Z6492 u64 64) u128 128),(R Z462 u14 14),(R Z462 u14 14)⟩,(R u103 Z1808 103),(R u57 Z2918 57),Z4302⟩,⟨⟨(R u4 Z976 4),(R (R Z7342 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2083,(R u121 (R u117 Z3148 117) 121),Z4682⟩,⟨Z1181,(R u46 Z2349 46),Z3582,(R (R (R Z5029 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5665 u106 106) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,(R u96 (R u78 Z1529 78) 96),(R u117 Z2744 117),(R (R (R Z4096 u15 15) u79 79) u112 112)⟩,⟨⟨(R u4 Z566 4),(R (R Z6686 u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u68 Z1854 68),(R u121 Z2941 121),Z4374⟩,⟨⟨(R u68 Z1013 68),(R (R Z7604 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u46 Z2154 46),Z3341,(R (R Z4913 u15 15) u79 79)⟩,⟨(R u57 Z1242 57),(R u46 Z2455 46),Z3645,(R (R Z5095 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5776 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,(R (R Z1605 u79 79) u91 91),(R u117 Z2782 117),Z4166⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R (R Z6970 u64 64) u128 128),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,(R u117 Z1917 117),(R u121 Z2981 121),Z4490⟩,⟨⟨Z1076,(R (R Z7747 u64 64) u128 128),Z1076,Z1076⟩,Z2235,Z3386,(R (R Z4944 u15 15) u79 79)⟩,⟨Z1317,Z2602,Z3784,(R (R Z5215 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5356 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1398,Z2677,Z3862⟩,⟨⟨Z387,Z6150,Z387,Z387⟩,Z1736,(R u117 (R u103 Z2848 103) 117),Z4250⟩,⟨⟨Z911,Z7123,Z911,Z911⟩,(R u103 Z2024 103),(R Z3075 u64 64),Z4634⟩,⟨Z1129,(R (R Z2293 u76 76) u112 112),Z3527,(R (R Z4994 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5489 u91 91) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R Z1473 u61 61),(R u53 Z2722 53),(R Z3935 u106 106)⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z6532 u64 64) u128 128),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,(R u4 Z1825 4),(R (R u57 Z2929 57) u61 61),(R Z4322 u91 91)⟩,⟨⟨(R u4 Z984 4),Z7491,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u121 Z2121 121),Z3211,Z4694⟩,⟨(R Z1207 u32 32),(R u62 (R u46 Z2356 46) 62),Z3591,(R (R (R Z5038 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5680 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u96 (R u78 Z1538 78) 96),(R u117 Z2750 117),(R (R Z4110 u15 15) u79 79)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z6763 u64 64) u128 128),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,(R u68 Z1862 68),(R u121 Z2945 121),Z4398⟩,⟨⟨(R u53 Z1027 53),(R (R Z7659 u64 64) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2213,Z3355,(R (R Z4921 u15 15) u79 79)⟩,⟨(R u121 Z1271 121),(R u57 (R u53 Z2512 53) 57),Z3719,(R Z5149 u106 106)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5797 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,(R u96 Z1637 96),(R u117 Z2789 117),Z4174⟩,⟨⟨(R u1 Z814 1),(R (R Z7008 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u46 Z1933 46),(R u57 Z3003 57),(R Z4560 u106 106)⟩,⟨⟨Z1093,(R (R Z7767 u64 64) u128 128),Z1093,Z1093⟩,Z2240,Z3415,(R (R Z4951 u15 15) u79 79)⟩,⟨Z1334,Z2609,Z3809,Z5250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5273 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1339,Z2635,Z3829⟩,⟨⟨(R u78 Z274 78),(R Z5822 u112 112),(R u78 Z274 78),(R u78 Z274 78)⟩,(R u96 (R u80 Z1646 80) 96),(R u53 Z2819 53),(R Z4194 u91 91)⟩,⟨⟨(R u65 Z851 65),(R (R Z7035 u64 64) u128 128),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1963,(R u57 Z3014 57),(R Z4574 u106 106)⟩,⟨⟨Z1110,(R (R Z7790 u64 64) u128 128),Z1110,Z1110⟩,Z2247,Z3424,(R (R (R (R Z4959 u15 15) u79 79) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5390 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1420 u32 32),Z2703,Z3875⟩,⟨⟨(R u65 Z418 65),Z6362,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1761,Z2895,(R Z4275 u106 106)⟩,⟨⟨Z935,(R (R Z7214 u64 64) u128 128),Z935,Z935⟩,Z2030,Z3098,(R Z4658 u112 112)⟩,⟨Z1156,(R u46 Z2302 46),Z3563,(R (R (R Z5015 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5544 u106 106) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,Z1500,(R (R u53 Z2736 53) u61 61),(R (R (R Z4062 u15 15) u79 79) u91 91)⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R Z6600 u64 64) u128 128),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,(R u4 Z1834 4),(R u121 Z2934 121),(R (R Z4344 u91 91) u112 112)⟩,⟨⟨(R u68 Z999 68),Z7522,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2138,(R Z3258 u128 128),Z4726⟩,⟨(R u96 Z1219 96),Z2401,Z3620,(R (R Z5055 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5764 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,Z1566,(R u62 (R u53 Z2755 53) 62),Z4142⟩,⟨⟨(R u78 Z634 78),(R (R Z6847 u64 64) u128 128),(R u78 Z634 78),(R u78 Z634 78)⟩,(R u117 Z1903 117),(R u57 Z2950 57),Z4410⟩,⟨⟨(R u117 Z1058 117),(R (R Z7686 u64 64) u128 128),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2222,Z3375,(R (R Z4928 u15 15) u79 79)⟩,⟨Z1300,(R u121 (R u117 Z2551 117) 121),Z3732,(R Z5154 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5313 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1349,Z2660,Z3837⟩,⟨⟨(R (R Z328 u72 72) u79 79),(R Z5843 u112 112),(R (R Z328 u72 72) u79 79),(R (R Z328 u72 72) u79 79)⟩,(R u1 Z1668 1),(R u117 (R u103 Z2835 103) 117),(R Z4214 u106 106)⟩,⟨⟨Z888,(R (R Z7067 u64 64) u128 128),Z888,Z888⟩,(R Z1974 u110 110),(R u121 Z3036 121),(R Z4586 u106 106)⟩,⟨Z1122,Z2264,Z3430,(R (R Z4970 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5430 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R (R Z1444 u76 76) u91 91),Z2707,Z3880⟩,⟨⟨(R u65 Z427 65),(R (R Z6448 u64 64) u128 128),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1789,(R Z2907 u128 128),Z4292⟩,⟨⟨(R Z968 u91 91),(R (R Z7256 u64 64) u128 128),(R Z968 u91 91),(R Z968 u91 91)⟩,(R u103 Z2057 103),(R Z3103 u128 128),(R Z4671 u112 112)⟩,⟨Z1165,(R Z2345 u110 110),Z3575,(R (R (R Z5020 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5559 u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,(R u62 Z1518 62),(R u117 Z2741 117),(R (R (R Z4084 u15 15) u79 79) u106 106)⟩,⟨⟨(R u4 Z555 4),(R (R Z6652 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u68 Z1848 68),(R u121 Z2938 121),(R Z4354 u91 91)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7587 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u46 Z2147 46),Z3263,(R (R Z4907 u15 15) u79 79)⟩,⟨(R Z1231 u72 72),(R u103 Z2441 103),Z3641,Z5087⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5773 u106 106) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u96 Z1583 96),(R u62 (R u53 Z2761 53) 62),(R Z4152 u106 106)⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R (R Z6900 u64 64) u128 128),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,(R u117 (R u103 Z1911 103) 117),(R u57 Z2955 57),Z4482⟩,⟨⟨(R u117 Z1065 117),Z7707,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2230,Z3382,(R (R (R Z4937 u15 15) u79 79) u91 91)⟩,⟨Z1311,Z2582,Z3776,(R Z5177 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5339,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1367,Z2667,Z3859⟩,⟨⟨(R u4 Z346 4),Z6114,(R u4 Z346 4),(R u4 Z346 4)⟩,Z1712,(R u117 Z2845 117),Z4232⟩,⟨⟨Z901,Z7108,Z901,Z901⟩,(R u103 Z2010 103),Z3072,(R Z4624 u112 112)⟩,⟨Z1126,(R (R (R Z2290 u76 76) u106 106) u112 112),Z3446,(R (R Z4976 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5476 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R Z1469 u61 61),Z2717,Z3884⟩,⟨⟨Z464,Z6494,Z464,Z464⟩,Z1815,(R u57 Z2920 57),Z4303⟩,⟨⟨(R u4 Z978 4),(R (R Z7352 u64 64) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u57 Z2086 57),(R u121 (R u117 Z3149 117) 121),Z4683⟩,⟨Z1182,(R u46 Z2350 46),Z3585,(R (R Z5033 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5666 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,(R u78 Z1532 78),(R u117 Z2745 117),(R (R Z4098 u15 15) u79 79)⟩,⟨⟨Z599,(R (R Z6688 u64 64) u128 128),Z599,Z599⟩,(R u68 Z1857 68),(R u121 Z2942 121),(R Z4382 u106 106)⟩,⟨⟨(R u68 Z1015 68),(R (R Z7642 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2189,Z3351,(R (R (R Z4914 u15 15) u79 79) u112 112)⟩,⟨(R u57 Z1248 57),(R u46 Z2456 46),Z3647,Z5114⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5779 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,(R u96 Z1633 96),(R u117 Z2783 117),Z4168⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R (R Z6981 u64 64) u128 128),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,Z1924,(R u57 Z3000 57),Z4502⟩,⟨⟨Z1087,(R (R Z7753 u64 64) u128 128),Z1087,Z1087⟩,Z2236,Z3390,(R (R (R Z4945 u15 15) u79 79) u112 112)⟩,⟨Z1322,Z2606,Z3789,(R Z5225 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5374 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1403,Z2693,Z3866⟩,⟨⟨(R u1 Z389 1),(R (R Z6166 u64 64) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1738,Z2859,(R Z4254 u91 91)⟩,⟨⟨Z913,(R (R Z7127 u64 64) u128 128),Z913,Z913⟩,(R u103 Z2025 103),Z3087,Z4636⟩,⟨Z1134,(R (R (R Z2294 u76 76) u106 106) u112 112),Z3531,(R (R (R Z4995 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5490 u91 91) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1495,(R u53 Z2725 53),Z3963⟩,⟨⟨(R Z514 u15 15),Z6533,(R Z514 u15 15),(R Z514 u15 15)⟩,(R u4 Z1827 4),(R u121 Z2930 121),(R (R Z4330 u91 91) u106 106)⟩,⟨⟨(R u4 Z986 4),(R (R Z7500 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u121 Z2123 121),(R (R Z3232 u61 61) u64 64),Z4698⟩,⟨(R u96 Z1210 96),(R u62 (R u46 Z2360 46) 62),Z3593,(R (R (R Z5039 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z5687 u112 112),(R u68 Z159 68),(R u68 Z159 68)⟩,(R u96 (R u78 Z1540 78) 96),(R u117 Z2751 117),Z4122⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z6805 u64 64) u128 128),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,(R u68 Z1863 68),Z2946,Z4400⟩,⟨⟨(R u53 Z1032 53),(R (R Z7666 u64 64) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2216,Z3357,(R (R (R Z4922 u15 15) u79 79) u91 91)⟩,⟨(R u121 Z1279 121),(R u57 (R u53 Z2518 53) 57),Z3725,(R (R Z5150 u106 106) u112 112)⟩⟩,⟨⟨⟨Z228,(R Z5798 u112 112),Z228,Z228⟩,(R u96 (R u80 Z1638 80) 96),(R u53 Z2807 53),Z4178⟩,⟨⟨(R u65 Z840 65),(R (R Z7015 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u46 Z1935 46),(R u57 Z3010 57),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨Z1098,(R (R Z7768 u64 64) u128 128),Z1098,Z1098⟩,Z2241,Z3417,(R (R (R Z4952 u15 15) u79 79) u91 91)⟩,⟨Z1335,Z2610,Z3823,(R Z5251 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5278 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1340,Z2646,Z3830⟩,⟨⟨(R Z277 u72 72),(R Z5838 u112 112),(R Z277 u72 72),(R Z277 u72 72)⟩,(R u96 (R u80 Z1649 80) 96),(R u53 Z2821 53),(R Z4196 u91 91)⟩,⟨⟨Z864,(R (R Z7036 u64 64) u128 128),Z864,Z864⟩,(R Z1971 u110 110),(R u121 Z3026 121),(R Z4576 u106 106)⟩,⟨⟨Z1114,(R (R Z7796 u64 64) u128 128),Z1114,Z1114⟩,Z2248,Z3425,(R (R (R Z4961 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5393,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u96 Z1431 96),Z2704,Z3876⟩,⟨⟨(R u65 Z421 65),(R (R Z6398 u64 64) u128 128),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1762 u106 106),Z2901,(R Z4276 u106 106)⟩,⟨⟨(R Z964 u91 91),(R (R Z7226 u64 64) u128 128),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2044,(R Z3099 u128 128),(R Z4662 u112 112)⟩,⟨Z1158,Z2313,Z3566,(R (R (R Z5016 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5548 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,Z1505,(R u117 Z2737 117),(R (R (R Z4064 u15 15) u79 79) u91 91)⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R (R Z6626 u64 64) u128 128),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,(R u4 Z1836 4),(R u121 Z2935 121),(R Z4346 u91 91)⟩,⟨⟨(R u68 Z1002 68),(R (R Z7530 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2140,(R Z3259 u128 128),(R (R Z4904 u15 15) u79 79)⟩,⟨Z1221,Z2407,Z3633,(R Z5063 u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5768 u106 106) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1568,(R u62 (R u53 Z2758 53) 62),(R Z4149 u106 106)⟩,⟨⟨(R u78 Z635 78),(R (R Z6855 u64 64) u128 128),(R u78 Z635 78),(R u78 Z635 78)⟩,(R u117 Z1905 117),(R u62 (R u57 Z2951 57) 62),Z4418⟩,⟨⟨(R u117 Z1059 117),(R (R Z7687 u64 64) u128 128),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2224,Z3376,(R (R (R Z4930 u15 15) u79 79) u112 112)⟩,⟨Z1302,Z2560,Z3746,(R Z5158 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5319 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1358,Z2661,Z3839⟩,⟨⟨(R u4 Z335 4),(R Z5849 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u65 Z1689 65),(R u117 Z2836 117),Z4220⟩,⟨⟨Z895,(R (R Z7094 u64 64) u128 128),Z895,Z895⟩,(R Z1975 u110 110),(R u121 Z3037 121),(R Z4596 u112 112)⟩,⟨Z1123,Z2266,Z3441,(R (R Z4971 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5447 u91 91) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1447,Z2709,Z3881⟩,⟨⟨(R u65 Z428 65),Z6473,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1799,(R Z2909 u128 128),Z4294⟩,⟨⟨Z970,(R (R Z7264 u64 64) u128 128),Z970,Z970⟩,(R u103 Z2059 103),(R Z3104 u128 128),Z4674⟩,⟨Z1177,(R Z2346 u110 110),Z3577,(R (R (R Z5022 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5663 u106 106),(R u4 Z145 4),(R u4 Z145 4)⟩,(R u96 Z1527 96),(R u117 Z2742 117),(R (R Z4090 u15 15) u79 79)⟩,⟨⟨(R u4 Z560 4),(R (R Z6670 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u68 Z1851 68),(R u121 Z2939 121),(R Z4358 u91 91)⟩,⟨⟨(R u68 Z1010 68),Z7589,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u46 Z2149 46),Z3319,(R (R (R Z4911 u15 15) u79 79) u106 106)⟩,⟨Z1235,(R u103 Z2444 103),Z3642,(R Z5088 u91 91)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5774 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,(R u96 Z1588 96),(R u62 (R u53 Z2762 53) 62),Z4158⟩,⟨⟨(R u78 Z683 78),(R (R Z6916 u64 64) u128 128),(R u78 Z683 78),(R u78 Z683 78)⟩,(R u117 (R u103 Z1913 103) 117),(R u121 Z2974 121),(R Z4486 u112 112)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7726 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2233,Z3384,(R (R Z4938 u15 15) u79 79)⟩,⟨Z1313,Z2585,Z3780,(R Z5201 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5353 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1394,Z2668,Z3860⟩,⟨⟨(R u4 Z347 4),Z6126,(R u4 Z347 4),(R u4 Z347 4)⟩,Z1729,(R u117 (R u103 Z2846 103) 117),Z4234⟩,⟨⟨Z903,(R (R Z7117 u64 64) u128 128),Z903,Z903⟩,(R u103 Z2012 103),(R Z3073 u64 64),Z4626⟩,⟨Z1127,(R (R (R Z2291 u76 76) u106 106) u112 112),Z3493,(R (R Z4978 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5481 u91 91) u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R Z1470 u61 61),Z2718,Z3886⟩,⟨⟨(R Z466 u14 14),Z6501,(R Z466 u14 14),(R Z466 u14 14)⟩,Z1818,(R u57 Z2922 57),Z4310⟩,⟨⟨(R u4 Z980 4),(R (R Z7361 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u57 Z2095 57),(R u62 (R u46 Z3178 46) 62),Z4690⟩,⟨Z1185,(R u62 (R u46 Z2351 46) 62),Z3586,(R (R (R Z5036 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5668 u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,(R u78 Z1534 78),(R u117 Z2747 117),(R (R Z4102 u15 15) u79 79)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z6710 u64 64) u128 128),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,(R u68 Z1859 68),(R u121 Z2943 121),Z4390⟩,⟨⟨(R u68 Z1016 68),Z7644,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2196,Z3352,(R (R Z4918 u15 15) u79 79)⟩,⟨(R u121 Z1268 121),Z2459,Z3651,(R Z5128 u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5780 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,(R u96 Z1634 96),(R u117 Z2785 117),Z4170⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z6991 u64 64) u128 128),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,(R u46 Z1929 46),(R u57 Z3001 57),Z4510⟩,⟨⟨Z1088,(R (R Z7758 u64 64) u128 128),Z1088,Z1088⟩,Z2237,Z3412,(R (R Z4947 u15 15) u79 79)⟩,⟨Z1328,Z2607,Z3801,(R Z5228 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5375 u106 106) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1404,Z2694,Z3868⟩,⟨⟨(R u1 Z392 1),(R (R Z6230 u64 64) u128 128),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1744,(R Z2880 u64 64),Z4258⟩,⟨⟨Z914,(R (R Z7136 u64 64) u128 128),Z914,Z914⟩,(R u103 Z2026 103),Z3088,Z4638⟩,⟨Z1135,Z2295,Z3534,(R (R (R Z5012 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5493 u91 91) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1496,(R u53 Z2726 53),(R (R Z4050 u15 15) u79 79)⟩,⟨⟨(R Z515 u15 15),(R (R Z6568 u64 64) u128 128),(R Z515 u15 15),(R Z515 u15 15)⟩,(R u4 Z1828 4),(R u121 Z2931 121),(R Z4334 u91 91)⟩,⟨⟨(R u4 Z987 4),(R (R Z7511 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u121 Z2126 121),(R (R Z3233 u61 61) u64 64),Z4706⟩,⟨Z1212,(R u62 (R u46 Z2362 46) 62),Z3594,(R (R (R Z5041 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5692 u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,(R u78 Z1543 78),(R u117 Z2752 117),Z4126⟩,⟨⟨(R u78 Z631 78),Z6808,(R u78 Z631 78),(R u78 Z631 78)⟩,(R u68 Z1864 68),(R u62 (R u57 Z2947 57) 62),Z4402⟩,⟨⟨(R u53 Z1038 53),(R (R Z7672 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2219,Z3359,(R (R Z4923 u15 15) u79 79)⟩,⟨(R u121 Z1280 121),(R u121 (R u117 Z2538 117) 121),Z3726,(R Z5151 u106 106)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R Z5801 u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,(R u96 (R u80 Z1640 80) 96),(R u53 Z2808 53),Z4186⟩,⟨⟨(R u65 Z843 65),(R (R Z7021 u64 64) u128 128),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1937,(R u57 Z3011 57),(R (R Z4564 u106 106) u112 112)⟩,⟨⟨Z1101,(R (R Z7775 u64 64) u128 128),Z1101,Z1101⟩,Z2242,Z3418,(R (R (R Z4954 u15 15) u79 79) u91 91)⟩,⟨Z1336,Z2611,Z3826,Z5254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5288,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1346,Z2649,Z3833⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z5839 u112 112),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,(R (R u96 Z1654 96) u128 128),(R u117 Z2833 117),Z4198⟩,⟨⟨Z882,(R (R Z7052 u64 64) u128 128),Z882,Z882⟩,(R Z1972 u110 110),(R u121 Z3027 121),(R Z4578 u106 106)⟩,⟨⟨Z1115,(R (R Z7807 u64 64) u128 128),Z1115,Z1115⟩,Z2253,Z3427,(R (R (R Z4965 u15 15) u79 79) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5402 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u96 Z1433 96),Z2705,Z3877⟩,⟨⟨(R u65 Z422 65),(R (R Z6400 u64 64) u128 128),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1764 u106 106),Z2904,Z4282⟩,⟨⟨Z966,(R (R Z7237 u64 64) u128 128),Z966,Z966⟩,Z2047,(R Z3100 u128 128),(R Z4669 u112 112)⟩,⟨Z1161,(R Z2342 u110 110),Z3568,(R (R (R Z5017 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5552 u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u62 Z1507 62),(R u117 Z2738 117),(R (R Z4066 u15 15) u79 79)⟩,⟨⟨(R u4 Z548 4),(R (R Z6628 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u4 Z1837 4),(R u121 Z2936 121),(R Z4350 u91 91)⟩,⟨⟨(R u68 Z1004 68),(R (R Z7538 u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u46 Z2141 46),(R Z3260 u128 128),(R (R Z4905 u15 15) u79 79)⟩,⟨(R u96 Z1223 96),(R u103 Z2438 103),Z3635,(R Z5073 u91 91)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u76 76),(R (R Z5769 u106 106) u112 112),(R (R (R u68 Z174 68) u72 72) u76 76),(R (R (R u68 Z174 68) u72 72) u76 76)⟩,Z1571,(R u53 Z2759 53),(R Z4150 u106 106)⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R (R Z6862 u64 64) u128 128),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,(R u117 Z1907 117),(R u62 (R u57 Z2952 57) 62),(R Z4474 u106 106)⟩,⟨⟨(R u117 Z1062 117),(R (R Z7696 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2225,Z3378,(R (R Z4934 u15 15) u79 79)⟩,⟨Z1305,Z2576,Z3756,Z5162⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5320 u91 91) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1363,Z2665,Z3854⟩,⟨⟨(R u4 Z340 4),(R (R Z6098 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u65 Z1692 65),(R u117 Z2843 117),Z4222⟩,⟨⟨Z897,Z7097,Z897,Z897⟩,(R Z1976 u110 110),(R u121 Z3039 121),Z4604⟩,⟨Z1124,Z2267,Z3443,(R (R (R Z4972 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1450,Z2710,Z3882⟩,⟨⟨(R Z461 u14 14),(R (R Z6490 u64 64) u128 128),(R Z461 u14 14),(R Z461 u14 14)⟩,Z1805,(R u57 Z2914 57),Z4296⟩,⟨⟨(R u4 Z973 4),(R (R Z7286 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,(R (R Z2082 u72 72) u112 112),(R u121 (R u117 Z3142 117) 121),Z4678⟩,⟨Z1178,Z2347,Z3581,(R (R Z5026 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z5664 u106 106),(R u4 Z147 4),(R u4 Z147 4)⟩,(R u96 Z1528 96),(R u117 Z2743 117),(R (R (R Z4094 u15 15) u79 79) u112 112)⟩,⟨⟨(R u4 Z561 4),(R (R Z6685 u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u68 Z1853 68),(R u121 Z2940 121),(R Z4366 u91 91)⟩,⟨⟨(R u68 Z1012 68),(R (R Z7596 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2151,Z3331,(R (R Z4912 u15 15) u79 79)⟩,⟨(R u57 Z1239 57),(R (R Z2450 u79 79) u112 112),Z3644,(R Z5094 u91 91)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5775 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1594,(R u117 Z2780 117),(R Z4162 u112 112)⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R (R Z6958 u64 64) u128 128),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,(R u117 Z1914 117),(R u121 Z2976 121),(R Z4488 u112 112)⟩,⟨⟨(R u117 Z1069 117),(R (R Z7740 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2234,Z3385,(R (R (R Z4942 u15 15) u79 79) u106 106)⟩,⟨Z1316,Z2600,Z3783,Z5204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5355,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1396,Z2671,Z3861⟩,⟨⟨(R u4 Z353 4),Z6130,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1734,(R u117 Z2847 117),Z4242⟩,⟨⟨Z908,Z7120,Z908,Z908⟩,(R u103 Z2021 103),(R Z3074 u64 64),Z4628⟩,⟨Z1128,(R (R Z2292 u76 76) u106 106),Z3495,(R (R (R Z4992 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5488 u91 91) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R Z1472 u61 61),(R u53 Z2721 53),(R Z3915 u91 91)⟩,⟨⟨(R u78 Z472 78),(R (R Z6530 u64 64) u128 128),(R u78 Z472 78),(R u78 Z472 78)⟩,(R u4 Z1822 4),(R u57 Z2927 57),(R Z4314 u91 91)⟩,⟨⟨(R u4 Z982 4),(R (R Z7369 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,(R u57 Z2100 57),(R (R u62 (R Z3180 u61 61) 62) u64 64),Z4692⟩,⟨Z1186,(R u62 (R u46 Z2354 46) 62),Z3589,(R (R (R Z5037 u15 15) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5673 u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,(R u96 Z1537 96),(R u117 Z2749 117),(R (R Z4106 u15 15) u79 79)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z6712 u64 64) u128 128),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,(R u68 Z1860 68),(R u121 Z2944 121),(R Z4394 u112 112)⟩,⟨⟨Z1023,(R (R Z7651 u64 64) u128 128),Z1023,Z1023⟩,Z2198,Z3353,(R (R Z4920 u15 15) u79 79)⟩,⟨(R u121 Z1270 121),(R u46 Z2465 46),Z3696,(R Z5148 u106 106)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5783 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,(R u96 (R u80 Z1635 80) 96),(R u117 Z2786 117),Z4172⟩,⟨⟨Z811,(R (R Z7000 u64 64) u128 128),Z811,Z811⟩,Z1931,(R u57 Z3002 57),(R Z4558 u106 106)⟩,⟨⟨Z1090,(R (R Z7762 u64 64) u128 128),Z1090,Z1090⟩,Z2239,Z3413,(R (R Z4949 u15 15) u79 79)⟩,⟨Z1330,Z2608,Z3806,(R Z5248 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5376 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1415 u32 32),Z2695,Z3873⟩,⟨⟨(R u1 Z398 1),(R (R Z6232 u64 64) u128 128),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1750,(R Z2881 u64 64),Z4266⟩,⟨⟨Z916,(R (R Z7144 u64 64) u128 128),Z916,Z916⟩,(R u103 Z2027 103),Z3093,Z4646⟩,⟨Z1146,(R u46 Z2297 46),Z3540,(R (R (R Z5013 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5525 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1497,(R u53 Z2729 53),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨Z517,(R (R Z6597 u64 64) u128 128),Z517,Z517⟩,(R u4 Z1831 4),(R u121 Z2932 121),(R Z4338 u91 91)⟩,⟨⟨(R u4 Z989 4),Z7512,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u121 Z2128 121),(R (R Z3234 u61 61) u64 64),Z4708⟩,⟨(R u96 Z1213 96),(R u62 (R u46 Z2365 46) 62),Z3596,(R (R Z5048 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5761 u106 106) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1553,Z2753,(R Z4130 u91 91)⟩,⟨⟨(R u78 Z632 78),(R (R Z6828 u64 64) u128 128),(R u78 Z632 78),(R u78 Z632 78)⟩,Z1871,(R u57 Z2948 57),Z4404⟩,⟨⟨(R u117 Z1053 117),(R (R Z7677 u64 64) u128 128),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2220,Z3372,(R (R Z4925 u15 15) u79 79)⟩,⟨Z1288,(R u121 (R u117 Z2544 117) 121),Z3727,(R Z5152 u106 106)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5817 u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,(R u96 Z1643 96),(R u53 Z2810 53),Z4190⟩,⟨⟨(R u65 Z845 65),(R (R Z7026 u64 64) u128 128),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u46 Z1939 46),(R u57 Z3012 57),(R Z4566 u106 106)⟩,⟨⟨Z1103,(R (R Z7781 u64 64) u128 128),Z1103,Z1103⟩,Z2243,Z3420,(R (R (R (R Z4956 u15 15) u79 79) u91 91) u106 106)⟩,⟨Z1337,Z2613,Z3827,(R (R Z5270 u106 106) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16048 ok16048)
