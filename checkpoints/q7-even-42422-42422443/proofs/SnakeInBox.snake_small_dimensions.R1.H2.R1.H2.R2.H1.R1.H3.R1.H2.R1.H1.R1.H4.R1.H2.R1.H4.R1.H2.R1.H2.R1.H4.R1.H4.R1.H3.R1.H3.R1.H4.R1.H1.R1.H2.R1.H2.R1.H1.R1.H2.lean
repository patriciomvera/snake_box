import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s33173 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178789) (lf 6936768496512700645414) (lf 90117)) (node (lf 11208532131) (lf 16912449541) (lf 11208532131) (lf 11208532131)) (node (lf 96716463925156082222497824) (lf 138553095848026) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1859747) (lf 7231862344203410636812) (lf 1859747) (lf 1859747))) (node (node (lf 1253521) (lf 3211601) (lf 7674737355146901635140) (lf 1253521)) (node (lf 24741897609229) (lf 7084387488397454164012) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996995) (lf 1044959917650018318) (lf 5167996995) (lf 5167996995)) (node (lf 1859755) (lf 747675607227482126) (lf 1859755) (lf 1859755))) (node (node (lf 1812127763) (lf 3473789) (lf 1812127763) (lf 1812127763)) (node (lf 33538930286613) (lf 1144050653250650158) (lf 33538930286613) (lf 33538930286613)) (node (lf 5839151171) (lf 1022431475360464928) (lf 5839151171) (lf 5839151171)) (node (lf 8121131061) (lf 82467130392598) (lf 8121131061) (lf 8121131061))) (node (node (lf 12684796045) (lf 864790093427638324) (lf 12684796045) (lf 12684796045)) (node (lf 12953559227) (lf 1117019159478976566) (lf 12953559227) (lf 12953559227)) (node (lf 1549287205854838808) (lf 882808887701962812) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 9335178535360133824700) (lf 990882084149297178) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1138823) (lf 3440943) (lf 7969840213335401267248) (lf 1138823)) (node (lf 125905692598437) (lf 1144040758250029158) (lf 125905692598437) (lf 125905692598437)) (node (lf 13356277955) (lf 9298194966416557129828) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 7010609501709550452748) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 909820592747806859) (lf 3391835) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 130304007577741) (lf 9298122878036193493036) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 1044959918052671508) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 675621311724306452) (lf 16980484325) (lf 16980484325))) (node (node (lf 1253525) (lf 10604290078) (lf 1253525) (lf 1253525)) (node (lf 34638441930791) (lf 7896071253637961613364) (lf 34638441930791) (lf 34638441930791)) (node (lf 14161584277) (lf 1022431475628900388) (lf 14161584277) (lf 14161584277)) (node (lf 8121147479) (lf 8117288050842128351254) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636831121431) (lf 1089590) (lf 34636831121431) (lf 34636831121431)) (node (lf 16980091053) (lf 9298140900131284402234) (lf 16980091053) (lf 16980091053)) (node (lf 52232909840411) (lf 1130512370872401982) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 999917870841004058) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1220741) (lf 3178809) (lf 972881979022753848) (lf 1220741)) (node (lf 1035920284480454790) (lf 102265185058846) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630279) (lf 1022413881831981068) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 675618013189423118) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81604190059559036492267526) (lf 3424615) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61026049777679) (lf 1144013269854748718) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 1022425977131155478) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15839396016) (lf 8117288049742616723476) (lf 15839396016) (lf 15839396016))) (node (node (lf 963857191810515078) (lf 918828890909671468) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 94298575369917379513745432) (lf 8486529193584326639668) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 52232775721043) (lf 1022435873809694758) (lf 52232775721043) (lf 52232775721043)) (node (lf 66528305946681) (lf 999881586957025302) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 88521357582479) (lf 1135009369605242938) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576082975) (lf 125357211287616) (lf 34638576082975) (lf 34638576082975)) (node (lf 14832853197) (lf 1022438075651555408) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 999887084515164192) (lf 3244301) (lf 3244301)))) (node (node (node (lf 204817) (lf 3178821) (lf 8560145037491505184828) (lf 204817)) (node (lf 15637749927) (lf 864785690750468140) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 1022405085873045518) (lf 5973286981) (lf 5973286981)) (node (lf 9150634525732254580904) (lf 972855590743392270) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3288604689) (lf 3482023) (lf 3288604689) (lf 3288604689)) (node (lf 12953460905) (lf 1144019866924613678) (lf 12953460905) (lf 12953460905)) (node (lf 122059750981774) (lf 138002668584986) (lf 122059750981774) (lf 122059750981774)) (node (lf 2007251) (lf 936830091722686484) (lf 2007251) (lf 2007251))) (node (node (lf 14563877013) (lf 105562042269742) (lf 14563877013) (lf 14563877013)) (node (lf 1126004373065261226) (lf 981896874993221686) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 119311441649815) (lf 1022439173015715888) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 8117450180428713984022) (lf 1040507) (lf 1040507))) (node (node (lf 35736342749201) (lf 1144026464464650316) (lf 35736342749201) (lf 35736342749201)) (node (lf 1581121) (lf 126457528238156) (lf 1581121) (lf 1581121)) (node (lf 17114587355) (lf 6051198665889813790732) (lf 17114587355) (lf 17114587355)) (node (lf 3162391) (lf 7010510435711887654948) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548871) (lf 3309861) (lf 1044926379994841126) (lf 548871)) (node (lf 12013887651) (lf 17046683653) (lf 12013887651) (lf 12013887651)) (node (lf 106115557105825) (lf 9372081016405773746266) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930162274341) (lf 792710503989641228) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1646745) (lf 3408215) (lf 8191345268403510935620) (lf 1646745)) (node (lf 33538124849165) (lf 9297996777246626889772) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698520779) (lf 1130491477332590612) (lf 14698520779) (lf 14698520779)) (node (lf 1126029664382959786) (lf 999877188910514190) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 918833285130797108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728707) (lf 1022439171941974048) (lf 1728707) (lf 1728707)) (node (lf 16980582645) (lf 936831191234068502) (lf 16980582645) (lf 16980582645))) (node (node (lf 103364831641740) (lf 1026919680147488820) (lf 103364831641740) (lf 103364831641740)) (node (lf 139100906021045) (lf 105565599039546) (lf 139100906021045) (lf 139100906021045)) (node (lf 1549304248486395928) (lf 936852083230507068) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 140204310257855) (lf 103358120001562) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1335435) (lf 3244337) (lf 8117423173124600873008) (lf 1335435)) (node (lf 8412490009117514285188) (lf 6862963501421172195358) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 9372063008604333998182) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 8191291194421656813580) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486564) (lf 138550008840236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 1022407285433204758) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484269) (lf 7305586274501646270484) (lf 16980484269) (lf 16980484269))) (node (node (lf 47832447049751) (lf 1035914784640122910) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 9371810779537410097204) (lf 34638307581975) (lf 34638307581975)) (node (lf 16443449541) (lf 1022439172210409508) (lf 16443449541) (lf 16443449541)) (node (lf 8523800631) (lf 7674584207470803320854) (lf 8523800631) (lf 8523800631))) (node (node (lf 52231030448159) (lf 126452763508790) (lf 52231030448159) (lf 52231030448159)) (node (lf 35738356244527) (lf 138550948364346) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584816600607743361050) (lf 1022425980218163268) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3449251) (lf 7010501426313609642016) (lf 3449251) (lf 3449251)))) (node (node (node (lf 122887) (lf 3309881) (lf 972891874627551288) (lf 122887)) (node (lf 2751782949) (lf 9371783745845017919518) (lf 2751782949) (lf 2751782949)) (node (lf 12027736550504451858438) (lf 1022420478901846028) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 136904835916005) (lf 7674521152677973508110) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9961448981879698046982) (lf 3178857) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 91277957943849737030778894) (lf 126450682740782) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 1022439171270885398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 7010501419716539875348) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 1026915281966759980) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 9372062981116543303732) (lf 1531963) (lf 1531963)) (node (lf 52232775720983) (lf 124806381371440) (lf 52232775720983) (lf 52232775720983)) (node (lf 66527500640313) (lf 7674692293861860409366) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 122606352326799) (lf 12886007872) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823216672815) (lf 139650862661696) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810637) (lf 1044959922616074328) (lf 1810637) (lf 1810637)) (node (lf 3162383) (lf 8191201133424225517600) (lf 3162383) (lf 3162383)))) (node (node (node (lf 598041) (lf 3293509) (lf 8191291220809935880252) (lf 598041)) (node (lf 1044931881915957412) (lf 810742494550982700) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7047159881) (lf 1130494775464869902) (lf 7047159881) (lf 7047159881)) (node (lf 909411) (lf 6493974567954688507918) (lf 909411) (lf 909411))) (node (node (lf 10805715087) (lf 3473779) (lf 10805715087) (lf 10805715087)) (node (lf 3691421747) (lf 1135019264605519918) (lf 3691421747) (lf 3691421747)) (node (lf 1513254010118275088) (lf 1130493677161185312) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2023635) (lf 7010609506107596963860) (lf 2023635) (lf 2023635))) (node (node (lf 50031738707979) (lf 1089582) (lf 50031738707979) (lf 50031738707979)) (node (lf 35738222026805) (lf 981902372551442486) (lf 35738222026805) (lf 35738222026805)) (node (lf 135804653068487) (lf 138001326243896) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089211) (lf 8191345243114743496726) (lf 2089211) (lf 2089211))) (node (node (lf 1297071879269629968) (lf 14630838362) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 35738356162593) (lf 9298185946023162839116) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967038111) (lf 6936651388628737638412) (lf 14967038111) (lf 14967038111)) (node (lf 3293463) (lf 846766893926121508) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 286739) (lf 3260711) (lf 7231979452087373643814) (lf 286739)) (node (lf 55528894341157) (lf 1035953267547095140) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194305052832) (lf 139653278580836) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 130307766132933) (lf 8117360102938608271372) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1006739467) (lf 3539287) (lf 8560289168072744091736) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 105564659515436) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663115) (lf 124804502323220) (lf 1663115) (lf 1663115)) (node (lf 7315693613) (lf 7969849201842958352398) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182836929063844724740) (lf 3539327) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846776247694688404) (lf 1144013269854765108) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430134419) (lf 124805576065060) (lf 14430134419) (lf 14430134419)) (node (lf 16980549861) (lf 6125039690877872898070) (lf 16980549861) (lf 16980549861))) (node (node (lf 120958896734348) (lf 1135006071204577332) (lf 120958896734348) (lf 120958896734348)) (node (lf 106115557138605) (lf 8412634134196832010298) (lf 106115557138605) (lf 106115557138605)) (node (lf 136903762043081) (lf 990895278759051324) (lf 136903762043081) (lf 136903762043081)) (node (lf 1148555360443547838) (lf 972880879511109658) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1597603) (lf 3424565) (lf 8191345257408394657840) (lf 1597603)) (node (lf 1368103) (lf 10603577374) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 1022398488668962828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608413863) (lf 5534689832924518449166) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13758472331) (lf 3342687) (lf 13758472331) (lf 13758472331)) (node (lf 8707709976289488437388) (lf 9371981911925203976236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 82470016319510) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 8559964871516177481748) (lf 8523735087) (lf 8523735087))) (node (node (lf 87421443301523) (lf 1144001175697211422) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730988573316399126) (lf 9298122882434240004148) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443285653) (lf 124805710282790) (lf 16443285653) (lf 16443285653)) (node (lf 17114800375) (lf 8191102048734865047574) (lf 17114800375) (lf 17114800375))) (node (node (lf 34636696870927) (lf 139646903238710) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738356211743) (lf 9371972912422530613306) (lf 35738356211743) (lf 35738356211743)) (node (lf 1126021967399051474) (lf 1022439174357893188) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3178761) (lf 8560036935707285307424) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1171591) (lf 3440955) (lf 999917870841004088) (lf 1171591)) (node (lf 3288670245) (lf 117658348077086) (lf 3288670245) (lf 3288670245)) (node (lf 15503909063) (lf 1022431474018287628) (lf 15503909063) (lf 15503909063)) (node (lf 15638257833) (lf 720654007852548110) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187857) (lf 3309929) (lf 1187857) (lf 1187857)) (node (lf 26941189365777) (lf 12482723886) (lf 26941189365777) (lf 26941189365777)) (node (lf 14027415695) (lf 124805710135322) (lf 14027415695) (lf 14027415695)) (node (lf 1007667) (lf 6936723450620822208532) (lf 1007667) (lf 1007667))) (node (node (lf 5972893717) (lf 1135001673023848492) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550600218) (lf 981886979388424246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232641372183) (lf 1130506872374657072) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121531563521933528) (lf 8560136009401529499670) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 122608365592727) (lf 1035933476472012864) (lf 122608365592727) (lf 122608365592727)) (node (lf 140200686117051) (lf 9298194946625347829824) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825364451415) (lf 5903597691702104670220) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293455) (lf 7674728328156437577760) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1187975) (lf 3227975) (lf 8191345264005464424508) (lf 1187975)) (node (lf 3959808043) (lf 98967589650476) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 846754801915494414) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 7231844330904412749838) (lf 811051) (lf 811051))) (node (node (lf 11879456909) (lf 3424633) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 14630469678) (lf 12148170915) (lf 12148170915)) (node (lf 1712333) (lf 137999447162912) (lf 1712333) (lf 1712333)) (node (lf 2056371) (lf 7305766418486741418004) (lf 2056371) (lf 2056371))) (node (node (lf 10404369013426501148682) (lf 136348368306222) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 68723570860085) (lf 1026940568519524406) (lf 68723570860085) (lf 68723570860085)) (node (lf 8191327264458147414166) (lf 124807857881144) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566573) (lf 846764694902669338) (lf 8389566573) (lf 8389566573))) (node (node (lf 10805829777) (lf 15301927012) (lf 10805829777) (lf 10805829777)) (node (lf 4362575929) (lf 125358687682646) (lf 4362575929) (lf 4362575929)) (node (lf 1859683) (lf 6051252709085342334988) (lf 1859683) (lf 1859683)) (node (lf 3244315) (lf 990882084149461028) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 7010609521500759752752) (lf 1138821)) (node (lf 88255274414894044227608580) (lf 1144039658738401380) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5033730115) (lf 138555109113976) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 936825693676175372) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11476770955) (lf 3277145) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511141) (lf 112161729380396) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132458688581) (lf 1130507970007253012) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941733) (lf 675621309711040532) (lf 1941733) (lf 1941733))) (node (node (lf 12147925139) (lf 774706006252159006) (lf 12147925139) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 102266661453876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564352197) (lf 1130507971080994852) (lf 14564352197) (lf 14564352197)) (node (lf 16443547829) (lf 7010483406417541988374) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022454287) (lf 105562176487478) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980123837) (lf 8412679170193105797178) (lf 16980123837) (lf 16980123837)) (node (lf 1117012018962432152) (lf 1044938474623098940) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389599297) (lf 972881979022753818) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 172037) (lf 3424567) (lf 972880879511109688) (lf 172037)) (node (lf 88859811084653856798556166) (lf 98966650126366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369543875) (lf 1130491476795719692) (lf 15369543875) (lf 15369543875)) (node (lf 1108012517094375590) (lf 675618011176157198) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 13758734477) (lf 3457381) (lf 13758734477) (lf 13758734477)) (node (lf 34637904994319) (lf 864790088797028398) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724033677) (lf 1130506870629826582) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638077617) (lf 720657307998093332) (lf 15638077617) (lf 15638077617))) (node (node (lf 711652314142883974) (lf 810742499986800684) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 66524816023607) (lf 126455917625396) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098997070428668052) (lf 1022421580158320678) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17114783959) (lf 7674638250666331865110) (lf 17114783959) (lf 17114783959))) (node (node (lf 52228882882575) (lf 12483354682) (lf 52228882882575) (lf 52228882882575)) (node (lf 69823350956063) (lf 9298077853035035983936) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 1022438074980466758) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 855771894291824672) (lf 3293449) (lf 3293449)))) (node (node (node (lf 139271) (lf 3350935) (lf 7305766440476973973564) (lf 139271)) (node (lf 7046832169) (lf 136350046027806) (lf 7046832169) (lf 7046832169)) (node (lf 5436416071) (lf 1044959917515800588) (lf 5436416071) (lf 5436416071)) (node (lf 136904835899593) (lf 846754799297970190) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5435957263) (lf 3457387) (lf 5435957263) (lf 5435957263)) (node (lf 106114751766697) (lf 981890277923356718) (lf 106114751766697) (lf 106114751766697)) (node (lf 14966939847) (lf 124807320944666) (lf 14966939847) (lf 14966939847)) (node (lf 111830139851395718072385586) (lf 846758097833099284) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893333) (lf 98965106622510) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559979) (lf 1144016568389681206) (lf 105016045559979) (lf 105016045559979)) (node (lf 103367511432038389123694614) (lf 1022425978875985968) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905708339416) (lf 8117423158830949711894) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 999903581619609750) (lf 13691297868) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 139650863194298) (lf 8412697194487219961932) (lf 139650863194298) (lf 139650863194298)) (node (lf 1576312102422495262) (lf 6936615359831718608908) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 3227925) (lf 8191327234213792120864) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187973) (lf 3375437) (lf 8191291221909447508030) (lf 1187973)) (node (lf 12550758563) (lf 837764092583657516) (lf 12550758563) (lf 12550758563)) (node (lf 14564335817) (lf 1130517865209397262) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 8191075022739054264334) (lf 2056429) (lf 2056429))) (node (node (lf 14027202705) (lf 3375485) (lf 14027202705) (lf 14027202705)) (node (lf 837768498751226002) (lf 16643981358) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14027432137) (lf 1022421579755667488) (lf 14027432137) (lf 14027432137)) (node (lf 9224480056518695862450) (lf 8560145015501272629268) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832378005) (lf 139647037456430) (lf 14832378005) (lf 14832378005)) (node (lf 68723839311917) (lf 16912449590) (lf 68723839311917) (lf 68723839311917)) (node (lf 9076798001593970114710) (lf 124809334456376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1139548161054703836) (lf 972865486348091418) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12953329809) (lf 16643981317) (lf 12953329809) (lf 12953329809)) (node (lf 35737953509409) (lf 139652339056726) (lf 35737953509409) (lf 35737953509409)) (node (lf 811043) (lf 8560009903114404757516) (lf 811043) (lf 811043)) (node (lf 3211553) (lf 8117414159328276348964) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 846767993437749286) (lf 155653)) (node (lf 11476967587) (lf 16912523388) (lf 11476967587) (lf 11476967587)) (node (lf 106115691421873) (lf 139652607492186) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876069) (lf 8191093036038052151308) (lf 1876069) (lf 1876069))) (node (node (lf 1384593) (lf 3244369) (lf 8560181070686570725444) (lf 1384593)) (node (lf 33538393350181) (lf 7527109346167288709164) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107537483) (lf 1022399588717477908) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 6936768483318561112078) (lf 2056395) (lf 2056395))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 1144052852273938478) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586627) (lf 1130517866417356832) (lf 6107586627) (lf 6107586627)) (node (lf 8389566565) (lf 846759197344481302) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832279693) (lf 12080685108) (lf 14832279693) (lf 14832279693)) (node (lf 139101174472891) (lf 1144050653250650166) (lf 139101174472891) (lf 139101174472891)) (node (lf 1549304248486510616) (lf 1022424880169648188) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2089087) (lf 91263223513114) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204359) (lf 3457327) (lf 8117414165925346115632) (lf 1204359)) (node (lf 125906229469349) (lf 1135043454465704056) (lf 125906229469349) (lf 125906229469349)) (node (lf 13624713411) (lf 9371981942711529554020) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 8117414146134136815628) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3440987) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 119858310889516) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132727140365) (lf 124804636295190) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676941) (lf 6936651393026784149524) (lf 15906676941) (lf 15906676941))) (node (node (lf 12147957909) (lf 10603446279) (lf 12147957909) (lf 12147957909)) (node (lf 34638441930775) (lf 105565196386356) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832836805) (lf 1130517866685792292) (lf 14832836805) (lf 14832836805)) (node (lf 8121147447) (lf 8191075027137100775446) (lf 8121147447) (lf 8121147447))) (node (node (lf 52229017165847) (lf 442375) (lf 52229017165847) (lf 52229017165847)) (node (lf 9298023808194401697964) (lf 125356808634426) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 104576584825608357357961290) (lf 1022431477373730878) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293443) (lf 999920069864292378) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1351813) (lf 3211577) (lf 1044939574134423608) (lf 1351813)) (node (lf 126455112851590) (lf 8412553054010376405022) (lf 126455112851590) (lf 126455112851590)) (node (lf 12027664485213765386246) (lf 124803965452300) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282196222757367775272) (lf 6936651389728249266190) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 9961376916589078724614) (lf 3457383) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 91277957943850287122169894) (lf 102258474139694) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117504253868195217548) (lf 1022431474689376278) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15570960560) (lf 6125057704176870785044) (lf 15570960560) (lf 15570960560))) (node (node (lf 1253401) (lf 963864887183458348) (lf 1253401) (lf 1253401)) (node (lf 94300641405253634983526424) (lf 9371972909123995729972) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 48934106587159) (lf 1022438072832983078) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121032793) (lf 7010609507207108591638) (lf 8121032793) (lf 8121032793))) (node (node (lf 105014166282391) (lf 1144016568860000314) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705583) (lf 126456722931776) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810651) (lf 1022439175163199568) (lf 1810651) (lf 1810651)) (node (lf 3260685) (lf 1044923081459957792) (lf 3260685) (lf 3260685)))) (node (node (node (lf 335889) (lf 3195205) (lf 8117450201319434911804) (lf 335889)) (node (lf 11879653541) (lf 981879282806931500) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 1130491476929937422) (lf 7047028805) (lf 7047028805)) (node (lf 893027) (lf 990869989521309710) (lf 893027) (lf 893027))) (node (node (lf 5436088337) (lf 3359091) (lf 5436088337) (lf 5436088337)) (node (lf 12953460881) (lf 981896874993221678) (lf 12953460881) (lf 12953460881)) (node (lf 122059750949006) (lf 124809334456346) (lf 122059750949006) (lf 122059750949006)) (node (lf 2007219) (lf 972858889278521364) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 112159112134702) (lf 14563942553) (lf 14563942553)) (node (lf 1126003273486450858) (lf 13690830902) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 135804250415255) (lf 1044959919931719728) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007707) (lf 8117504223624242528278) (lf 1007707) (lf 1007707))) (node (node (lf 10625612834976808763408) (lf 14362402902) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356260897) (lf 136353133035596) (lf 35738356260897) (lf 35738356260897)) (node (lf 14967070879) (lf 7674512144379207122956) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 792723698129174564) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 7010609516003201613862) (lf 155659)) (node (lf 8338730055520019054755) (lf 17046741118) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 869299194305052832) (lf 126459138850916) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 107598678076773038304280644) (lf 6936768482219049484300) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1646761) (lf 3424599) (lf 8560226107782356140102) (lf 1646761)) (node (lf 59926403915789) (lf 9371783753541599313964) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 1022407285298987028) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 7010609502809062080526) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 981883680853508148) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728659) (lf 1044959918857977888) (lf 1728659) (lf 1728659)) (node (lf 16712114405) (lf 990874387567820822) (lf 16712114405) (lf 16712114405))) (node (node (lf 120957017686156) (lf 1035926879268028468) (lf 120957017686156) (lf 120957017686156)) (node (lf 12685107373) (lf 9298023806540972556346) (lf 12685107373) (lf 12685107373)) (node (lf 14564384969) (lf 1022431477239513148) (lf 14564384969) (lf 14564384969)) (node (lf 140204511772894) (lf 104457765847066) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 1597579) (lf 3260721) (lf 7674728336952530599984) (lf 1597579)) (node (lf 8412526037914533249156) (lf 94568603549726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55530505183301) (lf 9372081032898448162936) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563297027211302) (lf 8560226075896518934540) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9887797121270128132100) (lf 3342685) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707655931444491223180) (lf 139649520484396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 1022408384944848918) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906480301) (lf 7674521155976508391444) (lf 15906480301) (lf 15906480301))) (node (node (lf 84022336846697872777953286) (lf 1035914784774340638) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855654) (lf 112162266251316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564237461) (lf 1044959919126413348) (lf 14564237461) (lf 14564237461)) (node (lf 7986798679) (lf 747680005273993238) (lf 7986798679) (lf 7986798679))) (node (node (lf 17044242358287) (lf 126452897726518) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738356244511) (lf 139650460008506) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825607806998102042) (lf 1022431477776384068) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3514795) (lf 8117306070738196004896) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 3326265) (lf 990906273405468728) (lf 188423)) (node (lf 3288670247) (lf 105563719991326) (lf 3288670247) (lf 3288670247)) (node (lf 12027736550504384708614) (lf 1022421578413490188) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108608659625) (lf 7969669057857863204878) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10671497359) (lf 3211625) (lf 10671497359) (lf 10671497359)) (node (lf 1450033) (lf 138546787041326) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 1044959918186889238) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958515) (lf 8191093040436098662420) (lf 958515) (lf 958515))) (node (node (lf 5972893719) (lf 1035922481221517356) (lf 5972893719) (lf 5972893719)) (node (lf 34638710399003) (lf 9372080995515052818484) (lf 34638710399003) (lf 34638710399003)) (node (lf 48934106488855) (lf 846773493613166640) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643491687329514818043960) (lf 7969840199041750106134) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 122608365609119) (lf 1026926277083037760) (lf 122608365609119) (lf 122608365609119)) (node (lf 69823216672799) (lf 8486529200181396406336) (lf 69823216672799) (lf 69823216672799)) (node (lf 2072797) (lf 1022439175968505948) (lf 2072797) (lf 2072797)) (node (lf 3211535) (lf 7969849211738563002400) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598057) (lf 3342661) (lf 8117540273311982485564) (lf 598057)) (node (lf 1400875) (lf 6862999537914772619308) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 1022413881966198798) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 720654009463209998) (lf 909387) (lf 909387))) (node (node (lf 11879456911) (lf 3506547) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 981902372551442478) (lf 3959857203) (lf 3959857203)) (node (lf 1513254010118275088) (lf 1022408385615937568) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2023603) (lf 7969840197942238478356) (lf 2023603) (lf 2023603))) (node (node (lf 10404224882845061103626) (lf 1105966) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738222026797) (lf 14362001462) (lf 35738222026797) (lf 35738222026797)) (node (lf 122609976533143) (lf 124807320944696) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056411) (lf 747685501624123418) (lf 2056411) (lf 2056411))) (node (node (lf 10625612834976808763408) (lf 1026940570734198874) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 4362592289) (lf 119861129461846) (lf 4362592289) (lf 4362592289)) (node (lf 140202699579551) (lf 7010438364923710062604) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326231) (lf 855774093315080228) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3309863) (lf 7969849215037097885734) (lf 548883)) (node (lf 88253503491431971867082756) (lf 1117018060839911524) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115624206496) (lf 136354877866086) (lf 106115624206496) (lf 106115624206496)) (node (lf 134705812644037) (lf 8191147079233580695564) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1812045835) (lf 3178841) (lf 8560289170271767347292) (lf 1812045835)) (node (lf 97318390292645) (lf 8486367059599694495788) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 846758100450377748) (lf 14698504387) (lf 14698504387)) (node (lf 8389501005) (lf 8191210130727875624974) (lf 8389501005) (lf 8389501005))) (node (node (lf 1243006692703223812) (lf 3309953) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1098981675319574692) (lf 7084387492795500675124) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14698569923) (lf 846766896543399972) (lf 14698569923) (lf 14698569923)) (node (lf 2072821) (lf 6493974572352735019030) (lf 2072821) (lf 2072821))) (node (node (lf 990895282853150860) (lf 1144013270325116980) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12953559221) (lf 9150503897146556252218) (lf 12953559221) (lf 12953559221)) (node (lf 136903762043033) (lf 1022438074309378108) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523849849) (lf 990895278289027098) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 855787287454646328) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 1035914782559289374) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940561512800755716) (lf 1022399588180606988) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1108013067185963206) (lf 666610811921399822) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941189349391) (lf 9298276000423524368428) (lf 26941189349391) (lf 26941189349391)) (node (lf 112713566560397) (lf 124804636540950) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906709713) (lf 720657306387431444) (lf 15906709713) (lf 15906709713))) (node (node (lf 118207768879251) (lf 94566925844524) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558581) (lf 119858847760436) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269854691524) (lf 137999849816102) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16712130791) (lf 8560036930209727168534) (lf 16712130791) (lf 16712130791))) (node (node (lf 52228882915343) (lf 139647037456438) (lf 52228882915343) (lf 52228882915343)) (node (lf 69823350956087) (lf 9298276008120105762874) (lf 69823350956087) (lf 69823350956087)) (node (lf 1126021967399051466) (lf 1044959921273897028) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3211529) (lf 6936768493214165762080) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1237127) (lf 3473723) (lf 1044956066809086008) (lf 1237127)) (node (lf 3825541157) (lf 119857371365406) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 1022435872064864268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016101) (lf 747675606019424270) (lf 16712016101) (lf 16712016101))) (node (node (lf 1140973581) (lf 3342697) (lf 1140973581) (lf 1140973581)) (node (lf 91880723694654925561987088) (lf 1135009369000722478) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966988999) (lf 124806381305882) (lf 14966988999) (lf 14966988999)) (node (lf 811091) (lf 7010510426915794632724) (lf 811091) (lf 811091))) (node (node (lf 3825475609) (lf 1135001673158066220) (lf 3825475609) (lf 3825475609)) (node (lf 94905178115550791936065562) (lf 12482723894) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 103367511432038939215151174) (lf 1022421580829409328) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905708437736) (lf 7231979443291280621590) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 122608365592719) (lf 1116998269630611520) (lf 122608365592719) (lf 122608365592719)) (node (lf 140200686117023) (lf 9371981922920320254016) (lf 140200686117023) (lf 140200686117023)) (node (lf 52232909938719) (lf 6051171644292049518604) (lf 52232909938719) (lf 52232909938719)) (node (lf 3326223) (lf 8560172043696106668064) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1253511) (lf 3260743) (lf 8117459209618201296958) (lf 1253511)) (node (lf 11611234467) (lf 8412526040109193527340) (lf 11611234467) (lf 11611234467)) (node (lf 14027399365) (lf 1022424877082640398) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 7674566188674247294990) (lf 614443) (lf 614443))) (node (node (lf 14026940557) (lf 3449251) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 1026940568519524398) (lf 12148170899) (lf 12148170899)) (node (lf 14027432081) (lf 846764697520144416) (lf 14027432081) (lf 14027432081)) (node (lf 1859795) (lf 7674701299961603538964) (lf 1859795) (lf 1859795))) (node (node (lf 10404369013426299748362) (lf 138547391594542) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 68723570860077) (lf 1135026961187029046) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076798002144061571222) (lf 124808529051704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566557) (lf 855771894291628058) (lf 8389566557) (lf 8389566557))) (node (node (lf 12953329823) (lf 15435874309) (lf 12953329823) (lf 12953329823)) (node (lf 35738221944865) (lf 126458199326806) (lf 35738221944865) (lf 35738221944865)) (node (lf 827491) (lf 720652909951582220) (lf 827491) (lf 827491)) (node (lf 3277083) (lf 999889283538419748) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 7231970450385677025328) (lf 1204357)) (node (lf 99517413499043) (lf 1135033558861054054) (lf 99517413499043) (lf 99517413499043)) (node (lf 5570601027) (lf 139654620758136) (lf 5570601027) (lf 5570601027)) (node (lf 9003074085041039229124) (lf 972854491232010252) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13624254603) (lf 3293529) (lf 13624254603) (lf 13624254603)) (node (lf 97318390243469) (lf 9150503889449974857772) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1022424877485293588) (lf 42336231399437) (lf 42336231399437)) (node (lf 2072813) (lf 5903633724897170210836) (lf 2072813) (lf 2072813))) (node (node (lf 1220755) (lf 86870344450078) (lf 1220755) (lf 1220755)) (node (lf 1098981675319459988) (lf 8412553066105004310580) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14564352149) (lf 1022424878559035428) (lf 14564352149) (lf 14564352149)) (node (lf 2007221) (lf 7231844335302459260950) (lf 2007221) (lf 2007221))) (node (node (lf 34636831121435) (lf 112159112134710) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685058221) (lf 9150548933142830039098) (lf 12685058221) (lf 12685058221)) (node (lf 52233044189211) (lf 1044959920737026108) (lf 52233044189211) (lf 52233044189211)) (node (lf 211114689232960) (lf 990896377800671258) (lf 211114689232960) (lf 211114689232960)))) (node (node (node (lf 303109) (lf 3473719) (lf 990895278289027128) (lf 303109)) (node (lf 88859811120682653817520134) (lf 10603642910) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369576645) (lf 1022407284762116108) (lf 15369576645) (lf 15369576645)) (node (lf 1908841) (lf 5903633721598635327502) (lf 1908841) (lf 1908841))) (node (node (lf 7527046280383705464964) (lf 3539301) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637770743847) (lf 12080021550) (lf 34637770743847) (lf 34637770743847)) (node (lf 121510062301325) (lf 1022421579084578838) (lf 121510062301325) (lf 121510062301325)) (node (lf 15839592656) (lf 7010483405318030360596) (lf 15839592656) (lf 15839592656))) (node (node (lf 7895918115861830975622) (lf 94566925910060) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 66524816023605) (lf 136351522422836) (lf 66524816023605) (lf 66524816023605)) (node (lf 1098999269451923604) (lf 1022424878693253158) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577781975) (lf 846759197344727062) (lf 16577781975) (lf 16577781975))) (node (node (lf 52231030431767) (lf 1026922978548154426) (lf 52231030431767) (lf 52231030431767)) (node (lf 34638576148527) (lf 117660629778496) (lf 34638576148527) (lf 34638576148527)) (node (lf 68725718605901) (lf 1022439174492110918) (lf 68725718605901) (lf 68725718605901)) (node (lf 3326217) (lf 936836688792453152) (lf 3326217) (lf 3326217)))) (node (node (node (lf 139269) (lf 3408193) (lf 7969849227131725791292) (lf 139269)) (node (lf 7046897705) (lf 138549069316126) (lf 7046897705) (lf 7046897705)) (node (lf 5973286983) (lf 1022398488803180558) (lf 5973286983) (lf 5973286983)) (node (lf 136904835899561) (lf 855761998686928910) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2214731789) (lf 3506539) (lf 2214731789) (lf 2214731789)) (node (lf 11879686313) (lf 12885426222) (lf 11879686313) (lf 11879686313)) (node (lf 14966907023) (lf 124807723647002) (lf 14966907023) (lf 14966907023)) (node (lf 2023669) (lf 855765297222058004) (lf 2023669) (lf 2023669))) (node (node (lf 10805780631) (lf 8925921326) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276715) (lf 12885426230) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610110881991) (lf 1022431476434206768) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905574121688) (lf 8191210135125922136086) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 999903581619609742) (lf 13691314252) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1144019871287689374) (lf 8486484170782192386124) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1576329145188270110) (lf 7674485122781442850828) (lf 1576329145188270110) (lf 1576329145188270110)) (node (lf 3277077) (lf 8191345248612301635616) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253509) (lf 3440973) (lf 8117540274411494113342) (lf 1253509)) (node (lf 12550758539) (lf 864785690750533676) (lf 12550758539) (lf 12550758539)) (node (lf 15638077641) (lf 1022435872199081998) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 6125057700878335901710) (lf 1941707) (lf 1941707))) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 16912449582) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1130507970812559392) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 720658405899059222) (lf 2007157) (lf 2007157))) (node (node (lf 12684894349) (lf 98964972421172) (lf 12684894349) (lf 12684894349)) (node (lf 68723570810925) (lf 17046683702) (lf 68723570810925) (lf 68723570810925)) (node (lf 1777753) (lf 124809468690488) (lf 1777753) (lf 1777753)) (node (lf 1139548161054703804) (lf 990879885126008858) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 864779649745617040) (lf 16644087928) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4362543153) (lf 125358956118106) (lf 4362543153) (lf 4362543153)) (node (lf 1876195) (lf 6125057699778824273932) (lf 1876195) (lf 1876195)) (node (lf 3244321) (lf 8191201135623248773156) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 855775192826708006) (lf 90119)) (node (lf 12013838499) (lf 16912449543) (lf 12013838499) (lf 12013838499)) (node (lf 106115691421857) (lf 8486529214475047567450) (lf 106115691421857) (lf 106115691421857)) (node (lf 59930430971973) (lf 6936723446222775697420) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1646737) (lf 3260753) (lf 8191291225207982391364) (lf 1646737)) (node (lf 26941055082509) (lf 102266124582956) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679563) (lf 124804502077460) (lf 1679563) (lf 1679563)) (node (lf 2056363) (lf 846754799298215950) (lf 2056363) (lf 2056363))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 33538661720085) (lf 837768490630168628) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761491) (lf 1022435873407041568) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 855766396733440022) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832607381) (lf 12080701492) (lf 14832607381) (lf 14832607381)) (node (lf 103916399665325) (lf 7527136375461634375738) (lf 103916399665325) (lf 103916399665325)) (node (lf 12691900403601495359512) (lf 891816086956720188) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523604031) (lf 846767993437601818) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1335431) (lf 3522863) (lf 8191201142220318539824) (lf 1335431)) (node (lf 125906229502117) (lf 1144050653720461432) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161600707) (lf 9372081021903331885156) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 8191201122429109239820) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887652990688889487364) (lf 3473755) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130303739076749) (lf 125355869110316) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458639373) (lf 1022405086409916438) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676909) (lf 7010438369321756573716) (lf 15906676909) (lf 15906676909))) (node (node (lf 1482901) (lf 10604306462) (lf 1482901) (lf 1482901)) (node (lf 31339772698647) (lf 8412580087702768582708) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443482329) (lf 1022435873675477028) (lf 16443482329) (lf 16443482329)) (node (lf 8523800679) (lf 6125057705276382412822) (lf 8523800679) (lf 8523800679))) (node (node (lf 34636831121423) (lf 1105974) (lf 34636831121423) (lf 34636831121423)) (node (lf 1564735) (lf 126456320278586) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 1130517868430622782) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326211) (lf 6125057710773940551712) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1613957) (lf 3227961) (lf 936856480001851448) (lf 1613957)) (node (lf 126455045701766) (lf 9150422816960100646942) (lf 126455045701766) (lf 126455045701766)) (node (lf 12027736542807803314182) (lf 137998104985612) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282196222757233557544) (lf 7010438366023221690382) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 9961448974183116652550) (lf 3506535) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943850287122169870) (lf 112155286749230) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707800064226900869260) (lf 1022435872735952918) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974965) (lf 6493992585651732906004) (lf 974965) (lf 974965))) (node (node (lf 1677910037) (lf 11543814188) (lf 1677910037) (lf 1677910037)) (node (lf 94300641436780481776779288) (lf 9298194940028278063156) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 52232775721031) (lf 1022439172344627238) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121032761) (lf 7231970436092025864214) (lf 8121032761) (lf 8121032761))) (node (node (lf 122606352326807) (lf 918839886025949248) (lf 122606352326807) (lf 122606352326807)) (node (lf 69823216705567) (lf 136352327729216) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832853197) (lf 1130525566220091472) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 7010609512704666730528) (lf 3293453) (lf 3293453)))) (node (node (node (lf 598033) (lf 3227973) (lf 8191237177614407335996) (lf 598033)) (node (lf 15637749925) (lf 1135001672419229740) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 1022407284896333838) (lf 5973352521) (lf 5973352521)) (node (lf 893003) (lf 999877188910268430) (lf 893003) (lf 893003))) (node (node (lf 5436219409) (lf 3391859) (lf 5436219409) (lf 5436219409)) (node (lf 864788446778294416) (lf 13690830894) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 122059348295822) (lf 124809468690458) (lf 122059348295822) (lf 122059348295822)) (node (lf 2056439) (lf 999880487445397524) (lf 2056439) (lf 2056439))) (node (node (lf 972865490711134356) (lf 117656670355502) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1126004372998078634) (lf 1035940071326974006) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122609976631495) (lf 103360737280056) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007675) (lf 8191327228716233981974) (lf 1007675) (lf 1007675))) (node (node (lf 1297054836638023696) (lf 1144031962157006934) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 35738356228129) (lf 138552156323916) (lf 35738356228129) (lf 35738356228129)) (node (lf 140202699612319) (lf 6124994649384040972300) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227927) (lf 6936768495413189017636) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 286731) (lf 3211559) (lf 7231970444888118886438) (lf 286731)) (node (lf 1351717) (lf 17046683655) (lf 1351717) (lf 1351717)) (node (lf 106115624304816) (lf 136354743648356) (lf 106115624304816) (lf 106115624304816)) (node (lf 107598678076773038304280612) (lf 7231916387398939181068) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7379454317793767374980) (lf 3473751) (lf 8191345275000580702288) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 7527136367765052981292) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663171) (lf 1022408384810631188) (lf 1663171) (lf 1663171)) (node (lf 8389501029) (lf 8117414147233648443406) (lf 8389501029) (lf 8389501029))) (node (node (lf 945853788350218387) (lf 3473791) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 99517816152213) (lf 12080037940) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698602707) (lf 1022408385884373028) (lf 14698602707) (lf 14698602707)) (node (lf 2040053) (lf 999881586956779542) (lf 2040053) (lf 2040053))) (node (node (lf 120958896832660) (lf 1035926879402246196) (lf 120958896832660) (lf 120958896832660)) (node (lf 139100906021037) (lf 9371810782835944980538) (lf 139100906021037) (lf 139100906021037)) (node (lf 16711885015) (lf 972880880249536572) (lf 16711885015) (lf 16711885015)) (node (lf 140204511772862) (lf 114354578456602) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 1335443) (lf 3309873) (lf 8117450194722365145136) (lf 1335443)) (node (lf 8412526040113556504708) (lf 837756396002197534) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953832472922519257092) (lf 138001326563388) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805324288199) (lf 8560262104693537964044) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9887797121270329483268) (lf 3244383) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709976289488486540) (lf 9371972904725949218860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939107644646129676) (lf 1130494776001740822) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735143) (lf 7969669061156398088212) (lf 8523735143) (lf 8523735143))) (node (node (lf 84023517438318590189256710) (lf 1116979578067157022) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855638) (lf 9298077846437966217268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443449493) (lf 1022413883576811558) (lf 16443449493) (lf 16443449493)) (node (lf 7986798647) (lf 6936723451720333836310) (lf 7986798647) (lf 7986798647))) (node (node (lf 34636696870935) (lf 136348368306230) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823350956091) (lf 8486529196882861523002) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610379350219) (lf 1022435875822960708) (lf 122610379350219) (lf 122610379350219)) (node (lf 3547567) (lf 8560027928508030550048) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3359035) (lf 999913472794427448) (lf 319495)) (node (lf 3825541159) (lf 9371810767442782191646) (lf 3825541159) (lf 3825541159)) (node (lf 127008023060679) (lf 1022424876948422668) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016103) (lf 8117243010447808053262) (lf 16712016103) (lf 16712016103))) (node (node (lf 10671480971) (lf 3228009) (lf 10671480971) (lf 10671480971)) (node (lf 26941189365801) (lf 139646432886830) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027415751) (lf 124805307432986) (lf 14027415751) (lf 14027415751)) (node (lf 974947) (lf 8560027921910960783380) (lf 974947) (lf 974947))) (node (node (lf 2214797333) (lf 1035922481355735084) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124558541550665770) (lf 918836583665713206) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232641470487) (lf 1022420481317765168) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775456473) (lf 8117414151631694954518) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 105014031999119) (lf 1026926277217255488) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216607263) (lf 9298185939426093072448) (lf 69823216607263) (lf 69823216607263)) (node (lf 16980353229) (lf 1044959922884509788) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 8191210140623480274976) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760605869320014184452) (lf 3162439) (lf 8191327249606954909756) (lf 79791760605869320014184452)) (node (lf 3154485291) (lf 7084360466799689891884) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 124804099670030) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 6936696425724523053070) (lf 909355) (lf 909355))) (node (node (lf 14026940559) (lf 3539315) (lf 14026940559) (lf 14026940559)) (node (lf 3959873587) (lf 14362001454) (lf 3959873587) (lf 3959873587)) (node (lf 184723389874192) (lf 1022413883174158368) (lf 184723389874192) (lf 184723389874192)) (node (lf 2056419) (lf 8191201126827155750932) (lf 2056419) (lf 2056419))) (node (node (lf 10404368998033136959498) (lf 125353251864622) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 68723839311931) (lf 1035945568885194806) (lf 68723839311931) (lf 68723839311931)) (node (lf 135804116066455) (lf 138001460478008) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056379) (lf 792721498568917018) (lf 2056379) (lf 2056379))) (node (node (lf 1297071879269580816) (lf 1035947769988956250) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 35738222010417) (lf 8412697199984778100822) (lf 35738222010417) (lf 35738222010417)) (node (lf 17114587295) (lf 8117243009348296425484) (lf 17114587295) (lf 17114587295)) (node (lf 3162395) (lf 891802890870915108) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3326247) (lf 8560145025396877279270) (lf 548899)) (node (lf 88255274378863047984037892) (lf 1135032459349426276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115489988768) (lf 138553901154406) (lf 106115489988768) (lf 106115489988768)) (node (lf 134705812644005) (lf 846753699786588172) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1812062219) (lf 3211609) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292621) (lf 9298023798844391161900) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504331) (lf 1022420479438716948) (lf 14698504331) (lf 14698504331)) (node (lf 8389500973) (lf 8191327224318187470862) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182836929063844724740) (lf 8925921287) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098981675319574676) (lf 7527109350565335220276) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14698569875) (lf 1022420480512458788) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 720658407509721110) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302559) (lf 102263507337270) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 9298077849736501100602) (lf 139101174472885) (lf 139101174472885)) (node (lf 16711885001) (lf 999902478013808700) (lf 16711885001) (lf 16711885001)) (node (lf 8523849793) (lf 999902477677985818) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1089541) (lf 3522869) (lf 882808885621522488) (lf 1089541)) (node (lf 56628540203047) (lf 1144001175226794014) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490495683) (lf 124803965206540) (lf 13490495683) (lf 13490495683)) (node (lf 1108013067185963174) (lf 5903624714399380570126) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 11611021453) (lf 3375461) (lf 11611021453) (lf 11611021453)) (node (lf 34637904994343) (lf 9372062976718496792620) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510062301381) (lf 846759199962005526) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906709681) (lf 747678904554307604) (lf 15906709681) (lf 15906709681))) (node (node (lf 118208171548823) (lf 94567060062252) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813353) (lf 9298140896832749518900) (lf 31339772813353) (lf 31339772813353)) (node (lf 990910679371776148) (lf 846767996055027750) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16712130775) (lf 6936768487716607623190) (lf 16712130775) (lf 16712130775))) (node (node (lf 52231030431771) (lf 864793391962521658) (lf 52231030431771) (lf 52231030431771)) (node (lf 35738356146207) (lf 9372080998813587701818) (lf 35738356146207) (lf 35738356146207)) (node (lf 1126020867820241098) (lf 1022431477910601798) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227913) (lf 8117360113933724549152) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1368199) (lf 3506491) (lf 1044957166320730168) (lf 1368199)) (node (lf 7046766629) (lf 125354929586206) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 1022438071088152588) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 792711602964217870) (lf 15638241481) (lf 15638241481))) (node (node (lf 2214731791) (lf 3359083) (lf 2214731791) (lf 2214731791)) (node (lf 11215908654132681310224) (lf 1144016568389681198) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14027382927) (lf 103360737280026) (lf 14027382927) (lf 14027382927)) (node (lf 811059) (lf 792714902036152340) (lf 811059) (lf 811059))) (node (node (lf 5972959257) (lf 1144008872278605868) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124557991190806554) (lf 1026922976333217846) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038939215151126) (lf 1130507971886301232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905708437720) (lf 7674701301061115166742) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 855771900802154638) (lf 1135012668140126272) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 140200551866527) (lf 117661435084876) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451359) (lf 6124958620587021942796) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178773) (lf 8560181050895361425440) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1384583) (lf 3293511) (lf 8191246185913173721150) (lf 1384583)) (node (lf 12550774955) (lf 8486313016404165951532) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 1022425976594284558) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 7969714093854136991758) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879587985) (lf 3187075) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 1135026961187029038) (lf 12550824099) (lf 12550824099)) (node (lf 1712329) (lf 1022420480244023328) (lf 1712329) (lf 1712329)) (node (lf 1859763) (lf 7969849205141493235732) (lf 1859763) (lf 1859763))) (node (node (lf 10805747853) (lf 138547525812270) (lf 10805747853) (lf 10805747853)) (node (lf 35738221977645) (lf 15301640246) (lf 35738221977645) (lf 35738221977645)) (node (lf 9076770979996205891734) (lf 138002668585016) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389369917) (lf 882793492458504218) (lf 8389369917) (lf 8389369917))) (node (node (lf 106113677910169) (lf 15436128358) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362575921) (lf 136353804124246) (lf 4362575921) (lf 4362575921)) (node (lf 843875) (lf 7674566187574735667212) (lf 843875) (lf 843875)) (node (lf 3490079) (lf 7010609514903689986084) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 7305757426680649449520) (lf 1335429)) (node (lf 125905692565667) (lf 1135033558995271782) (lf 125905692565667) (lf 125905692565667)) (node (lf 5570617411) (lf 139654889193596) (lf 5570617411) (lf 5570617411)) (node (lf 9003074085041039229092) (lf 990868890009927692) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11476787339) (lf 3342681) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 9298077842039919706156) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458688525) (lf 1022425976996937748) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941709) (lf 6051207677487115059220) (lf 1941709) (lf 1941709))) (node (node (lf 12147925139) (lf 810734803271188510) (lf 12147925139) (lf 12147925139)) (node (lf 31339772796967) (lf 9150422829054728552500) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832787653) (lf 1130511269615927332) (lf 14832787653) (lf 14832787653)) (node (lf 2023543) (lf 7674566193072293806102) (lf 2023543) (lf 2023543))) (node (node (lf 52229017165851) (lf 117656670355510) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905971885) (lf 119859250413626) (lf 139100905971885) (lf 139100905971885)) (node (lf 51133398278171) (lf 1022424880303865918) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162371) (lf 999903577189629978) (lf 3162371) (lf 3162371)))) (node (node (node (lf 565253) (lf 3506487) (lf 999902477677985848) (lf 565253)) (node (lf 92370185240710) (lf 1026907583170396190) (lf 92370185240710) (lf 92370185240710)) (node (lf 15369609413) (lf 1130493675819008012) (lf 15369609413) (lf 15369609413)) (node (lf 66527500755045) (lf 6124994650483552600078) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171471) (lf 3359079) (lf 1171471) (lf 1171471)) (node (lf 25841409253391) (lf 1026919677798285358) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 1130507970141470742) (lf 130306155323533) (lf 130306155323533)) (node (lf 15839592624) (lf 7674566191972782178324) (lf 15839592624) (lf 15839592624))) (node (node (lf 963853893275631750) (lf 837764097616855084) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 66524279119913) (lf 138550545711156) (lf 66524279119913) (lf 66524279119913)) (node (lf 1098999269854576788) (lf 1022425978204897318) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2039929) (lf 855766396733685782) (lf 2039929) (lf 2039929))) (node (node (lf 52231030431759) (lf 1035930177937129530) (lf 52231030431759) (lf 52231030431759)) (node (lf 34638576148511) (lf 119859653066816) (lf 34638576148511) (lf 34638576148511)) (node (lf 191321265094732) (lf 1044959921408114758) (lf 191321265094732) (lf 191321265094732)) (node (lf 3178765) (lf 972865486348288032) (lf 3178765) (lf 3178765)))) (node (node (node (lf 335877) (lf 3547567) (lf 8117423179721670639676) (lf 335877)) (node (lf 11342766245) (lf 139648580960286) (lf 11342766245) (lf 11342766245)) (node (lf 7047028807) (lf 1022399588314824718) (lf 7047028807) (lf 7047028807)) (node (lf 16712016073) (lf 882783596853805070) (lf 16712016073) (lf 16712016073))) (node (node (lf 3288473613) (lf 3539307) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 1116998268757737518) (lf 12953460909) (lf 12953460909)) (node (lf 122059750981830) (lf 124807857881114) (lf 122059750981830) (lf 122059750981830)) (node (lf 2056437) (lf 882786895388934164) (lf 2056437) (lf 2056437))) (node (node (lf 14563877015) (lf 9060139054) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 1135012667535654966) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610110881943) (lf 1022435874480783408) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056315) (lf 8560145016600784257046) (lf 2056315) (lf 2056315))) (node (node (lf 999903581552427150) (lf 1026932874152804428) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139650863194270) (lf 9298140910026889052236) (lf 139650863194270) (lf 139650863194270)) (node (lf 14967070935) (lf 5534689831825006821388) (lf 14967070935) (lf 14967070935)) (node (lf 3293461) (lf 747687701855387684) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384581) (lf 3457357) (lf 8191327250706466537534) (lf 1384581)) (node (lf 837764100167843978) (lf 11543167020) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15638143177) (lf 1022438071222370318) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 6493992582353198022670) (lf 1941675) (lf 1941675))) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (node (lf 33538661834789) (lf 17046683694) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728595) (lf 1022424878290599968) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 747680004065935382) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832377997) (lf 98965106638900) (lf 14832377997) (lf 14832377997)) (node (lf 106115557187765) (lf 1035953265466703926) (lf 106115557187765) (lf 106115557187765)) (node (lf 66526426882121) (lf 127558583386168) (lf 66526426882121) (lf 66526426882121)) (node (lf 1139548161054572732) (lf 999887084514967578) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1335331) (lf 16643981319) (lf 1335331) (lf 1335331)) (node (lf 4362543137) (lf 126458467762266) (lf 4362543137) (lf 4362543137)) (node (lf 1892579) (lf 738667308461096972) (lf 1892579) (lf 1892579)) (node (lf 3277089) (lf 8191345250811324891172) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155655) (lf 3260709) (lf 882796790993584166) (lf 155655)) (node (lf 11476983971) (lf 16912539772) (lf 11476983971) (lf 11476983971)) (node (lf 106115691323553) (lf 9298194960918998990938) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139018789) (lf 7010510422517748121612) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1384601) (lf 3342673) (lf 8560226106682844512324) (lf 1384601)) (node (lf 33538393350157) (lf 9150422824656682041388) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 1022405086275698708) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 855761998687174670) (lf 1663147) (lf 1663147))) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 864790088797044788) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794259) (lf 1022438072430329888) (lf 1794259) (lf 1794259)) (node (lf 7852564533) (lf 882787994900316182) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832607373) (lf 1026919680013271092) (lf 14832607373) (lf 14832607373)) (node (lf 12685107381) (lf 8043645209526441345082) (lf 12685107381) (lf 12685107381)) (node (lf 12691900403601495359512) (lf 1022425979681292348) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 115457101795695841518534718) (lf 846773490995822618) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1204363) (lf 3211569) (lf 8560136023695180660784) (lf 1204363)) (node (lf 6641602578041397330052) (lf 1144052852743716988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 9298276032309361573990) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 8191237151226128269324) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9887797105876965343236) (lf 3490139) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 6936768500368374268044) (lf 136350985551916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59929625468941) (lf 1130491477466808342) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980484301) (lf 7231799298206673846292) (lf 16980484301) (lf 16980484301))) (node (node (lf 1237015) (lf 1026907585519583262) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 8486367063997741006900) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832836757) (lf 1022438072698765348) (lf 14832836757) (lf 14832836757)) (node (lf 8523800663) (lf 6936714444521079078934) (lf 8523800663) (lf 8523800663))) (node (node (lf 52229017165839) (lf 125353251864630) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738356244535) (lf 136351925076026) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608357357895706) (lf 1044959920871243838) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3416479) (lf 738678303577374752) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3277113) (lf 990899676335603768) (lf 1105927)) (node (lf 1384489) (lf 9297996769550045495326) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 846753702403866636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257893) (lf 7231799294908138962958) (lf 15638257893) (lf 15638257893))) (node (node (lf 9961448981879765196806) (lf 3539303) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 91277957943850287122137102) (lf 442414) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898132620) (lf 1022438071759241238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958563) (lf 738671706507608084) (lf 958563) (lf 958563))) (node (node (lf 2214797335) (lf 11543830572) (lf 2214797335) (lf 2214797335)) (node (lf 94300641436780481642561560) (lf 9371981916323250487348) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 65427317923927) (lf 1044959919260631078) (lf 65427317923927) (lf 65427317923927)) (node (lf 8120901689) (lf 7305757412386998288406) (lf 8120901689) (lf 8120901689))) (node (node (lf 105014166282383) (lf 12885991488) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638307647519) (lf 138551351017536) (lf 34638307647519) (lf 34638307647519)) (node (lf 16980353243) (lf 1044959922079203408) (lf 16980353243) (lf 16980353243)) (node (lf 3326221) (lf 8117414157129253093408) (lf 3326221) (lf 3326221)))) (node (node (node (lf 335897) (lf 3260741) (lf 8117504244514963456060) (lf 335897)) (node (lf 15637815465) (lf 1144008871808188460) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 1022408384407977998) (lf 7047094345) (lf 7047094345)) (node (lf 892971) (lf 6125039686479826386958) (lf 892971) (lf 892971))) (node (node (lf 9731956877) (lf 3424627) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 1026932871938015278) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1022407286104293408) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 1044916484390191124) (lf 2023651) (lf 2023651))) (node (node (lf 50031738740763) (lf 119855693643822) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548349) (lf 1135019264605519926) (lf 1548349) (lf 1548349)) (node (lf 118211661586583) (lf 124807186710584) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 8560262110191096102934) (lf 2072827) (lf 2072827))) (node (node (lf 1297071879269629976) (lf 14630469639) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 4362592313) (lf 139651667968076) (lf 4362592313) (lf 4362592313)) (node (lf 17114587351) (lf 6493929530858903093260) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 8191147092427720228900) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548875) (lf 3227943) (lf 8560136018197622521894) (lf 548875)) (node (lf 29140078338083) (lf 17046757502) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115624304800) (lf 138553766936676) (lf 106115624304800) (lf 106115624304800)) (node (lf 107598678076771388835266596) (lf 7674638245168773726220) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1138699) (lf 3490135) (lf 8191345279398627213400) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 7896071249239915102252) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1794251) (lf 1022413882368851988) (lf 1794251) (lf 1794251)) (node (lf 7315693645) (lf 8191201123528620867598) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 1135006070465806388) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134467) (lf 1022413883442593828) (lf 14430134467) (lf 14430134467)) (node (lf 16712114357) (lf 1044917583901573142) (lf 16712114357) (lf 16712114357))) (node (node (lf 120958896832652) (lf 1116991672560844852) (lf 120958896832652) (lf 120958896832652)) (node (lf 16980091067) (lf 112162668904506) (lf 16980091067) (lf 16980091067)) (node (lf 14564384921) (lf 1022435875286089788) (lf 14564384921) (lf 14564384921)) (node (lf 140204511576254) (lf 855787287454646298) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 1597587) (lf 3375413) (lf 8117504237917893689392) (lf 1597587)) (node (lf 8412526040113757855876) (lf 864777994169073694) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681079912863791333380) (lf 1022395190134030348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 8191345237617185357836) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11610988683) (lf 3318163) (lf 11610988683) (lf 11610988683)) (node (lf 8707709974640019669132) (lf 9298194935630231552044) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082885) (lf 1022413882503069718) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927727) (lf 8117243013746342936596) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546404981246148614) (lf 1134993976576671774) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 117659824472116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832672917) (lf 1130500274633703462) (lf 14832672917) (lf 14832672917)) (node (lf 7986667575) (lf 7010510428015306260502) (lf 7986667575) (lf 7986667575))) (node (node (lf 52228882915351) (lf 138547391594550) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738356211759) (lf 9150611983537613340730) (lf 35738356211759) (lf 35738356211759)) (node (lf 9224371956933029675210) (lf 1022438074846249028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 747685502832132128) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 3391803) (lf 1044949469739221048) (lf 581639)) (node (lf 7046766631) (lf 112160789856286) (lf 7046766631) (lf 7046766631)) (node (lf 15503777987) (lf 1022425976460066828) (lf 15503777987) (lf 15503777987)) (node (lf 15638257865) (lf 8191029986742780477454) (lf 15638257865) (lf 15638257865))) (node (node (lf 711647915559436422) (lf 3260777) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416622125) (lf 864793387331960878) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966989003) (lf 124805575901210) (lf 14966989003) (lf 14966989003)) (node (lf 974899) (lf 747678905762365460) (lf 974899) (lf 974899))) (node (node (lf 3825410069) (lf 1116987274514333740) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558541550665754) (lf 963872580610506806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 47834326425623) (lf 846773495223779376) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641238745) (lf 8191201127926667378710) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 122606218043535) (lf 1035933476337795136) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115691405471) (lf 9371972915721065496640) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 1044959923018727518) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 8560145022098342395936) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1106053) (lf 3211591) (lf 8560262131081817030716) (lf 1106053)) (node (lf 3959791659) (lf 8043591158634331406380) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 137998239203342) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 7010483402019495477262) (lf 811083) (lf 811083))) (node (node (lf 10805715085) (lf 3252619) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 1135024762163740718) (lf 12550840499) (lf 12550840499)) (node (lf 1513254010118275088) (lf 124805307629600) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2056403) (lf 7231979442191768993812) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426501148690) (lf 126452763508782) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 33539064504365) (lf 14630469686) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076798002144061571270) (lf 124807723647032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 87964688580634) (lf 2072701) (lf 2072701))) (node (node (lf 10805829785) (lf 15301910628) (lf 10805829785) (lf 10805829785)) (node (lf 35738222010401) (lf 9298140915524447191126) (lf 35738222010401) (lf 35738222010401)) (node (lf 1144036915530088606) (lf 792710503452590092) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3195163) (lf 936838887815708708) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 846773490995888176) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 1144039658604183652) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 139653412798566) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 882782497342423052) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9597722763) (lf 3227993) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 9371810775139363586092) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1022421578950361108) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 8191345238716696985614) (lf 7315497005) (lf 7315497005))) (node (node (lf 1243022086067363844) (lf 136348368306183) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1098977826827436180) (lf 8043618184630142189620) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832836819) (lf 1022421580024102948) (lf 14832836819) (lf 14832836819)) (node (lf 2007269) (lf 6936696430122569564182) (lf 2007269) (lf 2007269))) (node (node (lf 18144022454295) (lf 105562042269750) (lf 18144022454295) (lf 18144022454295)) (node (lf 12953559213) (lf 117660227125306) (lf 12953559213) (lf 12953559213)) (node (lf 16711884953) (lf 1022439173821022268) (lf 16711884953) (lf 16711884953)) (node (lf 8523817025) (lf 1044938474622779418) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 106501) (lf 3408183) (lf 936852081955274808) (lf 106501)) (node (lf 88858040197222780681601030) (lf 6862999530218191224862) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758931139) (lf 1022405085738827788) (lf 13758931139) (lf 13758931139)) (node (lf 1044962122311188646) (lf 666610813934665742) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 13758505101) (lf 3424613) (lf 13758505101) (lf 13758505101)) (node (lf 26941189316623) (lf 9372080991117006307372) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 1022420479572934678) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906513073) (lf 81367618764820) (lf 15906513073) (lf 15906513073))) (node (node (lf 118208171532435) (lf 810742499852582956) (lf 118208171532435) (lf 118208171532435)) (node (lf 66524279136309) (lf 125356405981236) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098999269854691476) (lf 1022420480646676518) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17114783975) (lf 7231916392896497319958) (lf 17114783975) (lf 17114783975))) (node (node (lf 34636696838159) (lf 12483338298) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823350956079) (lf 112163071557696) (lf 69823350956079) (lf 69823350956079)) (node (lf 1126021967331868874) (lf 1022435875957178438) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260681) (lf 846764694902865952) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1630343) (lf 3522875) (lf 7231979464182001549372) (lf 1630343)) (node (lf 3825606697) (lf 126454441230366) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 1022439170599796748) (lf 4899528773) (lf 4899528773)) (node (lf 15638241449) (lf 78069083881486) (lf 15638241449) (lf 15638241449))) (node (node (lf 3288473615) (lf 3391851) (lf 3288473615) (lf 3288473615)) (node (lf 11215908654132547092496) (lf 918839882200645678) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14966988943) (lf 124807186710554) (lf 14966988943) (lf 14966988943)) (node (lf 679987) (lf 6936768486617095995412) (lf 679987) (lf 679987))) (node (node (lf 5973155865) (lf 98964972404782) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559987) (lf 1135009369000722486) (lf 105016045559987) (lf 105016045559987)) (node (lf 103367511432038939215052822) (lf 1022424879364341808) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1121531563521933528) (lf 7969849206241004863510) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 999887088878010510) (lf 1144019867394883648) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 105565935583390) (lf 119860458373196) (lf 105565935583390) (lf 105565935583390)) (node (lf 69825364418591) (lf 6493893502061884063756) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195157) (lf 8560226086891635212320) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646727) (lf 3342663) (lf 8117504245614475083838) (lf 1646727)) (node (lf 11611234443) (lf 9371756731943835041836) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 1022431474152505358) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 8117288046444081840142) (lf 1941731) (lf 1941731))) (node (node (lf 14027071633) (lf 3219847) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 15301640238) (lf 12550824083) (lf 12550824083)) (node (lf 1712273) (lf 1130506871300915232) (lf 1712273) (lf 1712273)) (node (lf 1728691) (lf 8191210134026410508308) (lf 1728691) (lf 1728691))) (node (node (lf 12684894357) (lf 139646903238702) (lf 12684894357) (lf 12684894357)) (node (lf 68723839311925) (lf 16643981366) (lf 68723839311925) (lf 68723839311925)) (node (lf 9076798002144061472918) (lf 124809065988152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852565098911132447113276) (lf 936836688792256538) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12953329817) (lf 15436144742) (lf 12953329817) (lf 12953329817)) (node (lf 4362575905) (lf 138552827412566) (lf 4362575905) (lf 4362575905)) (node (lf 811075) (lf 8117288045344570212364) (lf 811075) (lf 811075)) (node (lf 3178785) (lf 7231970443788607258660) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 7674692308155511570480) (lf 1597573)) (node (lf 99517413531813) (lf 1144040758115811430) (lf 99517413531813) (lf 99517413531813)) (node (lf 97322144410151951708749891) (lf 9150621013826612281444) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003056068993060733092) (lf 1044912086343680012) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13624270987) (lf 3359067) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 117659287601196) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140421) (lf 1022431474555158548) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941677) (lf 6124994653782087483412) (lf 1941677) (lf 1941677))) (node (node (lf 12147957909) (lf 86870344515614) (lf 12147957909) (lf 12147957909)) (node (lf 31339772796951) (lf 9371783757939645825076) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832787605) (lf 1022425978070679588) (lf 14832787605) (lf 14832787605)) (node (lf 8523817079) (lf 7969714098252183502870) (lf 8523817079) (lf 8523817079))) (node (node (lf 18144022421519) (lf 119855693643830) (lf 18144022421519) (lf 18144022421519)) (node (lf 16980091061) (lf 9150566947541339553850) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905995) (lf 1022425979815510078) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195139) (lf 1044939574134423578) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1155205) (lf 3522871) (lf 1044938474622779448) (lf 1155205)) (node (lf 1035920284480454790) (lf 7084387480700872769566) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8412634141899923931268) (lf 1022408384273760268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282128667113555558440) (lf 6493929531958414721038) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 25840603766799) (lf 3408231) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770711055) (lf 1135006070465789998) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 1022424877619511318) (lf 130305886822541) (lf 130305886822541)) (node (lf 129757943038128) (lf 7969714097152671875092) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 963857191877664902) (lf 864785695381127212) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 66524279119897) (lf 139650057355316) (lf 66524279119897) (lf 66524279119897)) (node (lf 1761367) (lf 1022431475763118118) (lf 1761367) (lf 1761367)) (node (lf 8121131065) (lf 936831191234314262) (lf 8121131065) (lf 8121131065))) (node (node (lf 86441664369572614550765582) (lf 1116994971095728186) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 69823216705591) (lf 9298140903429819285568) (lf 69823216705591) (lf 69823216705591)) (node (lf 191323345494092) (lf 1022435876628267088) (lf 191323345494092) (lf 191323345494092)) (node (lf 3195149) (lf 990879885126205472) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598021) (lf 3424579) (lf 8191210156016643063868) (lf 598021)) (node (lf 11879653543) (lf 8486529181489698734110) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 124804099424270) (lf 5436416069) (lf 5436416069)) (node (lf 16712016041) (lf 936826793187557390) (lf 16712016041) (lf 16712016041))) (node (node (lf 5435957261) (lf 3285391) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 1135012667535654958) (lf 11879686289) (lf 11879686289)) (node (lf 114362766901390) (lf 124808529051674) (lf 114362766901390) (lf 114362766901390)) (node (lf 2007267) (lf 891794094777892884) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 102263507337262) (lf 10805780629) (lf 10805780629)) (node (lf 1126004373065261234) (lf 1144019866924613686) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804250415303) (lf 1022438073504071728) (lf 135804250415303) (lf 135804250415303)) (node (lf 1024123) (lf 7674728322658879438870) (lf 1024123) (lf 1024123))) (node (node (lf 1318945) (lf 1135019265344110668) (lf 1318945) (lf 1318945)) (node (lf 139650796044446) (lf 125358016593996) (lf 139650796044446) (lf 139650796044446)) (node (lf 140202699612375) (lf 5903624713299868942348) (lf 140202699612375) (lf 140202699612375)) (node (lf 3326229) (lf 6936723459416915230756) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646725) (lf 3178833) (lf 8560262132181328658494) (lf 1646725)) (node (lf 1417261) (lf 1135001672419295276) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1022439170734014478) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 6936714440123032567822) (lf 1859787) (lf 1859787))) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286629) (lf 1144039658134208558) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107619411) (lf 1022425977802244128) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 792716001010728982) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832607393) (lf 837768495663366196) (lf 14832607393) (lf 14832607393)) (node (lf 106115557187757) (lf 1117018059967332406) (lf 106115557187757) (lf 106115557187757)) (node (lf 66526426882073) (lf 855787289937690684) (lf 66526426882073) (lf 66526426882073)) (node (lf 1139548160517701820) (lf 846766893925957658) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2617548835) (lf 16644104312) (lf 2617548835) (lf 2617548835)) (node (lf 4362477601) (lf 136354072559706) (lf 4362477601) (lf 4362477601)) (node (lf 1859779) (lf 6936714439023520940044) (lf 1859779) (lf 1859779)) (node (lf 3293473) (lf 8560280132286187012132) (lf 3293473) (lf 3293473)))))))
set_option maxRecDepth 524288 in
private def p33173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x438e44a8d3391ee1f5a697cc030b762f9a44bc89711de0c7a3dfc7bf21c60b5a656c371150931a653b83711515279623085889183463c3d9431f8ff607b2159c4f70d72193432f863b0e061a342f987690eba16342cb808d00a6014402a91b712d626944fb86af0e5a08d43148c691a6634bc65688bf11820ae4159831f11fa23cc46b88e5121619d436c84ff0b3e1e1c4f251b78ed627a24aec2b712b946d607e812ca3671dac3b4918d97922ef42e88bbaa30b45d432f9183231a461436051b182ba04e2414d13f105146be3b58769235b307460085d117ed05c60b887bea30b1b9436e8755140e165c8c251ab85d60bb458751a991e620e28d3c707234b23cc47386d8a34723bc44b51a18fee467e47a87c8a33b225c8cdc8ef0ff5463637286dd231a1d528ccc06d0f6623dc3eb8112a32f1c9435684e109be173c22087872236189a8cac06d0f6623dc3eb8116a327456442951918ff607928c6c769231a3072446c72b0aa62234313518f91ee1efa8c6d1750d72193432f91830d0630542cb8a07011a03ac8c685cf09c14636503916d178e023457d82df15521c94356910d046a2de28c5d16d07b146260b180f50119461e1b98371126d460e37286dd0cba1aec23c8750a2ff03dc04651758dca1b743a949cd8dca1b743aa85970dba1b943a9865d0cbe1d548ba8c0f0ed2461c360917f14321e548c189cb139945fe171917ea30f1b7437287530cba197c4f789f1230b13dc04651838b2e0b8c8c0c9ef13e202328bfc76922ef45dc608517da15e20da4e6ca19011a1e544e647b780da1edc44c5179a2f21ed28bdc46502aa1624277889722f323bc441480591de201250cca17143202328bbc795178145d637286dd22dd45ce3b4876d07b545c6076808ca2df194c3a9516d85c60b84046516784de0dcc1a8509b8ece172c84d453d86a2459c2d545358a6a1b8429e516ba29e16d434485150a2609dc1398032a1530e2c85451698ec60bb40b390b90b4a459e42b885d115145963b487370f194536397914ca2c71d9c38985cb0ef1458607a81faa26b44d43c6488b91e6222a8afc0f90119457642e8856a2b720ec8acc8e11185442e33a910b10a544263b283bf2211455e16782c4a2ab1d9417683bd0699454e86488f8a2a31d941d39108a1ab1d941d5816722a20d3c33990d4a2a30eac84f514f8cfe1bcc2da514d82520cc28a5c6e305ea14cc21bc4370065452627884dea28f11dc04651458c761aea2e0c4890a0e17042da511f8eda425c1b1909905ea0bdc88f47ed91ea1fb28a1c7fd22831edc03650978eda1a1c13c827b212d44fe4778844a27b226c424c8af109144ee27f8554a27318c433047af8f5e205a89bc69d0d7544d6375835c91b3236433a511d8d3e123c34448fb8eda1bdc17a82f7223a16da3d3c7a711f544ce35580b90559227e483889ea2631ac4867512f8e2644b62e5877ca1831db486045778eda15da284c5090a1600ca895c26705c915de1ea878e8ae315dc3748570a253124424680328c5717d431551278bfa114439d8638a22f121488b51258e721e2a891c26104ba187211fc5fd0c0208fa43cc4ab220a21e436988d58f5e235433a48a78cea0b0c46b88fd103d1eae3d588a6a24323f4450511f892a44762498032890f122c2438032a237444448551198bfe1804019487d91c221f288bc6ab21c920962fd86a521c91eb63d68824a21b1d84136910c8f531d843c3890b0f5220e448487a7109e09c417690fb069a0fb419551158c52444e410911191e62302887c271058542868508674911b230c470888ca21b0edc16790fb8f0e43ec161510b91c22362884c2ed0699441e13882ed06a944162d184ab2207227c4838878a20321b446450ff913e241c47c50fd91c2208a87dc82311c2243287cc055047943de1a2806d108e1ede46f87b68637010c12e820104550c4618886e3063543d602a825f047943ce0a680ff0222079c878c7d702e323dc3fc416f82e2002c0b74107820e041437c50ef85de0d722b4c63108e215a2876c2010452089c875c719062943a61008228a1cf1c6c18a4fd38bf617fc21f4fd19fa23f4c22f8fd69fa3119c2318fd0a1cb1db413a8688897b00fc15284bd017515a602a8568a1c723dc4134569848200c422945658ad2159437c50e180ae11c4046480391ee200a86fc25d00aa080412050dd80aa097c12150db80da110c3d8886d91ea21b286cc75f21ae169c1a7889f0d961ebc47c8776a1af1d7c42688550f5e1eac47c88a70b4a169c36486650eed435636b85a8a1a709d41b150d18ece1a84388877aa19f1d8439483cb0f0d433623d808c8cc7198c3bb88f90f5e2134471834d0ce21b62331c6630cce1b641a690cb91ce23cc42850c7879e431a864c9071099425684a85b6a18f1db413a837f06c142ae2f987070d2242aa862c2ef0631430e2fd861aa1830d7c1b086e30cfa1e0285fc20d05960a3285ec2cb051d42ee092818ca173059c1aa45dd83ee087c046450d8ed614342ee848f0b5d42de3b5850d0bba123c2db50b5844a42ce2fd843d0c4142c648490af91fa213a856c2eb069942ae108860ea15309d41b050a78f9223d443f50a5891e14342db50a38cea2424850c8fd11ad427e3b1816706a142764838904a1371c4c3c050998b6a1bdc1b150978b6a425628985150065) (ReplayFast.packedGroup 6 0x1e40fd48b98d1a0ddc382875f008200fc3ae818b0b721ddc48088e1117218341088944909f280c02282b3008201bc00e804300fa044486588d70f06476c3ca89cb12c226d44c085f30d6209c41e1823d132e0f648e88729139e08d48088fe10c0e18a445f88fd109e44241b38310a3b7476c4c091df870e477602080430e1e43128edc79511af271c46b806f00fa007411e91d1008a0acc8ead1d5232701bc03e801d047a010c02289b112ee285c50f83d913860ebc2f986af0e5a08d48088fe106da09c43039151232618a246bd1d90e621e344b4806f00fa007411e91d1008a0acc03c80410086348c4c1870f05de0c641c2835905ca1a2435e847f0c7627d44f7868d0be61d7c357872d046a18a445f88fd11ae19d413689449a4701040218d2312f5476602080431326348e3878d22a197280c8de90caa3af1e0c03e806f003a08f4020804307b21e544b089b5132e273c1e191cf846a401476983031fc1432e037807d003a08f48e88045056601ec03c81112196460c39891cea30701f4037801d047a26c44eb8977142e1a1650f83af05d20ccc2f986af0e5a08d4342832b0c7620fc314885d118d432e037807d003a08f48e88111230647544d883d913ae25dc50f83af21954756398878b0f1a465e2f683d6a15b09c4856518380fa280c02282b300f204443ae82e5232e1cc43c5878d23061b028e9c96d12b634744995183a3060d642678688a32f465c50b51d18c9a1ccc31a51cf8f161e340e581faa39746cc11891bf85960b0a8dec795138d46ce32686bca32f1a34382875f008200fc4eb897712aa0ddc13682cf04220a3440e885d12061ddc2dc818aa31718ec8c2c70d0ea54186830860720ad460e020803f0311442e34685f30e0a1d7c01f80451386442c4bb827105d60d3423f884d120e22d447c860b0eee16e424c84c913c1442e4e1897704e20bac1a686af221545e60208043062d34761088d1c994f08446535175846a0ccc698517385f21be288ac76504e20eec1a64c3d85ba30f2865c23506664012804d15b18711d7601f80430eb9401e020804319d1371602080431a470bbc1c383189a3b1a442f9870706ea0ba4199860d1a070c1c67bc8b911c220ca678c26f06d64542674c3930621329e38385f30d220b3c13683750c1a0a34644c8b711e62062631c2dd18c531e631491930699318e021803f187b0e5c1584c3985d20ccc1954a3fa1fa214a4e6d0cb0db10b1e357872d046a445416348c184223452446c2491a8d2116460806c8f9301b446080ac8ebb09d41c582ae8ddf08447ef4685808601147ee90090c0e401a341c5eb0f15186e28385c30a750ace2fd870b0ca6186a088c11114060acc08887950ed2282a159c111007e010c02291750c762734342868305661ae415586ef099216e450189450d1a010402186f10dba0c5c3ae46ef93b2280c34780410086011431d86f10dde1b7429d85b9062e25143aec7030be61d744c1837b04221ddc8e6860c87d7238445c42b38222010401f8043008a273437886830dba1b0426289c705ba0c5c4ec803f008601144c189450422348c68e84a1187904468ba865f139a460c37286dd0e7a0acc36091bd23860fac3e483e105ba45b40a1875519e205740b08ca71912473c01c80fd022233a23e4c2b30dba1b948c191750cbe1b048c291bd23860fac681873d111a065451f875519e2165c04680d105be03c40758c791872318c17d80490122030c3e687c911de23d4422887f09da01ac034834698f31db48dc83a319ed28fe36e86e50cbe470c51f865f18f1338602488f50f92030a63cc6dd0dca470c67d87690eda1d542cb918a911b0fac36e86e5230645d432f82b30d8246f48e187690eda223463c83db19f531e636e86e50cbe470c51fc3e719e1223636e86e523061b048e1876922e633ec5e4876d17120f1452543eb939a45d415991bd0d82197c2f99183239646fc1f583fd111a28fc0ca876b0ed231e4075808d0b2646cc2f78dc498f331e40cc8ce0947f0ff4525815307fa197c3b49179147e2f228bcc64d0c761da43ae86830eda31e406a81eb0fee23d43e48049232e031a51fc76d01d602342c991b3171237140e98adb07863692446d183139a17cc8ba82b30d8246f48e591bf07d6054c1fe857b0c9a197c31d876b0ed21a0c0718a3f01d602342c991b317762f245de8bc309fe1ab4446844108b2137427685ef110a065446f87fd03d5189e3568626947f460c4e685f322ea0acc36091bd239646fc1f583fd0c9a18ec51f4d7589da07ac44288df0ff91ed647787b500d931be2768c45a2f201b21f5c64d0cbe18ec3b4876d1aea038c2cb808d01e203ac6228c6f0092024451f83eb1ada0f6c0ca80c30f9223d43fb887f03ca01a42764a3f8ed21d74341876d23a128be51783c3147d474656d919797922f0c5c483c3232d473e30186f10dba08bc3ebc393062904461818253068e210c47b87d70221473645b88f311fd472e15991bd0d82460c37286dd22da47262cb8754a38f16343aa51c58f2a29728e1d1890ea9470644987e191ea1f828dfc6e50dba1d52472c8fd11ca1b628dec6832377014402b84de856727348c2917523061b9436e82b30ea926f61b88373127126364de8371131946e65898a8106e229b2589c37306f62c4a8cdc1e523361f928dbc0e103d9)) (q (ReplayFast.packedGroup 6 0x1dfe3b3877e8ef71d9c3bd47798ece1de24cfc75f133d255e3af89568b831dac2e048c38086230a159c699056537963b5914e847f015411f4dd5808a3f4a691c16721ae427a3cec79d002d027e22c8c6e813b033c04e809f0d11347622985ff084a1be2674c6f9021a31e2287c68104f609e437c850f0a2200ca63cc6810cfe028488c4c63a002405c1928f34987b30f47db83fb1f6530f61fe83ff202d30261998d1d04223fb43128fdc942f1ab4314499f8ec61d945d049978e16264e329875093031a44108828c92ff30042ea8a5a92af1d8c3b08c08928717cc2fa8c20926f1c348e44931a1263ff43039088923b1cd42b986e10ea91d6e39a870d238d1d663ac86db0eb5246e24880cd014124562378475084d24160ae875491cf121427048c380ea0094115484d9ce23c6c0d58f7490733dec79081ab1ced208e27886c0870b13dc360406f870a01040218ce900dd1d7649d8933077624f2168c5f50d5e1cb4498423d929624ec499893d0bea1abc396823504e231e2037c983008a0acc4f78a0302220e1448282d1123a26d4037801d00fa20e411e8969104645d410880430eba3f8241cc11114060e1448282d1123a25a408889b5107226dc1e189b0907309b41088a030d2a1c141c289150ebe246a411c3bb0792270a168ca03070a044448289150ebe0114159806f003a01f41d282d1047a45d441c8957130e25fc4c585f304e20bb4411834c907301bc03e801d0222280c1c28905122a0b4411e9175074a1d7c02282b3107221344b689bb142209b485685f5104708d439686af10a6238441188c305862604314484d940604441c28905122a0b4441c869505d21c14037807d003a08f48ba83a50ebe010402285f3126e257c4b7826f069a1cb44268851120e23cc47c88e70eee1b642dc870d09fa14ea49bc11114060e14482891505a220e410886950e0a0e943af826d123726dc856884d120e265a41cc06f00fa007411e9175074a24143af8045056620e44b689bb1292284485682dd0bea08d439686af10a61af4470863b118618a241cc03f008620e461e8932907301bc03e801d047a45d41d289051072246c4a282dd0d7a18ec35887290be61d7c4db90ad10a623844fa88c3126308d4314483980de01f400e823d22ea2414398878b07a60ba41d2875f126242b442888f31072318c4a58919046a45342f38942926300fc0218c3d1279245601f804306ce205c8c3897f06f624f240bc2dd05610b46482891d13061a541d283e10ebe011415980350e7a1c144ca89a7122a256c13882eb215a17cc108884d120e22d440b882f0c1a183c14683070616096423182d1123f053c87b47af8f5e213248ec03f008630f44a2491b808a0acc50b895505ba1af48d9863b2216287a482d1df00de01f400e823d22ea010c01f8d23008a0acc48289b51342246c48e837b12ae264c4c583c9046a3f841448e06923b0104021893312aa24dc4a583c9046a3f841828ed2923701bc03e801d047a00fc0218045123a247c394891b12ae261c4c586b104da0f242f9823520223f847038607050a18a488982c2923701bc03e801d047a0104021891b12da28441e491ce9237084448d83c912d1247e02189771326285c50f8211123d2476499895512960f2411a83812015246e02183811fe92416037807d003a01ec11e9175008600fc691875f008a0acc03c801b00320e941e883cf019e04e449889050e52246c4a2837b12ae24744c586b104da08d44cf8f251cf637ec0dc828721f5267e13686b105060a2487d8de50372375248dc045056627bc03e801d00de01ec021803f1a4608f48ba83cf003604e44a28983003201e403783cf019e010c108891b219627d411a8968933b17cc45a860d125318ec3a9491b879e010c48d8929123f08d41c08fde920b010c01f8d2307a20f3c498875f134e25ec4ad893b123e26a434687030d620dec13682110e4a0e944cb8907120a1e1c2e785d70baa2674852899e9263006c03d806f0272006403c80cf00fa007411e804312ee264c50b89b11262255450f837b042208d486551758bfa4742865cfdf1e4a39ec202819f1f49348e16e8275055526d6398878c932f17cc45a88170c1a0a344c0c63b11af0b2c35e48b99fd23c9c1928fde909f0c1c146881b906617c6470881a870b280c02282b30082010c088884f0dbe1bd41c285f111720c5c4c048b98dce17f445c878d0f2a464a45cc6e707b20f5c3c581cb00de01f411f85fd219625a44d0875d846a27d22f8c385109e17f45018045056604442f891d723a917c638286e70ebe272c4b089b50d1a0dc42f8877711f2241c42690ad074a0f0c3c689d68be31bcc36f8041008a16e429d438580de01f4427823f0bfa01e401f80430be225844e7875d130247741c2899705ca24fc11a8d2d187e0a14686475d909e17f42f889cf12c201bc03e823f0082010c4cb82351a6232341818d0c8be3213c3738681140604442f8879523b21e341ea88d70eba22e48ef89568ebb00fc021836706f247743ae48b980de01f411f85fd1a4622e48658235070e262a865cceb07fa34c245cc5fd1a6e477411a898a8ebb0abc49b45f1909e280c08887950dce1b7c3a9863b008a0acc3ae91d30dbe1b9c03e8045056617f48c1878d07aa235c3a9863b00de08fc2f888b9134e45d450848d780f6) (ReplayFast.packedGroup 6 0x1cbc915522d8d520e343bd522b866648a6174832ca44f04a4196509f84e2427a912c20d08521882589c6b11625488e39d84510c65488610887070c19487e17491a4a43b19cc1aa521b86e22382622c37f1889486638a877a91e70f441c191db11e61dea90bc715072a1dea90ac3c104e223aa909c16706a548461088306a41f1c343aa520d844a0c628f6c38723d9482e09290e6a41308c419751f985da0ef48fc5207a2521a22287c50f06c5481633785a2a3e31c1434a91f0a40718ec1685201812e00ca8ffc7310e1d47f63498776a1ff1a4c87f470f8e1e1d528fdc159027147e645487ab22ba243c475866d219d47de11a82c2a3eb1ca445187ab234a243c33490cea237446c16851f38e5a08d4168915ba2b60caa8f8c37b0eed47be2fa872d234947b6177835ea3d71c6c0928538a3d309ec1b050b58e2e42d28f3c26f06e645528a1d14303c547963da87cca3c70bb48a651e18d0e0ab289dc1290e5e44ea8efc2ed069d47760ae813e920f13fc1388906906b20d436c48f38cfa23ca8edc6db0f19476611a900aa3af082401951d58e36049429b482990520b5a8e9c2ef0629244e1c589129d2b3d940cf8e94a3a3056c09c51cf844a1a9431051c986d609bc1a84c4584ea0d72275cc4509d512b605184aca36b09e48d8c27b0a11086e10d82a8a35f114426e519386fa381a8c1c7370f1545ee35580b9098d45ae31d8750a2d30e0488f4437824a0bc421b853aa2cf223c46d514f8e6e11bc23e8632a297098487c5135885a21ac03642fd85fa1832897c7ab11b544b638685950ea944962bd874aa2470e1c1b148a19116228a42bc3c510ae2282848c6a3212144363d9882d05a941563a3874320a91a9e3539050a1ff43fc3bb510b8f3e1f2a883c70f06294416395890d1216456444586270aa618ec2bd8758a1f71a8c38b9091887a430a353c745212117362e686a70efd43be35385cd0ef143b627f85bb21d3120c2d150d384ae43da865c263045d42e63d9882d05ad42b63468776a15309c41aa50a58e621e2a84cc42108a5425685088be933b1c1c4ce423d8eba08f2849c2f7229521e63b18878813f013c04f47c9806e1f22808c76b22d514f63b2853c96271d8487d4a178ec644123d4c3c30f51244e3b690d28cc71d7c331409d80a20272483c3bd22d123f63b5909491ef010c87642c78bea0b1a47ac0e322f523ce3b4913491e31ac488648ef88ca13b2476c76d213123ae3b290b891d317d450b48e386f22c4a470c7652159237e02591b48c4f17d431346838ed21a0a40bc69f102d23663b391ae919f1d948b348cd8776441a1a8c76506a1182e2f9860a842b00ec10a42178076085a109c03b042510be01e842e885b00f42164431807a10c2054c037015102ae01b80aa814b00dc05240a7806e029a056c037015904be025812e825b012c096412b809604aa08ac0390229030602480c0818b012406240c38092030a064c0490191031e02480c68473013411c423b809a08ea11bc04d046d045e01c8116886700f4219421980760862089c039022511160278444888f013c2234443809e110a225c04f0895112602784488c5317d431447bb920e1eea45ec90711791e8646f87a090cf237c433481191be2042403c8df100d1f0e46f87c29167237c467482b91be20aa3e7c8df0f9d221646f888490e7237c439487191de2332432c8ef10c9203e477880e8fcb23bc3f247d991de1f6242ec8ef10e120fe42e883e906b217441a481d90ba2072447c8b3111d1fd645987f491a7238446c441f91e6107a45bc8f311e120c64798830916323cc45b485990b222c2455c859115521ae42c886a91a32164469489d90b22272443c859110d21de42c8876915f22bc468482d915e20b2409c8af10252026457880891bb22bc489479f91ee1e7a431c8f710c51fbe47b87ee8f3b23d43ce480b91ea202a36cc8ed0db1236e47586d890bf23a436c47bb91c61b6233ac8dd0ce91ee646d8674883f217c20f406d8f7601b23d9c7b900d91ec63d9806c8f4b1ec403640178f4a005a3d0c7a1002d1e8e3d180168f3f1e7c00b485790ae21744888786914317541e28167069e1b5c3b083510ce61b3c3368787121223f445085aa869b1d941a643558eca0d521a7c765069d0d4e3b283528eef1d7c3bb47878ec21e1a2d3c7630b4d16ae3b185aa8b471d8c2d145a58ec616922d4c7630b5118362f9860c8c1f17cc30749158bfe24527fec053236126d63b489b491cf13c447348238d3a208a088c76702213fb63b690a89fbb1d9c8964fd38ed244927bac25d21f13c6e3b3912e9ce317ec8914e078eda43ba6fdc25d21d115a61308568897b03cc25e424180aa0902122c0550489114e02b84528f1b1da43c6478f8ed21e3a3c5c7690f151e463b48790848701541214229808608a22d9c76b0b6516c63b585b086cb1db41b245b78ed616da2d7c76b0b5d16d63b585b48efb1d9c3be420b8c02082a213c5ff084d18e62fe86388277014c09d413d80a604f20a0c053028104fe029813e819f014406740bb807e02ea09cc053027118762fd861c8c3f17ec30f46378bfa18da31ac5fd0c6918ce2fe8632844f010c113422f808608ba115c043045508b6021822c887f011421f435d8eda0d721afc76d06bd0d863b6836086c71db41b146218bf618823c0c7670f01))) (q (q (ReplayFast.packedGroup 6 0x30a9dbc0e301b239aa98fc25d263d4ed60d582b701814ece0d5924aa33300e48cc53b1807205442329198a75f105c31284448153024425080a8a75b1c4c3be53ab807e03bc04653a989a21a229d3c101094a024c932816d00c21fcc3e180a6a74b115c20b8443085a218c43753a386d20ea447053a18bce3f4a9cfc0ff258d4a062a5812c896303cc258809b017502ae055928124854e7607f939b860604529aec24d26b946760f2919d0b014e660ae855d02754e5e0ff8813109220241098237059e0d029cac1470202065c8cd812aa72703fc0a893918226438c2c0538f891e16d29c6c24903fe085a9c5c5050b1a1c3429c527d828a03f40d7927ca7131a74264538783ca43c408950cd81f243329c2c03d08c245029c1c09501814e0635486df07421dea9bfc54b19954df69be8d4d07f2359a9bec3ef07e6352292cc0d524b14dd63409374a6f72e241df83ad16b54de69af8d111ace0c14648537781aa31da9bac2af26c20ab29b9c301029e04529b8c14526df03f4095535d86420d029acd3591b66117c6e3488da6ba2234695536d860a490a9b5c7db02254da60739367812e033a9b2c0db26c7024c05253618bf6180492e535fa6be325417f8c8aa6bf0c041818d14a6bb09541278d0ca6b700f401d8d1aa6b3119c2318daaa6af036c0718c50a50f34cc9434d63a6ae358c1258d46a6af09641278d2ca66711bc999534f81b6024c9a75355856e32029a9c59b198d470609691c10b014d4606d8093032e4d3e052817182e207929a6c7e102554d2e19c8b0ca693432441753478c0e33f29a2c14702594d0e43387e6a683013c0258cc0a67f1b9c379857509a615ca99dd33b267b1d0c3a28d76a67735f43a38dc8a673032c27053378ce616a2877c5fb0c0209941154dd5a1de375299ac8af0f654cce2fe85ff0ab6114a804c72d075e0b4411a9008896b12d4239843ea66334ac65083031af94cbe68886071add4cb66838d7907f2357a995d32b19de0fec676532b87fa0ffc6a4532984be0902993c6df0ef10d3e454915d069d4c962e88b96a27311c489c47b78f6e1602991c15d0ac204f289cc261227115b643388988acf159c2b686f8a6431fec0f5531f8402089a877c71321dd4c7617a827906b94c6e31c914b0c654c66310826521854c5e35582aea62b1cc498053139c4a3fec1429024a62303c407c84c4a61f1adc344530d91f64c2c1b248fb8dee23ea985c68704f209ec47e5309811a197c3ac51af890a13c48d752f7a2ea46cc983825f25ed4c1e32686baa4330e2490c50ffa1da16ec87f4835842220d2982d16d0d854c0e3848fdca6030f443c652fd88a2488c97e85790c723ff413092ff805a43e247dc5b7092a23ea97ec4510e7615ba18fc7b5063d4bee214860aa4d309cc13b9268a1671c5c85952f984c60b9297bc0f905c94bd632386baa5e7234c42f4835a4b60ba441a52f184ca08ba977c2e90f754bb623b843e8d8b1b1436486fb111615542bd8754a44b21f42f884a9244a0a32975c26f06994ba621e82b2a3631bdc96691b106c542d635590b4861f0c3c29a50918b9210f484885350a7611f4973c5050b314b960b192e381ee07ea970c2f302320c5296fc5070b86475296ec65f00de023296dc74f0e9a1be296cc30304254b5e09e92d58216042437c52d388864b4643b87d2a59f070406744cb81fa0452261c4cb0cf6130a966c2f504f20d8a965c11506824b2642487dca58f115c20b8113254610b2962c62504714b0e352861c9107038c44184e8a583065406752bf806e037c3d252bd8c2212dc21f455f8c5a157c22952bb81b600dc02580fd23314ae633e8687098d225e359868880cf01ac0338063112e160295bc6990cc14ad638c8620a56721dc3f55293882e10b25acc3a9075e2d62400d29310014ac6216886b0f8d4abe0438598802304ac0088236a55b1c343988752a5574a8c08952a98a0e4a9e2e185b0a54b172429b52a390d61f7a950c1630b31338604a8ce0a53f11743da529d82a203f42a5812ea5370184031874906854a662cc870d0e661be294bc5190a521be2946c14501fa06e4089928d01854a568ac885ea527202c11c529181ce494a947c1b32496044c946c7d90f994a2e07e8112a513081411546158c2a08aa943c11500160292942d27304254a0e1fd8346a50320243e2527f81fe044a93ec8df24f71f8c93ccd33022549de2cd9264a4eb01a40358217022e49ce40487dca4e30c940ff823aa4c70244931526f81761a9434482970c3949b63c98bc6a4d7045491f812ca4d30bcc019526781220312931c0c324c61f2a932c10102da04b43f287f0a4c7463c0535261891e178c2db525f84ea244c1c582ef05ea0ab4157925d84c608aa92dc2e906660c1a92cc19f028e492c08087cd0fca04b292bc1ff042e08ec30186230cc1451e0229146a4ab11940718c6ea4a7025c05d52518ba22fea927c72f05da198a926c1010255492e04a80c2a4931f9409544eb849213aa923c7b3115e1912922c8590fd50b1613882c4a13311ac84c524383fe084a14dc29b045146e607582e491c746e4471836d06ee29aa916c275245a1b8c1b1524182b604fa91fcd330fc548f61e6923b8d621e1a91cc1ab1cdd48de38a838905de1dec33e8362a45f0ec4917523587a20e04919c35f24631bac3c6522f8252) (ReplayFast.packedGroup 6 0x117c80f84d3204a11c48758fb3034601940a29386a1d7058c07b93c881534a7480e9411203611c476b8145009600e4a068023005a50bca18808101a21e943da87e10f8218c47d993ab01ee03a4705901f1d0602a413f822704520bcc8755431828a012c01c940d00364384a1987e728624502a19c1631f6618c6238812701f600bca1990250ab6114c26d86311d06318ca04812aa867049c0d193bf025614fc2b48c62a863058c9fbd3f71f6550be94e901d28223b5c0a2804b024e503407d801b285e43840b29199286205f429a5431a7f2382aa17c1450096503407d942d81a246629fbc0e301aa4fdaa15c0df203d4a769a1929d284f049c01690f918c54d0e22b941120354a7676b8145009600e4a06929d204211f4a08901b082e509c2a89025285601b443593430c0610c29a1c02d268550ae011801b01a202340b18fb32853038c06a93f1203d509e20b80fb025e50963f3887308855046016861726875084115529d828a03ec016929d0fc634cc9a1901b0c2e50441155343a53a1f8c69981452686132c30182fb04554d0e20b929d268610c2a11c1632755508617990e6a83f152c2c0456d8ada1602853d0a709d950763188240a8374ecc7c35419913a1602a0bc1131dad50562388452a82711f42cc541185f60452a06d40d202d22562c292791129503e29f8545027e0714812540d848e00b412690f92001502e1f081faa81306647c3540582f25014811540781be1284053540582ea382c7c380df2807128ca00c093014d4ffe3e3888709dd4ff69f78ed6a4c71ce42f38790a337116422147f38b36294a3f8ca5d14b61e4c52c461f828e065c8cd812c8a4b14947c387f11e6a04043f9861f035606bc741902501d2405c0a484d7203e498c06753fb8b864fa628385b4a4c7023c04b8e0b01be248405387c10f8e1f6444381131dae14ac9f4901a8c3f149430f80d101ee03a4077901f1d06382c93189218946128481185232035187e3f98f870fe23cd4080852502c607ec9d392a10e1a248481393fb202e318c3a986eb0e66437c7f2831314720c0c76b852b2036187c3038a54a7f71cf41f090170292096c095834510921fa2490c52502c61fcc0fd93a725421cf41f08f870fe23cd40809017029224849b7812b1dae1fa43f181750a4e14ac424918f1c16408c80d83450126018c9e3492198c60154130892101194e9e23e84790d851fce3f88f350a4a1fcc81281cb20324e9c7c385250fe640940e48e83032a1fc479a810126de3b5c0ba85270a56382c811901b27ab034c2529262a6df051493d936e8fe714940ca8f870fe23cd408087f302f205f476b8e0b028a024c08987d50fc24dbc9d39019038e4f5474147f38a4a06547c387f11e6a0404811859b0fe605d476b814502261f543f087ed26de05b404a8e83038e40649d3c323202d1fce7c390230b361fc479a81011c160644049852b02da406c3f993a70f8615449e3901d27f3037c06993f7a03e135474147f18a4a058c3f881750a4e14ac08d8e0b2046406c09d84a5032a070474193ed81a6498a3f8cf870a4a058c76b93ed1c1605f481187f1027d4fd624f92c6a7e7033c74147f181fe06540e281c1204a3a0c2cd809502da4fcc3f853ed9f0e3b5c07f852527da06540e08e8301a6492c3e693f38fb2044c9f7c14f202d4fb60b1813ea7d7135c74193dd81224f5e06980c2a7ab034c94652538ca61a6435e45259f66494c0ca93d7204a149476b811b27323cd40cb8f868a4b043c0c68fb324a64f5c81281950a4a170c2f78f8727ae40940ca8d4d1aa2065c0cd8f3520321e240ae92d50275494e7d993d527ba149c76b925327d61fe40f253eb9a664ef47c352538a46406c2938ed70a2e17242928d4d1aa2034403280db01c60354705901f1d0600fc23c8051012e494c7c3869f277a135c26884d50faa1f6c8128689203a109c4368867052e09cc20b93e51fca00cc06784311e6a04c430392d50b321d3481353dd9f66408c9f6902527ba40640c6851b1f0e16c42cd901708160f945de53dd9f664fb49ee80e301aa407c741818d204a408c0b0851b27c23e1c2d88f350b362fac2a893daa7bb3ecc81193ed27aa07943fe8885031a058428d852b0236406c09e93dd27d6407a9eecf35009605840208fb3204640940f2847927de382c0798f870b62166c52993dd03ad4fbe3fc918f094a029c0488e8301da4f729f6cfb327aa3ecc9f6901f27de03549f8c4d71d054fbe9f6901f1f6607943fb919f1f0e135c9258e82a7db408c7d980e303ca1ff4442818d0a56406c9f5c49f27d3117c27453e781fa4e1a9f2c4d5203a4f8e20b855108854f8608181cd02754f7e13290e0a7bb00f43fd8051011a091c3da845727b7135480e53d984c2409a9ebc19d1f0d4f2e8c7886327954f560a99016a7a7141c2d853d188f216629e7c0d50f9a4f360cc924aa7971294216800f014d4a7e027929ea793006c011808ca593081417c5287a31e4a1a958d2c9022d004e009800b094a4ac405353c7894a029a9e2c04b032e450a211c423087d4f0e39a873308a54f065ef8bfb0b76303a9dfc1a32689225e07984b9277600ac21180bb052e225a04fc2530076054c071809ea77b053493f409b8132026c3444007807207b43fc87fb1a661ed40038112a27b162489e8346a777185c21f53b9834e)) (q (ReplayFast.packedGroup 6 0x406c2218631001e49dc811464989ae4f9481246318a5e4ef476b461381f6038c30f458381aa159e07d861e82e305c405340238236008a2b2c46f0119156e22a846708b2409c80e8d4d1aa2117c232901b204214a42af86f8890304b43f1918f280910ce9678e82815306c406140238152409c011902108d24ff476b80fb02261f7c44e87430b11064e43b806c8263134c26d901f01b23a0a011c0a9204e064c80f846700463ecc0718131203a11bc9fe8ed7007250342408f3502ba3e1c9e484331d060124a0491e524951206071940d01f6012c8cc443381ce062220fd1410ffa07920c9c131203a135401193fd0152409c7418f871f6603540248ed7007250340c68523279e406c23187b482634ff405490271dae503407d804f08ba064c80f847902623cd40ae942d279104c60138ed700463ecc0c9901f27fa03ec0168d4d1aa2107c09880db284e0354705812b1d061f8c80b8d33022a0bec1818fe5097a089c14b93a88263008c7d98193203e107c76b80a9204e117402793fd00725034098441f83465024145d3f12049064e9fe80a9204e3b5c01c940d00463ecc071929f0ff6008c7d980e327fa30f40f641318f4a1f8407d812b009e5034054902708ba4ff476b803922821f6c0118fb301f604548a18333202d008e9fe80a9204e3b5ca0680230036058c0b9901f08ce04c479a804b0326407414593ab011a382c06880e9257e3a0c8cf941a851703ec23a901b286a119ca0680fb2331064e0988f35009602a48138173203e119c0b193fd1dae00e4a068023003611bc04680d122821f6c93f8f868263058c0178d4d1aa2042c0848131203a11bc94c41318152409c0b9901f08ce058c9fe8ed7281a03ec011801b009e04c480d8475285a0232098c04f1f0e119c01c940d0262382c04980df108a501a098cf8702624e7a0b9c47921d504c624f943081533b5c0118173015205340a88fb305624082054c173285e02a47f28ed70072503407d80230036064c098902108fa0ac47d9828b011a166406880e701e614fc741901f281249ec46f8f350ac23e1c80e809508b24794061428b88fa503407d802d02ba405c18181150faa1f6c405880721f2400463192568263064c0b9942f1dae503407d801b02261f543ed880b10ce120409884970516406c2309385252610cc216901d0c06005423890e122721984800862304764fdc0ad8c6282633b5ca178173090203ec08987db100e15eca068131203e4ec40718fb302fa408c20f847108ee40749fa901a883f05cc013817d017602a420f8534826302a40b98ed7285e120401380bb01f6044c3ed88070af6503423d93c9083e406c9c280270046006c01685090a6a14e40be86e31f66043406a813127e5107e017843f0c06107a240d40d01f6034407993b1203d107e7f2940d04fe085497f81ff20010a2e07d81130fbe2274a17940d004612e480f93b108ca036406880e31d0616048a38fb302b63cd42a4854b204a136c80e41938e7a05cc0548fe51dae503407d802302261f74424819320420ac461e901706060d1a0c9c0fb1dae044c3ef889d0e7a05cc0178193203611dc2c4858308b6119429f901d203e505425c8649087d064e76b80fb02261f7c44e873d13c905ce76b942f1c1605cc145902102a2120407d81130fb65034017841f03264ec49c2901f2036184c280c4f1087d064e9e4902102a2036c06f80d31f66407c0c98e828903503407d845508f650ac8cc441f81f6054408987db285e503401780d127624e1480f901b0c2613ec21f428ba85e503407d8023003611f43a7852920360a2c79a814502261f543f0841f011a1664068853f2332115c22f901d203e156c8759025277e3eca20fc145281a058ca198fb3203a115c95d428b88fa50bca0680fb0046006c0ae808d01a24fbc8cc8457203a0a062b0859882e73b5c9f78e0b1dae03ec011801b022605cc06880db01be034c7d9901f1d0611ec875808d2042064e0ad93db1e6a1f543f080fb004e4b0494041739c1603ec76b81130fb61f0c3ea87ed0fc250bc0548fe5007250340138023003600b40178d4b1a9a35448cc8455253a125c0c9857b2762118422d901f2036407421f85090a6e18442dc856525aa3cd47c3941d0126400405281ff05160a043d084810952489443d8853083e1404281812d025e45540b945659a9a3544375862d08a6159c2b284d51e6a409474180912519064e76b8e0b253a50bc07d940d2332115408987d50fc24084318901b1242148c80f90eb032518c622a802f1a9a354422b845f203a407c2af90eb25aa3ecc3188f34a687125c22a8603085610fc80d529d81f6044c3ed87c3014e024c7c342b188fa508a153c2a70cfa0ac2054ced701523cd49f7942f26863ecc0ad929d281a03ec011801b2822466480d80d1011a438423d901d203e50d696380df093e382ca18c17d204550be0169430a6873b5c0548f35029a4a74a0680fb004e008c00d802d285e4d0c80f847b011a04c4a18919901aa4fcaa18c04f009a4074a0e9000a6874a747c38ed701c60534a0680fb268550be76b8f87029a4a74a0680fb01a24d0e8cc9387009e01240ce901d1d06136c812529d81523cd4084810b005e35346a8845526864074a08901b08c240840ae92998ac24a6422940a99dae4a7480e9411203602a4230902101f6) (q (ReplayFast.packedGroup 6 0x21ec72181c7019d21ee03282b7012a031204cc0570d1202648eb47cf9e9211947a585230f9d210617880328f9f4ae465c8cb70c5918662108057008a115465c8cb710f618647a4846508ce3d2c7a893bb0c2e09942af92970a56148c1029411257208a424386ab0d111866278842108aa4eec42087ce896f12dc30c843e9083134c7a7887b1bd214ac4208ea2924306cc061484180d2019426a8e43012221043ea919f018606cc781487b8842115465c8cb710f63d2407984b9087e4eec38b8619099a026c937487b8842015c0228455197232dc23284671e963d4429593bb0c2e09942af9411252e081411480b30065210693f8f028f9f3d2c2348f508c5b121434e868889531a4c24185bb0951184e0ad917e8c130bb4198917d069916162b6842c8a4b1a7447384bd81d60272219c6e10dd21d5220cc3991e350c768cf87e10186002c09542c18c9a1d6215ec21d04150a5e34e82670d72451c260428b81fa4dba09bc45f27c504c60a2928a804722642c340158046408400a853f0a49008e011845b026e4072011c0150c260a2c79a81031dae008c043940d01f604c480e804f0a8a40948cc9429281e3eca098c1310046184c1458f3502063b5ca0680fb022646643ef804d113a40042c48261202e1d24813413180460a2c79a8083004e04c480f80e301b210cc7d94131805e008c04580150a7e4fe4705828b1e6a04c481285410a8e114c311861302063b5c084940d01f6009c0168d4d1aa2133426a8e83057a409c160825d097a405c32481130d121d2436d87db052e0c54459822d0c061902160c01505163cd409890250a8e150415e902701aa3ecc7c381b3012a008c29f861302063b5c043940d01f63f9480b813f0e920c0c0e1811520321f543ee919f1092032494d83af068d0af6017828b1e6a04c48128f870366025402c80230116005429f84530c46184c0818ed70072503407d8d4f1a9635346a8826104ca18b48008fe5202e4b540ff83030df6045443d87d50fb6406c8cf880b0f3a201c064823b08324e3416082bd063a182497944498e8e161200ac4492042005480e81370c260a2c79a81031dae03ec9c8455b8d321872224c015203a0a2c79a8023010e022c0178d4d1aa215842cc93c30e1a4b5209bc28b1e6a04240118087011600bc6a68d51026e409c23484632042406c2b0859927864a5a09bc02f05163cd408581090ab6407c032861302063b5c7c380230106503407d802704c209948008fe5202e0c0c09b9021022a1f6c3e1880724864e3413f934328021184705901b050312e405d413785163cd4084810b0046021c0458d4d1aa24b6c140401585163cd4084810b0046021c0458d4d1aa2005422d845708ba408480d902725b614a42cc856325a900561458f3502063b5c01187cf2002405c12e8fe506060984813804f0c2600e47c38109010e50346a68d51273a1f543ed87df10da201c8a0889d0892110c00a8417042e406c31e887b1d0604dc2c2813f2042158c94b47cf8046020c01387cf1d06033c09bc28b1e6a04dc0e08fb30c260a2c79a81031dae3e1c29290210b02438c9de47cf85163cd430981031dae03ec42080150f9e110a420c04f0c260a2c79a81031dae00e47c38023281a210422484430c4a105c813901b04ca3f9480b830310f645043ed939c90f7184c1458f3502063b5c0118083281a03ec01380d901a6407c70584b90176045413f928490830a2c79a861302063b5c07d87cfa4f221ba309c28b1e6a040c9fe428b8c260a2a2b3c84b068d0a2e145853f0ace149481046498c6a114a2b3c5671f0d18c604889208acf0a2c2a490250a96407401184d3203e119426d8e830262012c093940d01f606ac92587cd0fca1ed4095803b1fca0974631428b8516405a240c6a321650a2e3189021029612042b38fb301f6192476b817902ea3e1c8118e0b01260a2c09692650fce166c3e793eb20490a2e0d581af0515192631890210296049c01180fb02261f543f0812f0c92318c3a493d88c93192431890210296159c7d981270046021c041940d01f604b4097819518c609747f2830328160d1a324c6312042052c093802301f6210442587e1113a04bc6318261204e11a43a485868c63049c011940d01f6405c0a4887b07c227947418c3d18c6098481387450c920d1c42087e10c6204b2324c023024e30f4631825d1fca405c1818648987b405c0a480fb025e1f8c699811b282d279643d85671f66008c041802703e6033a43dd0170292159c7d981270046021c04180fb03f614940ca8f87025a1f8c3f38d330f9e21ec4f281c9204a30f4705809324ca166c8118179282d30f68128f870ace3ecc0ba927d1dad27962f481dc9243034c053487b832a071c0e58e83204a0254932859b204605f49eb8e0a8c93046c76b4481a03e1204309c149202d12063098ed70ace3ecc07d864909011d3e14b86888c6306ac7c346138072012c011940d01f621ec309874f22821f8c2338d33204e09947f2939b202d184e7c380d91d06037c70585671f6603ec318812d0fd6216430981c9204a50c42cd85d88c6303643188e8290f71f9c3a7c8df0c933e1c0ca80230106009c0d593f28c630654309c0230106160e01380ce8acf3e1c0a380fb032e4d143f187e71a6621cc2c18e830c26407c2b3806509ae13543249025203a) (ReplayFast.packedGroup 6 0x4d2a9cdc3a9146942fe85f861ca72f22b42ed53918cfe1be29c3c6710daa0d329c2c5472349448e1779122a44f1cbc91353758e6618ca408c8110ff94dbe02a80570c7108de11b88110fcd05c604980db02e14c662fa9318a2e700bc0189172a6db444416853518146062270cc76505da33c439789cc91ef23dc1884e179c32127c70b534390a216a4992c66f23494c6639591a4a2270b0c8898628a62f1cdc31a530b82523d0297fc765114622a48d2915d0ce20d5229ec1670a79220e3da8882a5eb010c01f82a6a41b1214263504b8e32483270ed04b0942387290fc723243d4bce043808105c94bae07880ba9e3f3c7c0dc8e749cef39dc79081b91fb537a66f48fc11e2a06e47354de99bd23d040d38e40a5bb065c79e48fba61623ec1b152d986ca1a1c3c892cb8dd216da298c5f50e5a08d429852c585d244ba95ec139023e0c5295dc3dd06bd2c465888b4906662e0a588c33b06722c4295cc6212632089a94ec2dd25371a7c360529984e20bb411a929786560b0c949d0fd1075086e139821a8b67032c271413b820604ea28ac13f02b20c52289c2ed02ce13fc4e691de8927124c2d885b30a2a125401944938a26124c2d74489891202e4947c6ab09914a361778912a5170dd4167826d13014a1e19983af2065456e11a915b250b18f416851cba39645d292ec69f091e43928edc6ab262e4974156477da3b61df2940c7610d6209c41e188d310a622941aa86d70b5149ee175836f25d51836383885310a20fac418860d0e8a0c1a003c14d000d49e60a393c4a27b055c89e52758cba4b72287c76d0a1d424e37b909290f3120c43c458588c2161244bc479112d49be0a393e6912b054444a40ab849202aa936c14d270d499e0a792caa1231c5c848525582aa49528fac76123e9347602b8d1c942f120c50b47a98d621ea22afc4690abd187e080861e81530364054525781b64f2a921c095276941569928b9c90af175442b46a7a0aa1a9a879c03921e523de12e88f69c170bb4705477f8d361dfa65bc45b196d07f60a781fc8c27014c309522d829e4e72912c0d9249547e606c93b8a3cb118c9d751d782964a028e7c24926d945fe0a39350a273053408950eb849e4b12866c25325b142ce3cb926ca04f17548fc48ef81ca23ba490c2651241408e23d92bc896f11cc25b461584ca1852810c16327a1407e0ac93e0a03b11dc9dd501b84c25072800c24924853ece33b93749eeb1a6497a4f51871a48b27a4c0d324cd0a6e131829a91d31c9447448df828a237a313c7250c4d1a0e39c8682919b1d944664f478e6e1e4233cc719239d044633c81109e8b08047ba4dfb808637ea705c26f077e0d326f4c19f03463a22420c2f310811dfe1d0877e9aa30e647ee4d4f887e00ac05d4cb984c6089a298c8e5106e0caa290c5210a621be265bc545088530f6385861c93cb19ec27049218c2e08aa42cc0ff02a2044a2afc25b0a33055c3da44bf8d3e1afa004c03d10ca1ed4004842c8133026478143ff87fa078a0fec303022d026604c8f4508c23d2c22b8f4708c63d440fe8ea30082058425f90e10cbe02647a2845f1e92115c7a384611e9607f4751816109a63d3c9e885270a7e3d342cd84d507fe390c3e981b310b21762268c793180112fe04c8f4508be3d2407b80f303fa3a8c2308f4b097e149c7a644bf8b72063a1ffc0991e8a115c7a3845f1e92019426a84bf012a390a16bc3ff05ad07f626881fd1c85134604c8f4508ae3d1c22f8f4900ca0254268855f0fa9134607f8069022507f604c8f4508ae3d1c22f84d51e91026604c8f4708b611647a58f491e0614ac28c85231d463d344908e4309a2135c2db81fd1e9e3c9c2cd8f3b06220c0c599492181323d1c22c8f49124211540328f0308b63d2c2958ea300d203fc291811308ba3d4435c8f3502c61f548cf8095018a0adc796819100aa09849d5492181323d1c22d8f4b0a46184243dc3ff03d9209e0cc93828f9f0ff40f6461985ae12ce41587fc83fb02647a3845d1ea211647a4806900ca01ac22a8cb9196e225c30b82651bd21ae43598f350d12080c114822b04fe0bec943882705ae0fec79d40999e06115430c809909663d442348f4b03fa37a4049806900ca14ac25f8ea30f9a1f6493f41fd897207f2308c52b031912ce308802908aa108404c92bd197232dc266868904e60a042598de8850303cc140461188aa108404c92bd1e06015c022806900ca32e465b84b31bd2026c01980fb0236134c26a8ea31e9e4a3c721455fa33e12fe26984d51e9e248472144b39e06024c04c86191e4e015c022806900ca134c26a8f4f1c8606cc06187cd0f96467c3ec918f0fee49fc75180a503ca0a1478b8f3502be0ac613390cc83fb108421f87170ab502667a484651e96148c7a6852b1d4601a40328f0301fe044c3ed87c30132500c6f440998c323c9c7a484651e96119c7a880991972108422a8cb7087e180c2958ea30a4607f43088057008a0ac404d803283fb07f493a83031e750ac60348ea31e0603fc08987db100e3c9c016802710f6507479d8f2d06064e3204cc42108aa3d242328f4b08ce3d442af86191e4e015c0228cb9196e1f3c29184b3097e14ac94b8099004e03ec43d82b1031921ee7818ea300d201ac041826104ce3cb479d8f35060604543ea87dd233e4e5c1908f43031a))))) (q (q (q (ReplayFast.packedGroup 6 0x20d61ba8834a12b121427884c097a7425416848ed846a2f4a2e3c8ed0b8e425aa2dc12506331c6c18c5231a3e20dec108923111fd51661c39457824a487638d91d2a17b1a4424284f1241a487405190bc861f120421e830ea8ab10a4a29c10f0a7549a68e080030f6d412e2a6904b179142fe34c94050c8e42fa825d44727b108961cd81250cf20894825843924d12ca624188d2952f2a5c1088b289003092440040a9812a02a2921c0d7248549163929244a8970f3c9fb53b98d3a4ee2910c691244123b62e3838f06c61b8ca2588ec886f1b8c21b42258d4a0e6c0928679044a0abc8258439015e2102681c69124420844681542b8d3a1af23bfc5cb0efd28d6176942b222922a61de8a348ce30b2ca024353914622a48d2915d0ce20d4a14bc69d0d760a5c360545189e21372a27c265062150de34a9436a89b0dbc55b53a985da0ef40cb83548d431a849d4543d87260b74112943ca89719ec3c0544587762b02a1ec0b9054d4f0e39c83d327854cde1de9336a22b0bb488a526b81fa49aa9f9c27106994ed639d9444a5f7108421f51afa15e44848d747198e32049421e853b0dee0c5290ec6bf098218ec97d51c1829647028d7d21d0b5545160f9818c91b317cc34788d8a04f0b74a0248d98eca1ac413888d28dff1bfc1768337042249ec1b78627a46221422a6c7970f2646bc5e391af0f260efc39182ed0a9a07cc52d88791802059c46c93b527ca189c1aa48d9a35e1e4c2a681f314b621e46008167204e25fc0fb81f90f064b2c1df872317ca120c2d586d309fe2fdc8a28aa911b22424857944a91b31a7c16e8a030f0e1ab494e86bd182a13d446c514594060efc176876504de1a5c1aa885311a61ab460a92230c9e2366328808c90f3141c2e1938e8cd311d429d454d8a9a19a41a48783287919a68d7878325961534334869d0b9206340c78121016e13c44118485052e1aea334c54d252a46bc3c98be5228a170c60084830b720efc39186690bd2173c5fb84ff0b461eac48793e50f0d19a617683bf228a16e48d787930b8630045f28483155209bc34b87230a9a1d94a2682cb15f61ac44538c150bfa19a493d8b3d024a0624051849125d6139c35c86b7013621e491188d88cd3214c46985f30d8e303c334864727e551362a68414a28b153494a91af0f2615341df82ed155245144288831031a043c0928b3d066e1c041b78308a28b49ec85d8b3c89234a44975849109c1189e34e885322ba510c8ac891117ee1e1c2e784f1228a189aa25c8cd15f546be78d854da88e15341c990b28c4f13c424291af09ba30542208626a887457448888550f5613fc2e887870cd616aa334d15d1222214427f85d10cd246922a6c7930f2e511c5e38793288e15341cb8aa88a9b1e4ca238367077e1c8c17687651c16214c428915d22b220c48d488b712222cf419b870128860c24183832d181e04c410687170d3218743ea863b0c8e21b43a58c150d5a47bc31387870a9a107422d8442a89314fc932480183fe200410b54478d36458aa22c4510af1510e10886910c190a7633d86bc85270a4c14e8688a8831ebc14751258c764492a1fd0f508294a5616e84148c6717d494a82d0889b193c39d844d0c6550f61ef840e8957139c255448b8162122c2635229866e48a29a1c27122a54cde176876302ce381c9a19336a87704240a054398d3e1af2244c69d072e0b742e284890d79454e8a9834ca86f0dcc8f39153a2a61dda965ca0f0f26281a2eec5e1091e4b2c9e245c58d3e0b7435e929d08f60e5c05c84fb102e177420a448985ba171405c91330912205ca1ac273124148c64188306988b48c462254338dc63f72a18c2f706bd50be3c98c028957028c255542d84223faaa15c23510a246a4195542992161e1a902cb5307922b420f4c8ff11f2469444f920483cf079c03081e8a84f0834148541d87762bf289bc4f1226d505ea0b8ba8a8371c8c11a82d10e8a0caaa02c6992809505e3c98baa8cd319a43c35337a66e0d52a08c2610485503e339866f139a23aa97fc23515b548662f6878e9c0f0ef4176816725fd0e261c48e070cfa48622b8c4510ae150361e088e0991332244c0540b8596104a67bc211244233dc185534985d609bc108835326920c2a38ac3990e2a3f72a04c69105d60dbc93d82110c194c9686488b4a42b059c3b2921525fe214499285aa873f1c541cf877aa80b191c35e540395560dec59f5401872e0b7420853fd8d32430a9fcc69f05594fde1c0835ea48b1ab4315509f8ba22942354c3c1213d0e7638a86a9073a1dea2ecd2450bb14fd639c86f8a7e7488c5fb4891865a20fc44851f784da0b3c8fb413b82b204ea9f8c4510e764c6a1d9c3b3076e2b1a287c73b0a1d229e2fa86af046a229a9f7c64724454fae2eb8beaa7cf4e8c57e53878eca42bc9c353e58d622bea9f0c3b715a14f6e9ed8b3d06ea2aa29edc37706f229c29ecc3e121661e6460e53d7875a4f3e1d48afca79702e40c753c984be0b92292c52510454f162f0878aa78717ac3c853bf8dbe1dea2efc5df1fa54b662f283d525b14e1e9c388e4a7770eac1a8520d8d3a13c490653b989e2121426253b584e22bea9d8c4f1090a45ea9d7c69317bd4eae0b181faa5df1c8c9774f478bda3d1a9d4c045008618829cfc3d523d94e76074809ca6970f547f6433b8676) (ReplayFast.packedGroup 6 0x10047a88af916ee304c11a92cd048a12b41c68aa720160bfc1bd83011fc230647698cb9218205e420546379ea22be45bb811d182608d496682450d6212b41c68aa71216216c805861d9fba0dec60c450f88023d4457c8b77023a304c11a86b1071a2a9c13684ad0c760b4446391110f5a242c161885b0596103208ecf51023a19c459d82ef0a1e3d7c30e86369ebf1c6c7a283128c3b3d44177871b071a4b34189851584ca08a2287c4010c3a0f3c52c8f5116ee19c459d82ef13f627fc38d850f17ea04a42eb851515f21ac442d890b111646a439483e1095a11042ab85590dae13fc8a6832d17fe08cc47d911f227a474c269846108ca14bc7af46719ea22be4358861d10b624341f5890b071a2a9c08e8c0d0be62ddc394876113fe27ec17487072442469431d86710c6a1cec5fa84ff17fe170c88f4671823a3034383838d154e1a442008f5115f21ac430e885b121a0fac108860f2442118c5bb82e9121646a41e78a590c461ca496684ad13fa27e411890f91fd20cc41958247017e190c0a493348c3b3d4496689ff13f60d7c1b086eb05ee09ec98d844f006504767a8838d13fe27ec08e835f05de476208ec4011ea227fc4fd83cf0ce22cec38d82ef0a1e14547a882ef06c609ec33e89fb13fe1c6c96686470c3a430c7a286350c6e1ba42108033023a0432338caf90d62216c48686710d32191c87e85f1071a2a9c7a88af904da12b416182310c6a1b6c7ee861d1832083434a837b05194766966835f06c21b8c37582f70cfa09ec95c931b084200ca7f4c4011ea22be4358838d154e09b496684ad046243e4164825f21fa243442d840c9ea30e042004c6385ea09e41b2485b88020f3c52c8b77219e175c2ea8bf5216e2ffa200c85b08020e3c60c44018802527460d4401880231161ea921890b72be442d8bc508022ddc62283d506be0bbc9438b3a988b2ddc966885b071a2a9c5e282cf188a2cec1999017293632e48688fe904223032622cbc5246e4f6242dc38d154e3d445e24401978a2ddc20083331676311442d925f257610045e28b7706662cec38d83131e8a474c1b186870d0219f41af838d154e2be416792cd0eda005425e826305ca08a404280f909c2137c3c485e71eea347200ac01523f6318a622c38d188a2a9a200c76d071a2a9c5e28a590802497c57c82cf25760d8c33e868128662cec8ec8c4586f231128ecc76d071a2a9c5e28a590802497c57c82cf25760d8c33e868128662cec38d90171f6e4b8425e92bd23b150ce1ba8f89202e3edc25e81991d094aee1c68aa7178a497c57c82cf08022ddc52c82f705de2cec1ba83331f12405c7db92f3032e04e479d525f870e2cec1c78c190e0a0d9c42d8a590bba2ffc9d08bf5290e43fc5f188f78b92522a42dcbc527b20e3c42d4401978a10049ec838f0802216e95d9433293510065e2838d154e497c60c837915f20b3c42d840116760e1c891867d28f21b0400a88f701ee047c0fd440195f22f1492f8c1903be2ddc3828333291205ec0bf840090b71bac177878d16760d5ca444401871a2a9c1bc8695095a0b3c200885b0f4e1ddc90685dd17c616ec5ff5489978a2ddc199838d154e497c60c837915f20b3ca3c9016a4bf2ddc5e2838d154e0e3c91b90d1259a2cec606822d06ea0ccc1088fe891ef2ddc5e288f7010204e492f48f7978a07ec80b815b0666318c47b8b3aa4bf318c80b88f706662cea8ecc3fd1fdb3a140cf8f3a9ea30dd41bc8b3b188b48dc60c487d982609148ec482584da0b3c45345ad981a4c74256838d154e2cec116837b04223fd2256caf9095a2f141d78b76895b12ac91a8c1a895752245bb438d895630342568c19071a4342256cb77095630344ff89fb07163fb46228c1b15f2497c60984ad17fe45a447d85ad104912b6394838b1ea229642558c0d0d4a09d42ea923d121a21f48ac82d10e2e18ec86190fb05ba10a45f182ad0d26120c2dd84aca4bf3fb42559027181931166228fed8716528a7a8c76f26963fb41e7949a89570e2ca5284ab178a3d449ec44aba18e29642558bff04ea0d8c37a925c89572ddca528c1b0e52527c5f1868f0c06120c2ea8af9247a243443e877f183216ec34f929d0956497aa52d4a5188b0f4462254a5a9463d4460c54a384ea2ddc5e2928d16760ccc3b689ff13f60ddc6b3869f0d124b341b182f7225152862e78fd3290d527e30186ab0172497aa4ec7951789526e9ec8bc4a9331ac41db8786a92f09bc93d834d16760d9c1b9871b1fba3062a4acaf907762ddaa49c4f3267145e638d9178a8a31214a28549189fe059c2d5548f8d3e1aeaa46c29101ba0a326bac15501c635d2a45d137241a208c9d880f122550d461e08350a9130f2457c50a184da4282a43c5d317e9521626f84bd104541868308ff4a2131d8417689cd2211520e9e28bfea903174c876547f8bda1e2aa3ec6b50d1151ee1e9878ca8f34bcc8b0516f8e1645baa3bc6530d8545be398916ea8eb11bc2295473891e17842d75133872e0b74899547185ba4fe2a37c53302f214e2a36c50724c151ae1e989b48e131c246a854698e2e18724c9c7170e6a16344c954678d32121421e84f10b921302a32c163011a11bc23c84e2a8c7097ca30c20721f100463f2880f0021517e09f81390e6a4b529ecd3d918321e5460d545d8e121de284bc38f1e35)) (q (ReplayFast.packedGroup 6 0x35c286ac4b9087d430e2fe85ff0ac2114a860cd0d0c0e34ea85ec6770d7923061bd88c0956b2ad431e8ab0a16f4d1c67350a182ea31e2612c677277d2ade6128211156d409e39586288faf1bd436f87d69fd300ec129831e851b19fc33b828c860f0bac1b883069fc305f42604fdd84c208fa7e9c11b030231e27c2d37d19ea33bc1f68cec853317ec30082991ebf098c1144f51838607ea60dc2eb0e0e09bc108898110360c1a60ccd270c0e36ba609c6f30dbe303623a853697ff1b9c5fac6df0eae2f8e99d80be978b4d546a34ba7a7b22f225bbd0b3017d2d2623d863696872d245a1863d168d2cee33e86bc95f305340f14aa788f245c252cc7970f2a288a51fc58d0ea1197632e865f011927fe02b8051090a45224fec73726dd27e633d84cf0d7523ce237847909b923ae326937491b31a5485048d780864f7a462c26d22ad21f688580c28f5f0b445d2477f8f3202fa3b9d2d90dd61e42253c4a7093a234a3b8c32504751c6608191fa8acb015c2b246d582c614d2367d3a30f5e4a2a366c6af07191b1e1de91e28ce347a4067466d83323a4a1aac5d109fe510c8d783550cd7242433687868c4f11b422945d785d61c148a945b78382104a2d4c7270bae1e1a2d0c1290c110e763b593910b6d02fe05f8bff0b860e72255c7250f0d0e7605f8bff091e02fc9f48bfe86571cb451a40bf817e511c60c42c589fe3862146c0b1099102fe1468bc5058a1dc45f180bf0b72522a05fc32b14b20a345e282c50ee22f8c05f8ba706da1a0c5fa88c50e0a1c0c59d8c0d0bda1214a498823226e42d4895432b817e2e9c1468bc50756059c162877117c60db41ce87ab294212ac2dc877306562a9c2d091c88957059c1b690d721a90cae1468bc5058a1dc45f185b927610b163b793d8851b02fc5d3828d0c4e2cec1628a5915f20f0425542c5851a189c59d81f309560e94a00428d954e02fc5d3826f06e60a345bb82ed06560d348ae89030ee22f8c34a82c50eee47c43818b3b181a0e4c2e48718858b0a343b88be3017e2e9c5bb82ed065609bc1b9834d10a616e43b982c4851b0a342dd8be30ee616e460d80bf174e0dcc2d0841d16ed168642982c58be20fac34e80bf174e09bca3390bd18190a3660d80bf174e0dcc1ce87ab051a1684335848317c6208c1658af90786233c42990d721fa173c16280bd11cd168634a837304de16a42d386c90dae1e148a9428d95f2306c34a80bf174e0dcc13787650d620f0c33885a10d961c1438193f316763034429828d11a6120c5f145a186e60f0c33886b10d2a09bc3b2877722a6240447c86cf11a642742d087868ce31b4c36386cd0daa198a313c0bf174e19c43bf8be309061a4c2dd8771183621f40b38a5903e6189a43ec39d0f5602fc5d385a90da64a0457c4671817e2e9c57c867117c6120c3b8887d1836303446c88cd920218723bfc0bf174e0db41b98371178a2a9c3388b3a8ee302fc5d3877106da0dcc5e2877f154d1dc62dd8483073a1eac05f8ba7119a29640b38770919b16ec46b88cd118a4f0c5fa48c589fe231246bc5bb0d26120c05f8ba70eca0e743d586c90e0a1c0c2d18b3b181a173c43e8aa708022ddc3c7918307a6304c57c88251789233634980bf174e2f141b685bb0eee23e48648af9222a2dda462c0bf174e10049278b7690fb27fc4fd82248eff1dfc52c885b87a648623bfc483073a1eac05f8ba702ce1dfc60c85bb0ee352042d38bf50b9e3f4a37dc5c9276119c64ff89fb0b890d4613883508c6f17f42fd866089572ddc57c82dd0e0a02fc5d383712436214c8ae9159120612ac41187770b762f8a255c68b05ba12ac35e92031825189e05f8ba706e62a9c1b68bc506ce4a52255c68d0d2a30348138aa6851b306c05f8ba70c4e19c425586370d961dc41a68853216a12042f88aa7041a0a3416588228ce3306c3ca8bc5017e2e9c1b9943d154d18de60d8795178a02fc5d3943d154e1a5431b915305da2dda31bcc1b0f2a2f141c985b90e31143e48083eb244110761b98e0a873b18dc60c850f178a107442a80bf174e0e7459d93a315f118de2878bc5017e2e9c42a836d0c4e45445bb4627817e2e9c1388af88c3b1a3c38185ad8b761dda287c8c510aa02fc5d38af916ee0bb446683bb292e2a9c34f82dd0a1e306c35e863b05a2304c39b947b14b2059ca41450f817e2e9c57c8b770776243c35887290f0e143c5ff90b717ea175ca368a588a1f02fc5d38b77077621541769497154e0b7488a836704e223ac52c84ad83e6105220ecaa710aa02fc5d38cf116ed10061d29218871b0eec88a8235147e0b0a195c0bf292a2e9a164c2eb24360dc43828626823b0b7420640bf93fe27ec1c68aa7095a10047a892cd15f22ddc05f8c1b07a223cc1af8c1905de16b459d91d906f621f205fc38d154e3d4457c826d16ee12b4358811d182608d428780bf05de0d8c1af867d10b6243487e88d7058502fe2008f5115f22ddc08e8c13046a17d439486b10ec20e34553826d095a27f44fc8b3b05d2187437186fb06be0f3c42d8a59121a242c87e91592352469416482c305a24914198832b229a107405f82cd08ba052486d461d88023d445bb8b3b05d22be408e8c13046a4b3412287290d620e34553826d095a18dc8d48331065619c41e7885b14b2243487e82c9035618747c246719676) (ReplayFast.packedGroup 6 0x36ac2fd860101ca036406f80e31aae31cc6268cfd02f60a6c6118d831a3609fc8e751578f1a0b0a87bc19719b53d46026824f0f6131a60e2813e868703d41a18325064232fc6ce8bcf82b63d421a1cbcf0dce1b7c1a1875318d13d462038f5098d336cc2fd85fd17022dfe53b8b7e8687099c37386df0686022403d8073238618da1a1c67f0686274435c91ba868731a41a1935b01ea093433f807f08f611c46d590f7189a455c06c8c732327025c06781c909b9455e0268c6ea1ef01348ab8c6e93a3099c07a86770dbe274431b4c6984ce03d437386770dbe115431b87550d72058c6d584591b52015c4e8d37d24e926660bf877a868703d4126804d0bf6180402182991ebe098c14d93611aa2360c62682fb02be00dc1a1884713a20fc4634915721ee115404682dd1331455e06f80d31b5631cc02882b098d300dc126804d0dce1b7c6d987530c4a31a46d4808d08aa11b48a080df1b55274607a86e70bfa1b7c1f891570ea6197416e89d0a2af17f45c050a1979e0d1a510c455144211747f0d0c31b51354637a86df05320c549b04bcf979e1cf455a847d0e8e36b2634c5fd00ee015c4d58ab51b5218946d94c2982f6360a611c67f0cee3f849484bcf8e8a36ca5dacab505aa355a5d8c14d02292d7e2fe860104892d1e3c282c2963f03540708c6a962301048504aff9396488449f4ab18cee455c7ee86bc952f01047e94a8b84c22d2253bc63d017d23b60cf8c5e8b6f2c441cac197033231721c4ccaf0206323a161c601072a17ec54b822d16f60b0c2fe82450b6e34341c4834907762ac45af45b78c020e542fd8a97045a2dec16183211a2229dc2fe8b7b05860e9434086f506ca4a621c4c3890bfa180412283950bf62a5c11685b716f60b0c686838116be2bfc1088a8a871317f43008245152e0e541c48b7b05860e9434086f506ba23b46148d36952f16dc16e82c3072a16dc5bd8b1f0bfa18041228b4721de1a0433b8a96963f16dc33b863b05ba1af257fcbb107762bfa566c3bd078e2b5254bc397055129de5588ac08b6f16dc5bd82c3074a1a0437a8a96872b2dec16183a50d021bd41ca8a77152f0eec1d78365171929de1ca85b785860e9456643958bfa1804122868105860e948c98b7b14ee0c841918cab072a2a5c57e8d2d16f60b0c1d283bb078e0ae452485b718cd2a5e16e8f5e94ef1a0416183a5232617f4300824516f634c494c8afc872b1bd436f839306250e266a882c316f60e241ca83a717910e269c082c3074a0e2454b86df0cee1dec1c18bc8872b1b7c33b877b27022dec16185fb0bfa18045d88a8b14ee0c841f38b8d072a08b458f8211048a343253bd38116f60b0c33b8a77242e2e341d78ad494ef2a2c2fd8bb10c0208b453b8b1e952f2dec16183af152d2d1e6be83211a8d2d0e33b86c101ee49d2161c2c316f52c4665281ab18c12c061768ab784de454a4ced0c913392a5e53385fb15fe18041168a9715812ac657f821114cd25e68cf87f703c523b66348bb5289a2d2a161c2c315f90e366558ccb0c4a3302161c5fd0c0209141c682c307b234e411a934685871a0437a897906c60a6447682c3046a17f42fd8c230dea1a041b1838712262d1c5588a97866629de1088d10858723b437a868106c625e416585fd0c02091437386df1a620ccc1c3891314ee2d1c588826d0d5e0b0c410911112520b42476c38d0d021bd44bc8363053217f430082450bf62f3c4768d0d070e244c54b4979871a25e42fe93750d021bd41b283dd156e35241928caf03864caa55bc6f50d020d942fe8235056e0b3c558928d168e0ccc63681c7265525e62fe8601048a34b44bc85fd0c0209141fd8d3092f32f241c6c38d0702493a1c6cbab12f20bb42fe838d06ce4fcc429915905a2305a1c6c34916021b7c33b877b12f209c41a485fd0c02091437a85fb05960b747af831316861abc11a838d156e34325a1c5fb0bfa308c5589325168d2c0620a840d155b07cc1ef49798bfa180412286e70cee1b7c31d87530d7a0b7455689791a6234e43a284030ef634dc1b98c2a92f31b9c36f863b0ea619dc35e82dd155a3d7c35d86f50bf617f44bc82351602308c50f933d0dfe11e45a1916d02460c5a94cc3bb18532e9411a8ad497071cb435783bb25312c066148b83046a2c029dfd3bf1b694e469c88cfea7bf117422d8dc8896b17ec2ff84b4a77f371c3128d3ea72333ac3128d0a9443118c2348dac936736a43038d1e92f326cc510823512f14df63bd817f0ef142de85b8d0a87ef0fd41fb8ceca6eb23b45704b5fa88a2c7a476c8ed16bd4d565c683bb16bd2b3634086f5159a2b841d3836515a94d1e2fe8c169aa31b7c6a85335903a0a42992d221264a49ea970c47d156b099c31b4aad8bf617f455a8aaca5b319dc35d4f5f8bf618047af52bd9a4230ec2508d1aa57731342518daaa50f33b41418cf4956f31a455b8b4a98d331a41bd8373163d4a066248d830942362a697cd2f1839497e61b8ced050a339a927c6f50d020d8a462d0fd118949166518c5f033e33328a4d14919e948de23e8636a433097c11f52038106021c0fd51fb810a020c31b51e382b63d428e9cd151a9a0a1462451c99abe349c1428c54a2e3094c12b8d0ea2af17f430082e10481453633b86c0a2930ff46b3513d8dce1b7c3aa510b8722105286dcd310c4a))) (q (q (ReplayFast.packedGroup 6 0x1f5c8778d0c99fb03dc02482b70d7235243ec85ff0bf611dc21f86810c02093428c8d5d0a56058c64781fb03fa44cc28a8d0e8a33116c28c4ce18bf617fc680847316be10fc61b8497006e024406980a70f821ef48cf80c519c23f7467582b70d7233b2670c0491a1611746708d050a56321c677814f04b61ed2670c0490abe33ba66dc5fb0bfe11dc2e4843e997f0dcc3bb4c9b8cfe110405e84e709bd303637985fb0bfe1b7c606843e982719fc2fd86770bfe131c21f80771826046c5884c738eea33d2626c747017d21fe06c80bd0cfe17f484c84e109d215ac43f85b719c1308e33b8ab50d812d7e2fd85ff08e643524aecdcb1b72154466341e39a16341437386df03c51f0e23790c28637152c30f41e38ea21d0c05f412f825e326c3e1895d0a7e078c6d68b5f0ad636a422d8c23030a05e40c18cdb1b0633f4626815506364d943e08c29a3461602611c1e318452d7e0f18c2894b31b9c379834380a6015c2ba41e383c6015469d807500ee25743e193331b5217f44fb858d0c4a18dc6d941e392ba1f0c2ae8cbf068636bc0978c9b0082049408d9119051a296467e817502ee2c446268fb31b06135c0f192bb153129664ae87c30aba32fc29f8cdb14b2313406d861e94b325743e1855d197e14fc0978c9b0082046c88c8cdb012e4964639495d825e326c68d81610f864ccc6d48b5f1a7604bc64d8a59027632fc33f85fd1b3a014463984df13ee18946d98d6f0d720c944ae8d569b572ff45f085bb182936760978c9b14b204ec65f83430082046c88c828d0f864ccc5af8d3b1b5e1b9c33b86df1ade0c943bc8d9d14ea1d4c27b92749b3b19fc26f809725762d8a5afc12f1936346c0b08b5e9a3704bc64d8a59027630a665f834318471bcc36f8532868704bc64d817919b633f487b834296bf1b9c36f823f011609843a9859894b304bc64d8a5914e70564081813c94b332fc66d87c3025e326c02086810dea29640ba81770392072c6c183631b3a0d2c08d89b918f129660ca87c3025e326c02086010bfe33f40a38b5f0302360c5398a591b56079408d87f7233e48946398bb580a2480252cd395028e1f0c0978c9b09a636a40f2861f0ff6152c89f8dad14ea1cf46b781470bfa0c941f78a591a760d1c86f82ff1a3529ce07180d514e636aa5afccfd189a036c9ca8d6f064a2d7c69d4343828e04bc64d81850306360c1a18c4c94eb05849e84a2182064462415c677264d1f0e33f87c31b6236bc66d859b0de616bc0978c9b0bf61804092882b045a346c5fd8b3304222a8a415c12f1936049466d882b189a36c413f8fb302ee33f40ce934f02a635ba415cdb10f8636bc66d859b0cfe1bcc2d7812f193619dc36f81811b061e043ba8c008f8736c40978c9b0f8636b40c281790306336c6c18cfd189a06740aa83428c4f17f42ff86268f8704bc2938c9a86874d3c18dc27f03c70a241438d1b1ebe355a097c12f1ade043c12b82531aae354468d412f83c636ac6b7814f063632fc07e8343189a1f0c08a87db025e201c41547c39ade17ec30082fb06060c0468d8d83054608b21a1c31b197e03f402581e31b5635bc0a7810f007217ec30080df025e045417d83031a363544877822d1aae4d6413f83fb217104be07e804b1b5635bc0a780390bfa17fc3ea87db0fc2450422a935908b236a4229853f025e0c947ee8d3a8637078c6d58a210f861f6c1a18d6f029e00e42fd8601176a355c53a8d1b19b603fc08a82fb06020c6c877822d1b0634ec6d9827f05463d44626918f238529d63e187db14ea35ba5dacd6f021e354468d8a75a45a336a510c0d101b2037c0718c73189a33f4424c097259d1f0e0f18dab100e1f0c415c0e51846355c90c8d3a8fbb1d2405f47c383c636ac1a1888509d90d0e22a846508b23f846d641e39ade053c08780390dea17f436f8a5919b603fc0f182fb062e04546a887d50fb61f746ab919f105621241a18c730092035c8a0845507f60d1c39e90df1a76490c15b8cbf176a28846d94343821e1bd436f81e3062e35446ab8d6f07f603b466d80ff1ade053c0f182fb022a1f74424810f0dea1b7c18b831514b217f493390df1a764d741928d9d197e0d0c67e840523c50d0e66d80ff1ade078c17d810f0dea1b7c18b814f022a34cc3fc8d51236e355a0f1ccdb01fe35bc0a791bb022a34cc3fc834319fa1f0c6ab83f901c2078c0ce81991b6229ce26b8c728f870d0c67e8d6f07fa336c07f8d6f029e46ec08a87dd1092296485043439ade053c2fe86010f860d0c9948d3a8f87473c68d8cdb01fe35bc0a791bb022a1f6c3e18d5714e6313414291c294e7355c8e78d1b19b603fc6b7814f237604543ee88490fb6201c52c929914e60a0c6144a738bf617f45398a7520024a0c69d8fdd1b654a668e786810cee05ec15452839ade053c31e9282a39f336c07f8d6f029e46ec08a87dd10921f6c3e18a59021e17ec3008d5121de08b46ab8db304fe470c62682a31b060fb43a28346a387024c06e80a4a377336c6b78a59029e043c01c86e70de61bd437685fb0c021b7c18183011a36360c0218d5121de230c116831b0546355c6d9827f1a76313406e804d26c61f043da929f144236a426a8ce894b3096c12b91ba90f7038443d49d394b2274a8ddcd570d7236ca5d8c0ff17610a7e33f8677053e061c26092909847) (ReplayFast.packedGroup 6 0x8fc09784770cee17ec2ff843f0cfe131c35c8c970de64754877887f0dbe14dc2fe8c53188230ec0aa825105a64cfc61990990096313c1f9c45b17890b4e35c8c4121de30ec12880c502aa325c43f8053190630bc54b8cfd18920fcc14181ed09660b4a641c0c502aa1ae46208c9709aa313c027845b1886304e1fc831e847f04bc02286f30dbe4b645af85370242046c11f8bcf8bfe180402980330272033463c423f825e4b6423986f30dbe14dc8ea85fb0bfe10fc5af80450d0218045e780bd047e08b44618fd323b508fe06280d50bfa04bc99f90991906308c9a08b5f10fe08fc62c8c531866313c61d854b04aa1eda11fc12f16be21fc06280d50bf617fc239843f092e18c43e0823f0f692f3e96c86f30dbe14dc08d812123aa03140978b5f0bfa4cfc84c8c83194201142fd8c13179e230c63c4c13818a036c01b85fd025e11cc99f9099268217ec2ff843f092e2d7c022860100a203b4019808d011e091c6094ca198a630cc627854b186a326e0cb80e6992f038406d8c409827308c6094c83a7be36dc2348dbc984705540a38cc4982745043d887fd231e07940538c33032e30d25e7c87f2682320463d8c65185e317463a846902aa095406d8bc58a961eda588c04f009a34f24c2c08b00ea078a495c15502a635da43fc03b006e30ea11fc247047e2232341c0e326ed140601c803b191512d633f80cf03a61372245cdc926fe36f20f1c0450de617ec33b85ff0dbe10fc29b848b02364462073c10123810316062812f0a0231840738b5f096a078c295818a83c7039c0f18b5f186e17ec2ff8473087e125c25a8d070d7233b406e8683199a4d8c3e388ab0b7a166c26b8d088d0717ec300827f0a2a497a073c0510cfe17ec33b85ff25b211dc6118683087e37542cb8523098e039c93a47bd8e8a02fa341c477227a308a280c12f008a140429584751baa1ef434192d90f7b148c2958c0d08ea19fc33b85fd0f7a308c263858d01de42648c984de8fb3072406747bd8a4614ac2788c0c8a0304bc3ec87bd0bfe17ec23b85008f7b11dc3de47d98a324b623dec67f0de617ec33b85ff0dbe10fc95285c90fb1146628c812e8d07058c07b86e70cee1b7c35e87bd03f61d4c34190208f7b058c8b684090f791a0e34182c303e62dda3f2c6e70de601448b681fb039207042bc47d982ea131a3ebc6e7080e1e323e8c3bf05851ef603a86f50bf6180436f831504564de44c24241864a499a064c1cb0f19031605e812f008a03140648cff08d61ef425a8b5f04811ef62fd85ff08d610fc24b80bd0cfe340427093331a0a119443f8ccc819304bc06485198bf617fc23985008483015c37386f30dea1bb436f8c79023614dc8618ce8819304bc05e80c9017a19fc26f867f0de617ec2ff86df08d6138421f9333254903160978c9b018a3382064c17502f2304a062c0c5019211043eb40c98de617ec2ff86df08e612d407b843f092e032431893ed0f821ef40ca87d9233e3d2412085190a6e058c0fd87d10fca101ca1547e59aa6325c6b58d5103fa345a3e8c6e70fa1146606485fb0bfe11cc21f84970c621ef48cf8f4927da1b9c28c87d1874a0f348ab4519848203242fd85ff08e610fc24b93ed032a03dc28c815f1a9235ac20381fa8a3314ac9ef80c90bf617fc239843f092e18c48c787c101a600dc02480450c021f44309823f024a08ac44687b10a32052466247d1809202f403a82470f6214640a48cc502062c42120c0c90bf617fc239843f092e18c43de919f1e921f043ec93ed032a463c0698037009202f42fe860105720adc3e88bc5048209741238d7d1a5614640fe8dc90a5632823e8cb5f01ee12d422e82590f62050c3e8810f029e07ec0c884051ad51f465af80450bfa18043e8805318f2040c1228c8c8fa32d7c02287d10a56046c63c80551a82052c65547d19906052464840c996be31640648c4101ae2d7c0228c35125630cc0d593b30f9a1f643f287d09257096406b845d009202f40298c7901f6040c6189199029e310a064cb5f18b202f40228c35012a0b54064806101861f343ec87e50fa230cc0298c790206310c0a78c3081932d7c25a8c5501ee01140649219187e189415f8c4b080e478c2038c3505aa025405e86e70de61bd437685fd0dbe30cc5e78c57039624ac8b0815f19d12f3e2cd855124c903265af80bd008a30d416a809501921f343ec87e50fa230cc0298c7901f6040c0898c3085ab03dc0d881ab18962f3c61940c58882031406980d70fae2d7c35c8c40818b17ec2ff8477087e125c22082d50f821f3431887d716be1ae46208cfd018a025461a4cfd856e3f7461f47d7817a343216ac5fb0bfe11dc21f8497088202f433f82d5032a4fb426f81950fca1f643738b5f186a1f4461981c3038a1e446258b4718ad1f4609881011862475c68d42d5888202f416a8091012a34345af8c3485ab02f42208cfd0fae17ec2ff8477087e125c37385fd018a1f443e5882d231e029c68680f716be310416a81fb010e24dc33042d587c20b54558824b187d346e2958c529a1b19fc26f4cfd8cfe1ae426f47d78bf617fc23b843f1fba1f5c69f82b7057e356c6d18267080e336c33f8677098e03bc8bd82e48faf3f745af86b90fae00dc61f82b718811f5e67e80f71fba1f640248d2d1a62095c28c8d410a56058c64681fb03fa)) (q (ReplayFast.packedGroup 6 0xfdc64f8da3060a0f8c0cd90f28257038c0b48cc3025e02b430085fb0536348418986071b8e1a0c028803f012e4464214829f1b16034437986f519be04340cb812b0fc21fdc1a083891b450d061338097007e1b9c37985fd0bfe033c25a81d3282a43840b085728257038c0b480ad0c0204bc2fd829b1a420c4c3038dc70d06014401f8097223203ec90c8d3f00c203442fe85ff025a04ac29f8329282a12d46d1431382d2038c0978683243234fc0568429053e362c30085fb0536348403080630dea17f436f8d7307de0c4c17f8b41271a200c4218341046a2af20b4c601025e17f499480d502d20e7463d835518ea02b409786b9190218042fd829b18ca181c37385fd0dbe319c31284b30ea2307a259c6b90e8632021cec0d502d20d5463a80ad025e1ae464086010bf60a6c63286070bfa0e7462e921918ce1894636832516f90e7623c80ad01aa05a41aa8c75082e04bc35c8c810c0217ec14d8c650c0e00fc03280d100a605740468c6d04be319c312839510d210c21cac1ff00ca018c4098809115e08ec9c683370c81084e030806504250d56056812f0d7203540b48c810c0217ec14d8c650c0e134c1aa80d5025e05a405686b9190218042fd829b18ca181c23684d3072a10a437986df2186060c29c4395815a10a437986df06aa430c299435598fe077c2fd8c5d034631b490c8c67064a075c51e4251815a10a44d98625218105be39482ed06a905a60b78051007e025c88c80fb025e1ae430085fb0536034437384d709aa09440b48ccb07ee1e445a38da682d3180409785fb0536025c0b784d709aa03440b49219015a1b9c34086f50bfa33446678ca319ba47940ff83f70c4a21d43c8836519b22e9440982c3078643aa0b4c601025e17ec14d86b9012e014401f911901f605bc26b84d504a21bd436f86e70de60e7490c80d1072a05a41fbc1cd019d0e5605686f30dea17ec2fe810d19520e340c1860726a630120b4c601025e17ec14d86b9012e014401f911901f605bc26b84d504a21bd436f86e70de60e74340879106ca0b0c0b487851b3d05a6028803f012e446407d812f243218042fd829b00b205a43c28d3882d302b420b85fd0c4a47945d2886f02d2345c1e183bf159105a6056803d0bf617f40ff86070f3e05a460242518dea1b7c37386f3073a04bc90c805901a202b401e86810bf617f46a28d2919ca33246dd8dcf03fe4b0420b86070c4a479452f8c0510de07343cf836502d22eb20b7c16f032e068c26b8ce482df04bc04b8051007e446437986f5024e04340c086010bf60a6c07d818304a248640308065015a135c26a816f1a8a34f420b855104275094096416f81f601840b7934502560c946bd85511ae105be097806500c61fa43f187e70fc220243f788730fee0e541fb8dbb1a3e361c2cd81ff03ce05bc1b5836904250fde0568417088647942a886b91b9d0e560568ce527c633721c4c3e303cd0946671819704a108de11b812a84a3049c0308065015a135c26a895d1b7204b420b9424825f038407186f30dea2c7c64b8d5b00a2025c01f9119025e049c1288d5f03060432128c0e1163e325c0718d5b025e0944028803f012e446407d806119a6135c26a8d611ab2166c2a885d9025909460d184d71ac104be028803f012e446405684290de61b7c1c4810f09ae334c6b0819d277a34cc3fc81e70a76077c0c383f71a9903162fd8601048e09441158d26815b14648a68677025e02b4291852b181a19fc06284f1098d03160978b5f015a148c2958c0d092e031402286f30dea0e5407186831b82327c66f8051012e4ef488c87df021a22ac0ae85bd0b36370c2ae81cf027d0e560978b5f015a148c2958c0d092e03141ca8c9f190a12cc62d819909d61f4c8cf88870fee079403484e889d74f3406244b38c0217ec14d812f015a14ac1ca8c8b16be327c2808523181a125c23a80c5008a1bcc37a8051012e486488c8c8d19220434026824902a6430c64e845911050e56078812f018a01141ca8051012e446407d92c124d90e5630085fb053604bc5af80c5072a12cc2758ca3025e02b423a8b5f0cfe430c26f44eb81fe066493644b3818a053409780ad08ea31b462f8c7718ca317412990c318ea013c22c82d2872b031409380fd24da0e5447643f388b245021f7cd7307de362a056c12f015a336c5ff431b8bf618046b1829b11190b5e3fb81e485a703fc8cc423f80a628820f1c70719ed02b6062812f008a1bcc2fd85ff0dbe08fc23b843f0a6e4754090849721de02b45af80b7130a078c31b90e100a6014402380550e7a308c34182d31b7e34946db8d4108b200ec27542d391ea337c6da831b198502b611f86f30bfe04bc2fd91d521de1b7c29b811b024211dc21f80c50cfe19dc263887f0d72325c0568d5d1a1e05547ee82d3049234b2169c6b91aba01142fe8fdd179e34b499f8caf009a42641f98d58815b0b4c062823f025e11dc33b85fb0bfe10fc33f84c70d72325c37986df0a6e046c24b80450c0202b40298033011e029c8c787f912561ae40ef932b03d902b6097823f08ee17ec2ff843f0de6475487786770cfe131c3e482d3018a1ae464b887f092e17f499f8c23213212cc6928285015a1f1441682d68f931ae48b882511a2112ce9a084b3050a32a41f98d1e89674d043e4845b198245fc66e42d3818a) (q (ReplayFast.packedGroup 6 0xa6e910836f1911094605f87931405090638886a0847f11ac97d4213a4e648b20ffc1b1270507860b68ae107562b520b6c3c507722b3a08cc51b0a5a1be208ac72d0c65016600b80ad08521bcc36f8059022a32940be81750a75045602c801701a202b4214867f0d021bd42fd86770c021b7c08a8175030606046668d070f0233d41b1816d0536046468084c101b2127c6308c73172a2fa41a590b7068233e208cc01700b204540ba86010bf605b414d8ccd030233d433b86df03061e0468380ad08521ae485b811918c216dc04a81e10eea17ec2fe860118424ca49c841e1802e018431384d30a7e49dc68441198c0217ec14d80ad085205d435c90b70dea1a040c0836319ea19dc36f81830f0217f490c812b09aa4e4408c8ba516820dc4610416d80b2045400b817519da035c630811b0255045602c801700c202b421486f30dea17ec300810d025605b46438c6101fa036406b8d0119da0a6c35c921919ce42dc6758173030e33d4182811524e64e320b9c0ad08521bcc36f853a82db1bcc02c80ad08521b7c0be853a825f02b421486f30dbe14e2095c03f0c0217fc5da4059802e02b421486f30dbe016406e812b025e51bc676412f825e04ac0b4c6e70d722fd2097c12b00b2037c6b98dbf0dce1b7c3aa8c4c82571b9c36f816908de016406f812b01ba356c0698c77243234fc02880171a02058c66185fb1ae60c944e88dc7025e1d4c3a28b7e82d3016406980df025631dc02880171a02058c06e8d5b02d211f44e8416980b2037406f8d5b2432371c9df812f80b2037c06e8d5b243234fc66180ad085219fc33b84c50bf617f46b9832516fa2d9430392bd26c204946a8412b815a04ac02c80dd01a631ac26a8d59082e32bc03284d71ac2154422193a510de12946998d5f0262149c647412b8256058c02c80d301a202b42fd86b902d2135462e8c8118da48646338325025e15941318c650c0e2dd2097c0ad0bf6010c09789a682d305a435c9219071a05cc0b68c8118ea18946334173a4321bd42fd8043008245e40b9825121b6261c4d3935f066610244e541738dea45e402080431a8e4cc46be832512f505a635c84790dea17ec2fe921902d205b40218041142245e44d4898b266202b4214860721824cbc1928ca882db1ae40b184790dce1b7c3a987e5254105a605685fb0bfa31746408c6718da0c944d58b7d1352181c8c4826318c904be3038c648257016406e80d3002e318467684d50d72486467593911a16329437385fd0dbe33bc3a983250e8a2e0202cc059189e015c6198017186e018405684290de617f42ff86df025601040bc8c55186a14cc08d933308de446462b8453011e166c0d7944882570164627812b18ae04bc3138168825f0164627812b18ae30c40978c3282d3136c62880d9185d04be29f80fd00c204c43ea87e1025a30d40d584db185d04ae02c8c4f18660184095853f186203f409887d50fc204b40d78c34825702b421486e70de61bd437685fd0dbe3474237853880b330cc37386f30882016461880fd0256173c2bc812f0aa230d40d78a50825f15440568417032a084a095c0591866005c61b8c57025630bc0e4812f18a203946209219187e05a405684290de61b7c0b1853882d330c407e8017186e018c06881fb07c210246a88c4326f20902097cc570256135c617412b80b230c405684171866019406c80d718a2310435c8c59025604bc0b4860718760a640c84169815a10c443587df026104be00b8c3701b2314406b8c41186201840bf8c3518920b5493582fb060a4d8461d412b81b2314406b8c410d72316400b8c37186203f4056841700c2019421486f30dbe153c29d85b9186a0b5404a8131258e1f543ed87ed10ce05b42188605142d0166619806500c602b402c853f0aa2152c62b8c53025630bc06c80d718a2310453a86b924321cf462c8c3f0c4a47948808642825714fc00b8c3702be034433f86f302d20724628817903f603942da8c410fae17ba02cc0ad085219fc33b8059098a31440728c41243230fc00b8c37186602b40bc8c55093e310c1928b6280b3005c61b8041015a105c619806100ca016461780d718821ae462c8c3502020b5409687e70fd621cc44e84470c4a30fc02a825f18f205cc2c08c5280b302b420b8c33186a04041098c35035e016200bc065015a036c06a812f02564d5c61786b92432316461f84d5189e105c3128017186630d4080819702d2111c959934482d31354627855100b3135c62b40178256036c09780d5185e486461f93570d72316426a8c4f0c4a014405686e70de61a0437a85fb0bfa30d400b804102b201646248363174a0d2c62581cd203e135c2b78c57154e06741318a5f0c0e30ea02cc12b01b604bc06a8c2f243230fc9ab86b918b213546278625015a17ec2fe82991876181c02c81cd0806297c0f08bca80b330d437386810dea17ec2fe8058802f036c0958c35025e03546179219187e4d5c35c8c5909aa313c31280d1015a1b9c34086f50bf617f40b482991876181c00b83f700b3312c1b2819b174a297c0e787910fa22df200bc12b01b604bc06a8c2f243230fc61d81ff015a4d5c35c8c59186203fc26a8c4f082e016401e808f002e21dc8f2416983be0622095c12f01c6034405684290bf6180401f829b02d21a0c14f8d21012e362c66f812b047e) (ReplayFast.packedGroup 6 0x271c8038012803b004c0218045003a00d44b68699256900d600e807b12e200d438185f312b601bc4af807907c226d402090a507ae1a7c2f585e5126625941628966803b007434f8041007d007600e807907c201bc03d894f136a465c852407b8f3200d200ec07b006a0b3c1bc801d00fa43e401f91750f2101ee03789b680f309044bb807b12aa0b3c03c407b802601e4165839b25e901e601a806f0482270c1b6897707c2004c00e807d21f20b544d886cd22ea287a037c0130e363712020c3a100dd007e38283712685004e4c18013138e007c01fc0350f3227ea01ac3a11405007e00983a1008a0acc00f8973142a2754383806f0d3e2544945821106ea2064418925b135d007e02282b300260e84386801f006a00fc037869d0f9227744b187311252329a01fc3a104821a844f0403587421a844e2401f808a01049c5870d0566004c120807b00f2007400f807d00fe43e48ba8453006a00fc4d88a190d0a275a01fc07d003a43e48ba875f008a0acc00983a10e6201bc3a9869f0c7600fc4e589cf127e2bfc2f982110d5e09b424e403f80fa007487c8045056600fc65387c52012269a01fc07d003a43e449d90090c0900d603e801d21f245d402282b30742010c4b6896112b625bc604806f0d3e24ca00cd27b04222672009c0131306006438683a100de0d9c1c0861b140601f400e90f922ea1a743458045056600fc4b483a1133e09b410789a7135200d44cd420f93b209b41d0899f047a12643578ba5041e27b211ec9bb13d6083e1dd85bb0bad00fe34f8944802700641c080130a3227ba009c9a113061c1c301801906ce090400e807d00fe0ba487c801312ee25c419b820f1a0600fc499420f848225dc31d863d262e25ba009c98305d21c1c301801906ce0e84120823d144a245c51189bf0d1a083c13891150776175c4a7885310a20e7c10883eb0be220c4307830b05920a44a468463029e0cd40099198847b09045058723066e0e8400e823d13820eec51a86ff1436254439b931b2306134c94e423d866e01f400e90f905d21c1c346820f047a0844681863b0c7a183498b9115174908f63468723066e01f400e90f905d21c1c02080450eba24f48ad854f222a175c4a588510b724c5c45b91250a69083e301801d00fa01fc01fc69f253a0b7435e866100371cdc98d84d32305006600c8983074200fc02188170482006c1078a2712a24c541b789c0841f09043e9837b127a4c544aa401b874201bc34e8045056600fc0218817003a01f487c9175003626bc4ad893b134e266c4d4875f04da00d63578498803701f400e90f922ea0114159803f0086205c1d0801b12e6254450a8a1b046a1bba00dc2e900fa007487c9175008a0acc01f8043102e09043af801b12aa24cc3028949262a08d411e8fdf0c0e403200dc07d003a43e402282b3048201ec03c803f008601fc00d8a190f8a25b498a8235137638147ef82850d99006e03e801d21f245d4120804304223f7c00d8977046a287a00dc04300fa007487c821100f6006c398947b027222e200cc03f0086205c1d0824100f6006c00e807d003228944c7894f14460dec87c89ad0a32284c10888b9027a4f0c09c4019930600fc0218817074201ec00d801d00fa1c041c790f90a321314a3d9301003204e44dd89c1127a26541bd82111171006600e803f0086205c3c6807b003651ec09c807d21f2268400c8079019e0e8419b8723006a2544499891906e23fb48018e8507de0adc2039016806b0bac3b283a5008200fc01a8043008a0dbc93d88b91c2a40d476c8d6520063a1479d8851041e0a148d2804d012203f480b841b0f3a101c3ea91391f6d0e862e585d907411e464d089f50d9b09c436646cf8e0e484233ac3d71369176634d85cb28b9153e138826f12650e86389854e873f284c4df9325129d0e3e1208a0a84a31a6c360424184a209042ec879713de25a405f869b26060e7c1d0838f1306251436789b68bb31764128c2511405176620c89c689373f8c1448e0887c7128c81542518bb2126c3b782510a321a4c3b7807b00f201f403f806f0d3e46f44a289a123021f4438189b707c616e4341449b8bb2146433a849b12d119d63b7803f00861a7c0378791072e205a24dc983128a1ac43b0826d13de12661bd86930be6084424e90ab093247c448085f10936234a24cc499094a4cd433a449d86f61a4c45a88bb1162235440e88ff052212748f8449b89360a422ecc5d90ede01bc34e89d88f231e4c3c847d78786486a3e9c04100860d9c18891868fa30104021871b06fa43123e4c69d0d3e25023e2c045056645d450847918ede274a3bac2e90a011a8634e806e8d070efc1b98b008c8747c48e690aa8c671c0c87f461b8082011430d4631846245d2313c64d0ea118168ba894a8bb31dbc12845a58e5244222bcc5d121fd15be137836b0699153e03d8041008a01fc29a92e70a75146602180450e2e1a6431045018be6469a275c4ff22ce44ea263c2871fcd131603d8041008a01fc36d86e90e72166429c44b5836606ac79144b39cf206bc71d4443894218c21f7c04100863ae47d383051f6d0f8e02080450e3645e437b853a873b1bdc29c438d9ee648e478c434f82ce0d3c2d2438982521b121aac3231d590d060a98ee286271a5455b42d5944a26c48bc904b05de270a14fc70d0ea1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8476843278b960e0c9d642fd9ce243e2105c6090aa218aa0f7c265062d047620d86c0822b172c08a8c1d0b72172c27e851d0b86255c08a811d03de082c1938bab18220db42f9870305fa23fc8d282ed16f50c9e5d5836d05fa23e486493e7167e19e45558cf116f5082e10581ef022a17242dc8be716f62eac5e48693064e147e59f82bb15f90c9e28f86f70726439a105c1150b9630720f7c115141e07bc5e48381104d07be08a85c3180617245f38a0f105a172c60e8b7b03de047428e86f70b720f8419382fd11fe23e441891a9113e520452e9123104e244c1b28b3f030e2aac1d2870505d20ccc48d86cf1872496c2848c1104620834105432786ee0de459f928d15550bf660e87a918220acc9ec41ef822a14145fc41dd88c210c208ec1150a0a04745fc41db83b607740f7813c85770eec00f411d8e4202fc39581150a2e1ba43708627182d045634782bb023a170c2e589570a2e141437484fd0dc202fc3a8863b05fa2cbc382864d16d62fcc174811515d90bf628b86e90dc2047405f85c30b96172427e851d05761a3c3a8863b12ae0c9c38282fd0c9a2dbc5fe82e9022a2bc217ec2bb0b86172427e851d0a2e172c4ab868f023a02fc37086e90ea20c9c382863b05fa19345b18be105d2045457242fd8ba20aec2e185c909fa147428b85cb12ae1a3c08e80bf0dc21ba43a883270e0a1c9c31d86930af243b41b38371114a228c1f582fd05662e8c4f8882685fb0bf428043278e4e18ec5998b2b0ba20acc32690ed161a2cdc59c88a511461eac38186ad263245644878787064e23a2347c7110dee147c08e80bf0d1e0aec2e185cb12ae145c28e86e909fa1b842e487950ea22ef45db8b5b0c7619342e882b3178643b48bb88a511461eac38191592632243c474832709551c4637b851f023a02fc34782bb0a0a1e545dd468f8726441a15dc11d0b86172c4ab85170a0a1ba427e86e10b920aea334c387104d14de1758500857716e405f8bf718022f9431084830a6e22943d591590ea218ec48789970c9a250c6078c150d1e1ab425590270f720aec57d411d8b86172c4ab851d0a0a13f42e485b90f262fdc3108c0117ca14dc3d5890f090642cc38f86e127ca1e1c1d2811d15521a5c3888669182a303c49dc64727f904761cb811c8cd317cc33447118bea1ab4334c7b904da2bea310c5d1180114de60090e917c90e8e334853686b3163405f42bd85060fb417f8a6c84170af4105867d06b2188438883a2857b09cc15e4237a8b60bc487c40118296116ca0f400d86c64b3437a82f7112d002e12580110f9a0304005800d046d24ce0e2813a925704042a4812c92530f0c91d45538e6623ac32684410ea215ec2a944ab8d5a12aa48cc4f72671026e04d80ba922f121498880eb2132137a482c763165123f60fc81f70cb9199632986ba8b4719942d148fb8e621d5247ac2e923e523b6382857890370c2c40d829082d704040d6816a8c1f0ae4307484581ba092c42291c28027004c55348d98026476232ec0130cb91596009856491ab004c98248bb802651922e3c0130b8d08960098224912f004c9034489802612222e2c0130b89220e009930c90ff004c47d44938026124a309c0130c252106009884090ef004c8b442b180260ac2433c013261120b600991b4904f004c8d84437802610da40ec01319d120660099188902f004c8084809802645b23f7c01321251fa6009911e8fcf004c89444878026121a284c0130a111f9600991188fa7004c47e47d180264382019c01300650236009808c87c71f441f1902f094240b21f1c4a507c51f467088e0f093e38323e7c4a11bd91f2637587548f8b0a1c1418dd28f531c0c85647978ed24fd217ac0130de20bdc17a8275240d1e46009847922bd1dce2328d74843b013c10e46838d2a1a0a24cc75f0931007e175801e8ebb1d7c46c46ff82a61f3a377c7052461078e34881e282db0f340b6429b84de0a6a350c36f18350c1e38283068d171a5465f4685890a524a30dc5d322750cae1dd832a8ae70dbc2b944cb828a132a30ac0ff26e50fde07583f68c1f0354413460d87aa1dca1ffc50507fd181638d86148a271d9428945eb878248520f4c76303d1176639d92fc8baf1c1c68145738e0e4d222a7c70125dd1466380921e898b2d7c44b43f38e521ea200ec01308fa099c8c44009a3f246841204005894200243e080a7000a003c00e421d81c60fca059c6a50e2e10f4240820d043a0c2ca298013087a142c284848701661322260c1991c991276282858d0479106e33d84de87ff015c029858d0e6a15d21f7d137104613c434e84850bfe17f405694150852137c9dc931126cd0e8600991371046099c278848511ce137429280eb08e2438436f86f30dce18dc2c989050ae50e7e89b882304ce13c434e8485241a13040788429015a445c17243178e360c5a1c7c55d23b90c5634e91750bfa04448d9930728c6121498742d58ca21af2169c287238504b60cb812c8593105c22b8430858b00dc06f87b28483069c0f2423d8e1a14da107c15307fd081622f8467210501fe39a870d147d01f60a782d280f72ddc5d34079829604b2037c013011a099c3a9404580260ac43a940438d32194c61e40418e360c4418a8263040a08a201fc26f2882445201ac03701b649e200ec03d0942117c89a4013803a) (ReplayFast.packedGroup 6 0x1bfa0f0c1a3034e39320b6c1e102da0f041da8b8c8cb71c2c32d875289c319fc2704b818bde123c9f44945928a2aaa561cac3211a38bc250908896ff2fc49288c108c9708fc32590988947385c25184a520892b0e5618e27093e38a2561c4a3094a4212110c22115850be61bd836f1729082696482f904120aa25bbc26316ed247e01c891e96fb2e742dd8ba896ef08a41174b2196ee2c840ce81a31e152dde7bd8f21035e3f6a5b6c3730d992b6656c85bb15bd297e0328a5e96cb11e42614ab7861a09949444305860a2ada4c3c9870d112d7e23a8b51847e108c26f4a3f826228fc79f4aa795f62bc42dd8ae48a7b09c429e4a5f840a107c5538a5e860b0c1476a82ff1d89270e36f86f50de620722dbc5b7248902de05b81f1031d20e641c8b510332270a5a8ce5f032e39225a3c24d201d2d067418f8703563cd259cca9106f62c8a594c9db140e16ec4f4406f81e201ba4cbc07700e61662426c84d132e06640cb8e4692db25b45948199032e38fa594ce6903563c4a580c0e92755259e075806e90733c7473981ab1eed0d3e27f834e89832c044b384c110712c867d181971ed12b865708f9f032e3d7258fc50728e5002e0a4800a962f19dc33f84c8845308a487349a1a63a50c44d0422984520c4251ac6f50de628d23e9c2730fa5210642090e6860b2adc18283011fc5002e192800a961307148b04aa7840a2a9c20f42f185e20c5a580c9671e15082e396823504152bfe04592ae95db099c4ad4ae1833606847874ad5a6663432157c485251d0a8633b8681055d0a5614a82a10d112b3610280db1c5527b633d91e093b327644f64ac99d620c8c7734ac38e2e4b0a471c8e327b62f1a55ec37706f62a3255bcfe5202e0c0c76b4a7b86f60ddc53d474f9e7640cc1949002854b0a943a74509829a450a213c0330a12109a553c46308ba4202536caf921e24ef24ebc4a513ad297e8458457210d27b64f68e9b02923ae251fc13103fa3ca251ec039007600dc6f04a199432094c12d8ffe9337293c51e8a52871b266c1c64a3d8b76296a4dfc095137d28d608687e4944f04a45904a25a77a04c478449979cba067c783448d834e38e210ec4e109c61234229420581c607943fd87fd0f6a0874102438d871a265c72881b71df5288e0cb81a103463e724ecc14d13b1003e01e87b50f8212949e3800f226928864ea8bc6943f11647ea49cf84a60c0c4e74a1b84ae0c044e74a15942a3f0c12a8fa694333fc412a9052942b094c12d8fac9427015412f808c9423284477382551d8d2846129825b1d99282e18083031e4d280e27f933693f73cdc2508f3893c3375c6f381ab1bdd272e4f089ca93eb00e48ca434193060d024f7c09123f127b60a7814d028a3c524f5c45f0861256e028895a93bb03444ee8051011927864f08199032e38c24f0ce9b035638d24cdc997133606940d08e38843f087c18849dd93ba278406f80d91ba127866fa80d31ce5277606d80e301aa376a2dec59b0b7927660a981471d41275e2a893a48a271cbc28947258e4a1e1a4eacbb70b762ef24e9c3731521274620a816303f202324e7c14f25620d1a4e5ce331d66067c74c49c7897240724e2c05708d602324e1c19f1e1127061428aa4884b109429d49bf92f2030a08bc14d022e43c48db456b8ad605024ddd37b15c126de34e90949287250c59f49b391be48fc09849b188de15844d7c15d0b3126b63b4876b0bdd26ae18083051fd526a695182c8934f054c7f449a1a3d200ca2bac73b0ae90a6ea05829a8a7b120c29e499d9cda3dc40d58f1693373c147b9819f1cb5265e4cb81b1033606b471d4997871a06640cb8e4480170adc00544b5896612d40cb819d1c9d12ce4cb84b50965265e7288efb03723df23e2c7c51d06375c1448e7c819303243c5400588be00124cac6eb0dc61d4a4c7c6eb0dc61d4c32c865b011905be0b3816e879b0f3456d498b8a0a162c29c401380a2004a4c3c203044d039e23280e6930b1b8c37b8532930705440aa81571d7125ee05492d1088925de025831d018600043d2497382aa4672243c20100aa11dc30b8dfb0526121c21149718a9603f444a496f866e02fa25ac199096925b672a8f6d033e3bfa4b4c02d004e09f24b3c1271072065c0cf8e6292cb13fc8824945928a2a8a4b1caed0ba22bc24b0c4330a711c9639487250e4e2db24afcb0905da2c524a5c2eb129507d60fa816492bb11942c4495b81d602324aac9b50bdd25064a08a5d17f2174c601495192a2378c0718dde92a3037c06d8ebc929f10a497680ad22e5252e1748b5292930154130808c928b174454f494396661744597494192824fac52949418baa427a263d313098e0a0c1448e12898f131c701493f8512181c55247c58f8a39fc1428dd88d4330443508aaa878b0f1449ecb7b159a29721e2c3c5077e0f2c52043c596a60f1451d48e9807a00ec01b8e0091cb23945d5941d16f5239690283c3077e2b1a454cad5145a0f2c561489f877e22a23dcd3250c761d623a8cef90c0e3bba388cfb91f520c0c75d46ad9e1a067c732468f8c0e118c9234525969a0ba458a43ef962e0ba45a843a187420fbc29246799fea40cc1818ee884530bc4114466984ae304a315c533085202b2313c66923a914761d882e90ec613fc09488e5106e48aa20dceed06063fea1c1cee91db2)) (q (ReplayFast.packedGroup 6 0x5547ca80b5031e06340f483e10a8606540f387fb23460fbc39e906d024225742c4906908aa03cc43343ef831a0f847ca8fc90a864f4c0ca9071017e0fbc538454382aa365409d8f4f032e040452d8a5d14a229045158a3903ce1c142a1826f0fee16949a644fb89f602d605b93d3217602d446d9070816b07a405b890f1fb6063440b8195211e063c05a815504fe0f8409082dd0ee640c4846861909ea2c2240bc13b1642205a487c0b727a6236e0c78a1703d11fbe4b18afc87df13c43b99068875b250c1bb83ef075912563c9897687df0dc461e43ad97ee2e5c1b88b2e83a72c2c1f740b7a75a02da073d1a1249502de05b81e9075a17bc24a818d031e29cc0e980972522039c47287ef2895074e0c68a73092a0eb42f78195016e07a41f081d5079e13ec8358fc702aa074a27dd0bb1189074e7e38e8d01aa236a073c19509ae074c26d90771f3641ec7ac90730a96039a24ac1e9075a173c2f790c7031e02e424a84fa91b73e4c74689bf1f8d13ee05f891317ea42ec37e879317f2300c48790fe89632bf43c98afa875b07a443b80b707c20eb40c78b8125be4fa40ca88c5096241ac7e3877320cd0eb694a81e8870b1a349d742978a9a2dba05bc1e9031a063c05b88770bde29cc1e7944b218e26840ea802b0fde4a4205bc5cf17020e140f4818d14e6063c85d8121142e2ddc1d680b7090a13ec14b43ad918a34bc5be88db252207541d28aa711c2457448883ad12512dde0c680bf14e202dc242812109e20a5a538cbf51a5e2df4489854d0b762dba50bc0b91a5e30bc4bbc0bf092b13ec94e438583d24fa424a867b0b82063c94a838492272e3c5f3854d16c5243e5d58371167d236e59e8b330b762caa462c8db118a0dec65648db967a2c641b98a70918b2aa41b78ba8902f290452d837114711ee6a0b8aa9181e4c9459e4619a36e038430c431d85262dda001c31d12ee1e943e6800324911c3e7be81ad1e451ade35b82dd1825082610486f88c570a1471145a38cfa4ae229bc70f0dd6441a27dc75909271ae420a41e983d20f6e36f86f30c550eb6393872916d507a69d681e884e71d9429b41e983d21fa413981e9031e17049f4867b092a0e1625892eb0d8109ce0f482730f720e149e981e8870b205c5e784fb187e205c1c291c5031e168c0c643858b9e2aa41378c1d075a2fdc3938a5b07b62bec46d8fc50d6224a40cc88c5121909ce24982730709236e5fb8ba9183a296c57d872713764eea40bc1e927a607a461f85cf09f6205c2f18a4a902f2a445c48bc904de205c8aa8b5a902f2eec393915d122248f456d47b98bc607a2347c793017d13ee34f81e9091e205a27cc4fb09f202322d1c13b07b64da41c6455384aa1a3a1cfc507170216c21c2c76b223907a646d81e9073e0e148358fc705ea154c2e785ef032a168c5dd8bbd178e2edc3b984ff0d26285c051818e8aa741c44a0818f031a4a440ebca7303ad0bd634f82f512250e161cf81e90f7201ec1c28c4117762ef45e48bc7176e2a4487684ff0e4e0dec45187ab1646222c487871b0aa62d6c5e184ab07922b6a1c2c76d27b6448c0c7867d04f6026c9758384988346344a283792359304e079809a91b7236c1cf8d2f0f2a288246dc95717ee30045e38c1d0e4e17441cf8be5090601ec3dc8aa90d2e2bec5bc88f1104a08c48ba8c148f7314040f4439f873e07a2280c69f04ea00363b6800c83d342ec2808c3f1b2207a42d1cfc707fa40ea0f4c95717762ef45c48bc9178e2c8c8c6872709fe0bac38288db03d21eac2d187768a0330fc03d85010f722f3e5e78baa8f73310460e83ad031e06340518b3d0242310c5f28c4f1552304c13787b90d2e214c60785f1284e010a627c0b50cba1d62621c0b925d22aa43dc8c0e98831e5459f8d2f25d245dc9e787b927962aaa280c95717762ef45c48bc9178e2c8c51084ff0e4e0bac97491770a0221443eb8ada987f42ec1b44c3d8c4230721bbd05517550da61b4837717120dc4591436997522cf41b48bc686ef0db41bb8b1897eb2fd45d44c3b8d3e1a2261cc4f1290930ce38f8b12986330445d1854d16e930bea0b879317eb2fd460e4c23879e0762604c0ad094a127c62840c5815a10a405c8b16814b31546af8c09014a03143df4c21a15651541854c1f8f32296a5becb7d171d306e7808e57033e3dba609cb3d24f62aa235fc47d08f21afa606c79314b930266048fb501ba37da604c0e101b638425b2c47516c93016056846308ae36f25fac54d16f1004e4b380130d812fce36689f6979f1e545d44a2d80a2015c27142df8f2a272216dc2db05be02321dbc3ad076e28b25e5c67b0d812f163ca8bbc976b17c49454bad89ee0232585c2ed05d62c2a5d3c7a9154926ee858892880331a4400c496780a2259a4bdc16322c1078673b81e11ed2067c74b48a9836639ba44fc89f079222a222cc45912f51ab62a68ac6896b4dec9aa89ba8013025400444b3882e115c223448d896a12cc35681a3091904b6080812c9613091c04642f58dea0bd2120c0d50481001606f80048013038c00440418806010256ac15b16110d060a6834082df0efc0b7489f8776227a063c0d9018d24ae0aa892a825b051c09644e1849249c21c8cad509c1087e1c8821e8c1b17943064b8d829649a221bc6f7086d20961d78824943f119c50f46ff8ff6) (ReplayFast.packedGroup 6 0x259e4b3913c918317ec5918bc71782230454849679a0e32146af46338cee1af41fe86f52656105487390ef26f22c8a1fec0ad08521c3c6448b17190e322489e81610e1e17f42ff858d28ea0d9c373867f0bf619dc36f945d07fa11e4022896709ca173c6f2863287fb1b9c36f87530bfa17fc89e858d28ea322c3878c87191206040b08b11053211f41338aed13ba0ff460489db152d0ff66838d271af20ff44d34c8b815a115c22f8db487fb0ff46bc4c878cee1af438780ad085232246438b1783022c5a643cc89227a0584387867728ba453423c86e70dbe197c0098c8719162ca454b4c8b8e1e3792644c70f02e5321e3878d5f227a16346838677265a1af4642c0ad0bfa17fca3a8db908ae013c00b873d007a35e40a990d304ae450c7ee81951a8647741928cc698ff320c8a1470fa88e1b9c36f8753227a31fc2c6865f08f20d9c33f86f50dda19dc2cb85c30b92004c38785fb0b9e13dc319808c98ff1b9c36f8c7f0ea5320e0a68153192131fe89e914d08fa1b9c36f859712ce0e42319c9e3140e27c44f4863313b52c4690c8b10908b02b401e8d8f19ae31dc6248d151a9a34dc2308285009a211249fc2a1015a17ec49f40c5818a145263dc1d107bd31e600b8d0101ca33b20b8c0ad085233d49408c4902e2335a124cce7049233aa63bccf502aa363a63ac0ad08be11846df4c7384ca516a49fcce719ea30dc49f8d0a98db34fc1248d2098d74e9c2cc4c67806e37c2632c0bf13e218f44fb46bf8cee1afa630c07700ea18da3d9cceb194a0164056803d26821ecc409939109c126c64d88cef029232924d8c14702a632ca178cf4505e243e226fc15d13624f4426f490f82ba4f444874c1f8e8a154a60dc3c707822d4a35fc55d0d7d26be34c92b8834326bc0d681a11edd26be78a819b1e011afe35f89ae899f1a2426786c0912f306c44b8e6b03563c5244bc199032e390213bc7451f2d00860148021004e09dc44b484d9496307c05f48398982213424f883898bf31743a3903e98bb1d143a1903898b73fb47db4c539e06067c72c4c518e861d1c8214c4f8d864adc3604c39a772121484c8c3898870a9ca1a82ac8aeb11442ba4c23982a1e4c60b44b1896202fa3a7cc230e9e3d0c192900a8e7f310c10480bf1296505c5fa873f0625310e104896f14f9310633e86c093cb27943604c3fa59602fa61ec7451bf12d1e12d8b4698471d3c19183211e592f3e2c781f4867702fc19d8bcf16450ca67508ecf06523b6a609d033182640625c6d4610c71260e0258b8c86830d044c18fbd029e054c75f45938b2616440464209817e2cfc586854d1631041e0838208935726ac76482ff1db5304e7458f430016402a113c265044d2f3e19b8b5a8f6f11943db458788ca161a4c3c3d5136905460a88ea28d474bc413286a3130d15062a0938485230844348829096ef0cdc81e429b85364c92151c43d09020a8c15746658d3219925acc80908192c8689586ba920b17d435789048eeb1cbc3ba4b09875e1abc8fb4ab78d620f2417491ef28512a363498a8c85370e9414d4a718e4e219a107c7f7041d28b69dc909928a1285e1e9878e93f31c5c9fe49bf8d4626fa1a9c3530b55270605193b8937f10f438b92b886a71d941a949bb8e861d14820497789fe198a2d1c4390b45258e3828703166d25763cc8b889227305457d833906551fbe0ea84d703b112d625a87ee921f504c35d48dd96ca05842cc453186660ba41d7853091b71cbc17691a491ab1ea460844b5896a4f5c9f04867878626ec470481b8f2a2e2220dc41b20791dce37b87728017035c0054817945a1ffc47988d48fff19ec35d47fb8e36439c37587528dc31b84374875285a70b4c80c47ef95fa2d645e444278fce109a3e9c9f909bd1096a3a9099084918669d392a0891b18642468fcc8f7f12547b981bb1df51eee73681b31ee11e6e16e94388ee720b41b240a184f60282352cfbf1d820c0c7d5466d8842407232bc66d0b3606b472742d3a0c23fd44e08e2081bb037412b82d28cab195c32a808c891f123c73540b7816e1a947e5470f89ca193468e46a5816e3de40d88e748cdb06c42cd42d3850e1efc1694619891a1c3a2cdce931f3a06ac7ad4573a0fa3d940d68fa08a8f11dc4a445438a86066c33645439f3a0694732448d891a288c78681a91e0913ee15386a5156d12560d781b51e31123e7b781b11f7112360cd81971eb507a60cc81971c85075e3b5848f0fa630ea05bc0b71f32066474840b78336069473040b5a75a02dc0f480b503ae21dc4a0818d14e6308a0ebc0b5016e07a443b8957031a063c5398c2326d2123452d8a5d14a2294c5188a3b0e4e13fc35883c90f0e242c484912121da293c05c862714b628e40eb870505d236548d243ef954616ec54c43ad84ea51c20ebca5b14560dec51c40b5a17607a405b80b507de06340eb83ad021e063c0ca83e127a6255c1bb91ad12860bac38287ef092a41ac7e38d911f26079c3fb87ff0fc223744958f4d039a41741e18bf90a8e15043dd882f06121d1c3cd449586ee1fbc13891ad12861c1417580a3092a2514948869509f6206c106821100862dfa27dc377235a02fc27d859b285d13ee4a289430ae6519c5bf4495a35a02e424a8d2e875b02dc05a90bb07590fbe9e98940875b4f4c1d640b5a17602dc27d8fc920da))) (q (q (ReplayFast.packedGroup 6 0x3149ac8dc7093e046c092803302d2316492b888109d105a601a86770dbe0604057878103de366a052c013025600d40b981e114ea11e40b081691b9a18042ff811b024a00cc0478299014a202441588c2814b00d42fd8601055208b413f932d01490aa601a80ad085230644464299806a19dc36f8181015e1e046c981efa49e23120f0c035025605cc0b0816925b105c600980bf0bf617f45ef863d17c105a601a8d07002e004c056842925c20a8423e812f1abe252412382651af24cb46a1815302e226dc0b44171806a02b422b845f1b72370499984d50f86078463e800b198d05a601a8d43009a357c056803d2172443413f91c9252218ca097c013246d04ae01a83da818b004c33b92e10d8100d62e58035002601cc03b80c50b32004c9d08c3e818b00d40098c6100ae014c2fd85fd14b2278c632848a806b19dc36f812b030a1dec095812f018a04ac0bc8185030600d40928fb2825f04bc09586770dbe06143bd412f825605e409790bc806b00d40958185249e149c09288c519ea31dc0b8412f825e1a0433b812b030a0ab430085fb0a2a004c92786f50d821054a2d8a8b0a4e1c3a097c183025719dc36f812b133205a4095803503de004c373878b25b204bc03d41ef82d204ac00980ad08521bcc36f92e128dd05a633b86df03de1dec85e81ef0dea1a0433b8299055a18042fd85150632004c01a86e70f1605a4161429982fa04aa0f7c17f025719dc36f812b0ef604ac01a81ef00261b9c37a878b058635448738169a6f202fc3c98b3c825719dc8b181ef05321bd418b812b06ce00d42dc80130dce05a41c084030f16239439f8d6a825707bc9c0803500261b9c16e812a8543004c8fd41ef806a1b9c33b878b229a07bc35e86770dbe1dec009849300f507be33b86bd006a4534373878b0586004c37a85fb0c762d240f782a108260e941c0839707320aa43c987b88553004c05f42a1806a004c373878b0493511c03d4169806a004c373812b8f1601ea01ac637049200d40bc817f02fa1ecc6a882a10dea0c5c927812b025f07dc1708791025d04ae33b86df0ef6134c58880f90d7202b401e8ad503f64b94471805902864cec68a85531b3500d631b8249006a03162938168806b18dc6a880c507c2092435c84d3180a2c442fe8601006a4ca4154812b127e320c277412b8d7218042fe840f26520aa46a883e109a6301458884bb025607443cd92eb004e4e6409740358c6e03141f082490d72134c60286e7030e100c1c0878d17fe11e45588809055223940ae8cd9189633e401a8cba818b18dc12486b9002603142938be2818b18dc6a886f5062e09242698b110d7202b401e86770dbe0ff4927877b018a0a8449f88e3002e320c68a8d9b183e359a062c6370cee1b7c1fe877b04921ae42698c051622004c062812f0aba243a1fec1870dea092400986e70cfe1bcc37686df0d7e004c31b82490d722f8a124c6370cee09240bc881d0d75092633b86df108a1dec31b8845249e221c12492d882571bcc37a805907fa04344b3812b0b6d09261f080130dea4b8455a929d156211c40978f5f1622060ca2d88c50491221e422924f0c6e4b6400986f525c204bc0c1888724164d82443c6f528b60a841b491491181092667a80170491211631b818525b2207600992e1025d1afe26b881d0aba137a31bc637030a309431b81790c6e149c31b86bf249e42f4340867703060ab400986f50bf6180428a914d1516124ca2d870f91c6211235fc1850c6f18dc33b86df110e1dea31bc12f00261b9c37986f50dda19dc36f863702fa1afc3874637a17a221c097801308fa18dc57f8013082a230e9d0807a910f004c09786e70de61bd437686770dbe1afc0c3870f903a135c360424998ea02b4214928118ee09220b8ccd71b2e06740b844ef815a00f400b831e84931c3c12481ed0ffa22142778c6c8e1f02b401e806d063e221c2778d0080271c3c4e180ad085219fc33b945d002613246f28b290026269c49c81251f6617ec4e188c30d021bd41b189b90e1e19dca2e8d9318aa349c4de828912a524e638781728027004c387817502e51c3e00989c302f216e434086f50bf619dc36f870f0ef605f41b189b921ce230c7d99379131225f44c8893912b20bb41dd870306270dcc18949c38026270c37386df227a058c0228013134e44f40b186e70cee1b7c3bd8b430ea5270e89e8013229a007496c49b19b2635e41f68d5e8f671b9c37687b2934f004c387817702e5223634085fb0cee0aac8e48aa48f6707240e289c28c67357c6a182b718f90ff660282a9136233bc3d98ce6872302b468a86071b350aa6154825b049e34c2154cd7d049a351a062d24f1aa24de437a8317015a00f402c89b1146a4864057888d11c6450467a8c9519ae1f6c5d84013818a1b9c36f87530d72004c89e80510721004e06286e70dbe1d4c13386b9227a11f433b82a902e605840098390855344f42cb80c50dce1b7c3a9913d08fa0ff40378527031103161fe86e70dea1b7c31989a70552516c3a985fb0c020312154c3fd0551269e1fe8f850d0219dc319914d09760ab437386f50bf6180436f877b0ea6105428a945b11810aa67c286e70d0219dc36f877b0ea6105487782a91181259e056803d18fd18ce33b86bd0c660ff433b86df0ef644f499584150a4e16344b38de51441) (ReplayFast.packedGroup 6 0x2f45d2825107a22ea20f6c0eb019e136c014931a817b0f44568862321ba100c1e983d1080e08d40f68bb3148a43445d780bd05ba1c541638a8721962c741088fa4858f2ebc16e8715150e432c58e82111e4a067c73d40bd85960e9405e8a77058d07b6357823508060f4c1e884070c6e291c8688a43250a231c3d6862d05ba07b231bc2350c46437420183d1080e0b2c1d28637017a0b1c33b87451e56065c7c146778e8a3eba31bc6af046a0b2c33b83370e8a0b4431b88c70f5a18b413682dd0d6a2a2490b8a6a8cef3ebc740819f1e5518de11a863686630f4419889b88c6f0b1c7d8819f1e650cc620183d307a2101c1d28637134a27f433b833106e20dcc33f80bf05960b74138894d170608d4357862d10421d149b643318d020cc478d89748d033c6c50e433184e20bb439682350d5e18b4410881f23524444857833121521a04497892d21a24a14493468180aa0144340467785da27f402a80510e1219dc50e892f12ea1cb411a86af04e218b4410881f235242bc19890a90d034ea40d58e668cef0dc41b986770cff256426789348cef0dcc39882710cee1cb411a86af0c5a2084888918b0c5119de4fe898d099e253231bc9fd059626945f9896a8c6b24dc89688088c670dec367462d881e10541d291be8c4b0be40a04601a89e09940ba82a68bff04a436384ef046245d405f45fda14a02fa2fdd11515f916fe3ad80be8ab7191c31a931f0ab5154e0a081090aa50b5639a870d0a0a0aaa128c69b21361d9c39b918322ca100c12882d508e2134c5c645a184e21cac11a85a0846f3d1411b44539e8e498c22941a7834e1eea2dbc6951519162623e87ff11e512361388d228257174c87688a10c3502b6246812b015916161cb92948aa71c6487345438d32195435d452186f643fa28ec5f30e0e029228ac23122ea301a289c6930d1a2f62281c26d093113ce1c3921c89df1c8c91444eb8a061612274c2e923e9138e91e826d2145134659d8362899f0b74885434584ae20a41a2412f825e1d1c6f444bd8bea09c45e9402182ce4362001c00300411256001947c8917000c61c448780064e72238c003099d10de00186a2820f000c08341d78006075a216c0030d6d0a56001829487fb000c61d431d80060c721f6c00325ad0a9600182a487b7000c243409b8006026a149c00305250eb600187968233000c08c43998006517a1c8c003222d0dfe00184bc8637000c92e43198006148218bc0030c590be600192d485e7000c96d409d80060272161c00321c90ab600186888557000c37c4123826a048c0fa42a9866e23d2150c729156d0a6620b8446851b11942c490e30261093e33e86ba804722cc01141ef86fa48720f6c27104da28a20f0cc51137641fa0d4cc5d18be41ba0d1c72509561ac4519417385ba0dfc20a4171824605920b4c7050e062c92097c12f1e3e069c0d18e4a825f3a547ec40ad891a02b43df8a231e0904ae0d487be81bb037409581b5035206f4728412b81ba150c7be81b11cf1037606e812b11523dca095c19d034e396a06ec5431f99033637187c8801f117c00740c9826a2f3a062c7d309c5011e2e48046815b067424a40ab86fe0eb2053c72f09d50296397851c80f713cc48b4059877a144a023c2f3086d00d61f68a1a802f1c344b0401388b625c2001c6df0cee19fc0568429006a000c00b8173002605dc0ba87811bca13245944013806a004c00b812b132e14fc6308057180a014c02c8055008e02b401e8cc71a8636e46e6824f082e1894223886d0f4a05246bc4017806a3794052800300f602b4214867f0cee05cc092817702ea3ecc92784c9002d0296001807b006a02b433b86df02e604940bb81751f661e0492780a5094a231462440a5806a02b4214867f0cee004c095800302e605d42648177249e1b7c3c081251f6604bc13292e116562a6417c91d280f704ac01a80a50006058c00986e70cee20ac35d86bd08f2202403d80c925c50296001803500264b846af81731af205dc0ba8d931362338c06e8c54801f128406f93ff280d000e00985fd001e015402b8c6100064e444fb4003801e004c2fd85fd18ca003c0098c6100a6332c0288c81033e051c02a8d47006a373402b8c0500b2011c05693d518b20c6c00183251af9003e01a80ad0852003c14687e5023605ca007c0a701560294007803502e604946f2863b015a05c42528c37018a493c7d98016818b18042ff803502e6046c0198de5152e135c0668c3518ae06743f940ab801e18ec96c40a78c0217fc01a80a5001e05cc08d8033024a379431d8181015e493c00bc6010bf608b436f80350cee1e0446283912781003e052812b006a02b430085ff02e6003c685801702360494019808f0156316425280a70f821f1c8c7886511561fe40628017002602fc2df879903d903160568069028e10b466584170f8636f2055c6010bfe05a4019400f802604ac01a8173001e29d405286010bfe4b84415932b2742143451082c309260e0408d8367152e00cc066899b002602fc5be8aa70e3e1ac442b84d0801f04ac01a817302c2029400980ad0d0219dc30085ff018a342c68092e1054211f4097894908be127c63c824704ca33ac6778ce7009a046c019808f03c230dc92f82ab001e02ac19f8a9a83c3060405792871531031601a8173015a10a430085ff002e)) (q (ReplayFast.packedGroup 6 0x432488a8b8b170a2a045c385b704da460c4828ba4869b17b450b85b70dfa27543bb43358bda1e2c36d869b0b961de218cc8e7090a1da489b88232742099c8dc829514590be6a238b7910b60aec17ac79916b50aee2f685fc83af1ac42d440038d3e1dac00181d6855f170c2f293d2843702e42e4843d055d082e5348373161d069e070866883473e240d78f3a81672b847e740b181de07ea03ecf8b1e7a06ac743404785f2158c8ee401ba88e296c00d80b114aa01f451c8047066901f60588a550d3201f4520801b14ba28c41e186b104e2296c1b887d710a645743f890fd22b224444c991cb147629440d1820b14ad02c603e8a410036297451883c30d6209c452d87650be61a3438187951496011c51c8371003e1f5c2dc885311a628ec23f82710e52169443384fd0b3e173c2d78a52808f297403e8a41124a04941c98a3b07be153405f85370b2a165c5ac401b94b6006c52a833514b628ec0598a3900362954023892522de02fc37e807d14820894515812505da0e4c51883bb062616e44cd843d21221b540c64047a2de02fc092871b0b86141c96f83a30f32292c1c985df2542063200dc0b31472180c023801b0b860494283871b074614ec21193e88037011c5278a5b0d1a02cc51c8a3b00fa29043b28a53090602c41b3836d06e6292c515869f05ba4a743cd821b0c7628c400d8a570d5e12f20c8c4d3263502c6529807d1482187447c90c9034d011e0598a39024a1c6c51d8a5b124a17242e082f505762944282849d075a02fc02387990162292c1c9819085eb01f4520892506da0dcc52585c514550aee2f9807d14821d9439782ed0e06294c27f86d922ba069e88a8a30816728ec2ee8a5b00fa290417682f501660aec4cd81a685770aec525807d14820c6441790c9274628c218cc07d1482296c17682bb066a29542e48a4b06660dc436793b1145502ce382807d14820dc449286670d261a54346834d149e28ac52a88510b9220c405942bb94b60bd4382807d14820dc4176892514624454428883105761a4c34a868d149e28ac52a85c901650aee52d83711462445442891a910a6456417682bb13360c6405e8822863326d48b280bf2836295a17ac07d14820eec51842918e2e00cc21c89ae80fb516403e909714b501f649282f514720c64515807d14960a4452a833594961dbc426879522de2972148c37b14a628c494582910be22334527429184220dec38282911066496c51d407d947228ac1bd87050ede0c64529876307024b3451d8a3105d209b42a780bf0b8e295411685f304223dfc03e85b913361674148883310be0c2c397810f093a2942148c26d07d617c485582910852270203ec21105d20dec34a8705124647c432186ef1ff2240447f83350b9217c44188a4f291a0c2c215807c8b8f0c641c0854f017e28ac518826d259a1a543b78a390bfe294c4df8a4f133647c4480890514ae1ccc2ad454f945628c41368a3b259a1a543b78a3914a624942a78a55137e293c4cd91f11202241452b85c711b1153e19b82e906f61d8c2f9860304221bbc319822d105e3dfc2ce854e8bff1b8c3868713017e296c3cc8a4b07020d7c2e3c3d118190c6649285210b86170428385c70fd2293c52d838b0d2616d423f867b147628c45258a5b14561d7c4128a5725ee2132186c30d063117ae4d481128bc31ffc26e45cda5a6492a0a3c325028e4932073c0d501ce09020a6c47b129100260a680088aab026c34c8d4e886b10d448a89848a43170c43b44d9846208d48938c2687a708d4167826d252d047e396811e866317cc381805882d70d2c0b541ed88fa513c04641a7857628c208fc6af046a444a05ec3a507a60cc405e81ed034e047c20182dd1e360b2c17680bf14b628c451586fd06e61a54189803f0b72028c2ee920d1335069e198811f034d0cb616e88c4834f4e842ee81a70832300420c81a7017a07b41d28bf702ce0bb439781290ba613fc8d7883711120cb430d80bf09fe174c3a085eb15f50c5e19687410aa9094609484ee834f177405e81a7062e0dc41b9876905ba09445374317a742069c0f680bd05960b7418b885123522bc436681ed017a1da41d28bfd17d617fc1288b32862f479c88a8a6284ef1cbc50141a78ede0f443b48317017a059c20183d3080e1da405f82771ee23e2472c81a70e8e067c7ca8f91071e3c0a13bc37f1f121ad413b431785ba094446241ed862e17740f680bd07a60b2c1d282dd16de02fc51d8ac714fa059c37e827106e61a54467885322ba17c4481828f0d16028c2dc85bb241a2d8a17cc2f91ff90c5e198811e858f1bac905425185c60b742018407024a01040c686990b9209420f6c4031e362de205ec3d116a60cc405e811f8e6218d205ec40307a60f442038769017a0b7417182e1058e2e948c1873703da173418b93170c72191c3e893a109b2125408f852112d20502290c623017d047e08f8228862f50fca318237274200b48c185cf0e6e07b416e87690282178418b8623150e2e6c58e8b9f17261c1429046238ede2c64462833718b517361e883d314810b1e16e840307a60f4420383a514824e8439680bf15a22a141638b96846f097c11b42c784da08d435781290c5a20848d49111065e1d1431440bd88060f4c1e88407017a1c6416e82e317521da434d85cd04a3026c0c440bd87a2) (q (ReplayFast.packedGroup 6 0x362403085f90bee057423a86811b32099c576829f18e203c40248c47006e0244344813d14e603ec2d98c928d1317dc29f855d0ac236546c289ef25a2466a340c15d01c601842fc85f704b6119c3408d1304c601cc4ad80f118e2311c0248037257e02440c9879d01f604f2340c25b0076064c5398cd51926084e1098216858b35942fa85f3058a363423a801d036e191c6cc8b4704c634d4689847723ba29cc0e181c1192635fc6388303057e200223bc03b0bea17cc3138193072a21d2162c0f502b635946c4806108ca11dc50980731a6a091c1338263009a3664689865d00762344457806d058a0364623884918e111de232815b0bee17d423b846b1b32361432e88c910da111c65b853f18d2365233fcd8d1b12038c0ca81cf1b2a15144b946778a56324a333c19512e5085e2fc85f30606085a330c5f70be6077232ec5f50be61d2412d84690c8119562fb85f30861191e12f81b6832715846c2804f00c2189c22e81928c87038c0708d891a96097c21e463790d618b63ef862c8c6b34cc316d3bd19a9189e2fb85f50a7e15846c2845d088d01a60ae85f70be610c44f582c908aa118c6c48d851b3203dc2b0842b254101860308cf302a63592030c06100d217dc66a8d6502ae053c0a48d8d192632d438c8a73032a070429f856118e217346c24623812617fe0ba8c468bfb025466a45e5820233522efd38f12a9166e2cd85d98bb206cc0d78e448bb3396c0dc8f04834b123c0cd81a51cad17561dc83b5876a2bf21e6c3cd1791172e39a871b238d12a625491032901171e75082ff1d391716278869d1642208a2e0d13305ba16142dbc489167516ce3d0936a8b5f174ca48450f8a1e47c2285c50b05ee0aaa2d4c5d5003516761c98125082a441c375859c88a30d240b6939b08a10ede0b683b708a305b45178a4c84eb09d4006431988a20c622cfc2e3085500960ae843c8007009400141ed804a07b22cec0250c6914860128520852300941484543804a150a280c0250a01164e0128592884f0094213457f804a1dca2bbc0250ca902d601280b489f3009427c42db804a0b6a2b1c025108101be012806e8a9f00944d0453b804a263a25ec02513a1127601286268913009447e400d804a003221ec0250f2110de0129422803b009400e4045804a0112215c0250cb90ffe012888287a7009445d4225804a08921d1c02509110d0e012887e861f009443b42b1804a0ac216fc02510590a8e0128826853f00948a341b7804a2062095c0251011023601287e880ef00943f34033804a00ca039c0250119015e2418bd480ab12143b490fb09020a8c187843680a706dc78640519dfa067c729402590f201dc02b812b00e600943c1805500a6278c4fb89e90ba2269414f89b900a2006c2f781291e6208d44b5429f934a04ac4f1802510f227a42e884ff00ee015c4fb85f50e4e01cc3848a070ec20efc17684ab121624248d29121215e1c0c876841d13e2276c10d894682570ffc03bc077004a1e0c61f4077883201cea23807280af015c47540759cce06ac7b54073804a0b7c50340718b7650da012c025141e15ec03b807100e601d203bc739068501d64fe89f7288e281c4f189ff05f2276c00d83d3290101ce2bd863b0e860a7c05f4025804a283c038c5dd13d100962158a0f004a511c50389fd05f24e844f1801b02562692012c4bd13b601cc038807500ee46042e48073004a10f415983a3212204944df913301721a1c9c4442b893a10aa25ec9ff288e277a24eca0f00ae511c24e88eb07fe0be485285cf140e278c00d90ed1146222c30d89a4893b180c61f89fd27420be403980770b3201d461f89fd0cc2014c4f1801b18ca3d9c09489a4853f1cc414f447f83e6006a215c9ff13b500862dd8020880309b448243d3914a45644b582d113490e8e05f879913910146028805303e60f3c0ea43438a0a0d0a1b4c57f063d0cd689385ee8633488c23e912704c21cec9b78505276a057404683190b66176218cc505276a0574911873b26de11f4893826117590be619a8c45063217b4852885b05f21e2c37586e924c20e8c1b3920b06d10e8e05f83a3178e244c5d443a3817e0e8c8ae89030dfa1e645db8a2123f90e8e05f83a30f322b6a1d1d11512b90aee15d831990b617b48c18318869b514484c85c9136d0aeea2382bb07461e6417c834d07460f4c2f691830672100460a86cd15f510061b6836b14ca2e0c55743d387a60aec3cc83a287a731141d18b9515121a5c17c85ed214a31145d983390e461e2c8c1878f0dd22e941d28ad30d5e0f4c3689261104a120c5d043a390b60e8c1a685ed080215dc5c244018bba216c17c85ed0aee2a045c38acf0d2e1d8c241826d23061e3c5d283a5114d0e8e2ee944707460d345dc8bbf08022b7c3b28a9504de1a5c24185ed05f2229c8c18bd087470d341d182f90bda216c8c18adb15222db45e143a3988a216c5c4434d8bda1e3c1a683a3077717b4852877e87470d3419a83a3059e2bea1d1c3a3069a0cd462285ed214a0be45448a6515660ce41959183155d0e8e1fa834d866a17b450b8bc70bda285c622834d171217b450b89d2869b0e9419a8c450bda429450b82f9069a2b7c56e8acf15ae29842db86fd05da09bc8a985b9163e2b621a6c5ed25520cd462285ed142e0be41d182bb069a2f1a1d1c90111f2) (ReplayFast.packedGroup 6 0x21bc2598d850ac2363495586608047001c0008d8110c6002633080691b19001e66a80011b0200246c6846119e6001c649865525464ef2003c0011b0200246c6846100c217d4539853f004a29cc679800701c2038c6a58d8908da008a003ca730a7e00046c080091b1a1184003866719e500962c08d85112621b414c4009800e33cc0008d81007a01840ae800919aa00946ca81cf18e2012406a80950d1100960ae800919aa33cc5398c93027a03ec016802f000e06540008d81007a01840128d8508de039c63881cd09aa032c6bf943108a6362403984b508be038c123841f009a50fc69a402580c217cc2f54009800e065467980011b0217d429f855d0ac236546c28457053221743e688ad19aa002463881cd1afe1e142ed400981aa492a003ccf3000e36341c78cd51b2a067400d40078e32324c0008d8108c218dc32a4001800e1c640008d89004a352c2fa85f30012474402388b3100e013c6cc825908ce18fa027c027005a00bc6498d650ac6095c10b89211a25011e003800923a2009c016802f19aa1c6464987db008e36646b28563124248b468940479132001c00492410a7e1c646498039004a352c0008d8901ca018412c81931b1a1d0c2c34009804a352c0308cf300121ff443d4009800e00046c485f710e600248ee853f0ac2466c6c24009800236246c68885004a23bc6a54007832a00946a580011b1203940308cd5000e36540e281cf03a233cc6388d7f07d225e43074007800236240038d8d08ca06540128d4b01ca00240e181c11afe31c415c90a7018d002666a80471b0a00046c480071b1a11940ca80251a9603940308cf3009e07346388009012a324c0618a730f9a14fc614404f884211ac1f28d7e808f00046c480071b1a119403085f7196e151443688930b01001e66a867701fe001c6798195004a352c0008d8901ca49b2003c195000236240128d4b0bf217dc2fa81c3038233546bf8c7108b20ae402480951b0a031c99187cb01f6040c3cf8039192500060128d4b185a11cc0008d8d000e33cc309824719aa011c0ca81c3038235fc63882b901ae025406087cd10ba2014407819b1a6a09741308d651a26366410b862714e6324a003c0011b1a30b400380478a52011a003c0011b1a19dc0128d4b01c201840ca81e50c6a1fe2000c473004a352c030809719e6038409981eb00021c646498d6504ae0fe40ff84b9009e36140fe80071a2611a43368d98809f0384027845b0cd107fe6238473012e04cc0f580010e324d420f5c039006e324c623815901e601ca000c0011b3211a40128d4b04b2065404b8cf301c2084c6c2806109aa31c4024841e8003025c67980251a9630b40ff80011a6a07ac6c28207042608e612b8d64840f30b42fa8039007627cc1038c931a2618bc018830d1241084e027819501c201842fb85f522821e943fe886d088e14fc2a28a731b2a324c0e88d7f07d22be2103c03b006e344c4e38c4683d7108481181ea8003092c00041ff832a00946a5809719e603840308c2d00d6116c6c28421204607ac69a819b10160b5a0f5d01b040e1334156419b8bf217d40ff4133804a352c04b8cf301c201842fc85f50106021c1238133032a066c6cc814d1aca34d41fc81eb0fee202c0ffc239056a0adc6bf81cd18e1066e0ca80e100c235941fc865d10e24c82000c19501c201842fc85f5000231c40e68d7f056a0fa411c881103d5000602685f90bea0adc11c880b101e1e943e68001018104ce0438083004a352c0998138826b02543ce409788e600946a5815b0c2603dc04b91d102671c646b28c93004e17d42f981331b3209940a68d131a6a0c0c40082b7019e31c2099cc9319aa19744658d3310b1025e66a824702b600946a585f90bea070c0e08d7f18e2035c15c81ff0f9a203c43882391a6a151c6b2865d1b3100962fc85f5012e11cc07c8d65004a33cc0ad86130562284c12382631b3234d468981331b1a197446488cb1016200c11d82170642324c6bf81c30e3104ce30982631a2604d48ee8a732042070c649873d1afe0f9c4e74025812e35940998a731926066c6c68025048e098c66a82131a25066e0cd809683fb094c10b927303f9066e2bd8d650d7236643ac87dc8267025c6b28473026a04cc6c6413581f2057401282b11426091c1318d991a6a11dc6894133812e11cc011853f0336099c2348d99056204d4099824084cf01842c042419926025c0308c2d00d6116c6c2856b0842365481182671a26085c40187f904820dfc63842678842185c80e84af0639066e04b889b115e197435c8d98804714fc07c806102b20ac40398a131aca366412382631a6a344c23b8d8d0e9211a4011865c812f35941628267012e14fc6798d891b1a11940718d8d19e601842c091a30dfd025e1628cf31b12038c03085f90bee29cc6498039012e31c4024819b01f6335404a81990d01066e04b8c71009229cc6498039058a33cc6c482671b1a11940718d6500c205040ca919100c230b42af87b51b32094c1268d1307b634d204bc6a3188e29cc64982c519e636241338d8d08ca038c6b2809707ee35fc0cd813d0282022433f8d8508420f96229854f11c9066e1f28039005a43d466a8d350336013412685088d4729cc16293508d3729cc0c446898bf217dc09e813f01f60654340c79d05ad099e1628cf31aca))))) (q (q (q (ReplayFast.packedGroup 6 0x308c05f400784c606da000c03d192600046c6800900463352000c007001631c40268d850072311c0008cb5007a324c07e8025009617e42fb85f509ae36542a8844b10de011c3cf400b809a361401c8c47000232d401e8c9301fa0094003800b1b02012c2fc85f70bea034c04887a30f3e204c43780490896013c2228069025236640358cf30476058c07b85471a69013601c8c47000e134c6ca8001196a00f464980fd004a001c02584d518e2034c04881b9009100e60008cb5007a324c07e800b1b02001c2398061185a12e40798555015e1a7c089804d0faa3664436804f1b0a08fc01c9468809f17dc2fa845d08890136003800b1b020a0413f803d1926000465a8c2d098a344c02688070fb6132c1818d64809b00f464985f9219a359201ec00b1b0214ac01e40478126335201ecd8d007a311c66a8009004a001c0008cb5009617e42fb810101261e7c3f18079035e06ac6ca84d718e100f60048001196a335401e817519e500f630f8065193500e607984b9084212dc26682a5013500260038001001232d2012c007001636040008cb5007200dc02e805f00b6324c623817519e601a42958d8d130600262a4854b1b2a134c6c24007800e00246c6800b1b0200942dc8610804b002c6c080091b1a148c6c84007801636040048d8d08ea36240008cb5009601842fc85f702c633540808007188e00dc049879d0faa00f463880e900e6009493f8c92807b000465a81010356011a012c5f70bf2000465a8cd50202001c62380370096024c3cf880d1b12037c0058d810012363423a80610106091c3d8806d08ce3662003c00702ea324a003c00b1b0200246c6817d1b2211d421b80ef000232d466a8101009601842fc85f70072044c2d987d50fbe023c04a88ab18e2008c29f80071b2a15442de8d85092e08fc05d864b0441001e0778007019d008e0008cb5009601842fc8101007217dc2d9809518e2044c3ea886d0bea49f46ca84db08963612004c02319e636240128cd50012324c2329392801300f423280610012224c2248d64807b00e401b85ff1925009601e8001196a009463881ab19a900f60008cb50bca36240118cf3007a324c0278c71004a01343118cd4804b000465a8549004a3652026c001196a012c2fc85f700f21f8c026879e809f36240118cf3007a324c2fe8047009b00dc2ff404781b2000465a804b009100f60008cb5009600e407e80471b2a00f40128c7101b217f4024c5f90bee21f201ec001196a119401e4047800232d407e84650a924702011cd8901c6008c6498069000249bc65a403d91be1fac03094188047000465a804f004500960008cb50a96136c6c240239b12038c23280230036077c2bd800b1b0214bc4b9853f0bda02d2011c0e308ca000465a8d950a9225ca005c00b1b1a17cc2fb802503b9002e01285f70be610c40118d8908f200f4679816301ee01cc123800b1926118c22b80471b32361440688d71006359410b8d12807b01a46b2800b192600940008cb50bee17cc21882c9051626cc2318d85064a14fc6cc85691a69008e01285f70be627aa005cd65004633cc2fb85f3004a002c6cc8463085e058401e8001196a17d412d804d1a9601246c4847901f210f450982631a6a344c3a284e10c82234440a40238be617dc012800b1b32118c2178175188e1294011400b804a17dc2f9800b086101360008cb5009601840d340498942127c62381831b21002e0b085f90be601ac032845f08ae36246c282b11a96002c679804701ee203446b88031a26085414285fe8017000465a804f08fa002c63880ed1aca01b4405820e801705841588d4b08fa000465a84f7129235940058d34804b000465a886910c2218c4358813233e1fe43ef802519e6012422a806b00ca118422f846308ae36346c48d991b0a0134649806d01da03cc6388c47033e4f72026c7e1000232d4026819f09aa31c2036c001196a17e42fa8161129235943b88d34809b000465a937109962be41998d648093009467988610fc2000465a804d1b1a01a404b8c9302c201243218d3519aa051c6b24049807a21ac0008cb50096018403680490472352a024c001196a012c030886b007a01b4123804d1b1a025c649816110c610f46c4804918e2256c23e8d991ea2095469a8f451a2501260268d8d012e324c0b088650f822184436803d0182361402480f10886311a060c5f70bea111204bc86b004a18b46794069800232d4027c19719a9013601e8861004a33cc66a87e1000232d402585f90bee04b4080892b0a961e746ca8d85012a136c638404990d621a40008cb5009601842fa85f308de1594123806d01b203946388d4b15da284c1318d991a6a35941ca8d12808f000465a85f508c2117c23184571b1a36246cc8d8502c603dc0a688d71a6a35942708d12804b21ac3ef8001196a00940988c92804b218401e8009800232d402585f90bee05d46238cd5012604043ce4007800232d402585f90bee072466a8c71020204d2000c0610bee17cc0008d810012324c0818a730a7e001c6c293231b1a11842b68430804705e46c84007800e00246498719038231c4539853f032a33540008d810bee115c2e680d30bfd00260038cd50002360401e85f90bee03fc01181c118e2012404a879d10c20022011c00719aa03fc0008d8100c217d4920853f0046) (ReplayFast.packedGroup 6 0x16c5b38ae9120e2f7202dc05b158a12345b0405b80b62b9c571870304ed016e0948271014e348c012863117b500c639885e70f1500be008869d0d8250ac398865f126e13e2015d46b0035004600885c900b5005e1c0807880230b8c17080110b3e01743ac4011811200443ad800905c60b8416e811100ba005c3ac80cd02ca194c21f8423005600bc018849504fa512c0a0401185c60b8402e8010815b0e2c13a40a98eca236a053c3c70b41026e3c18c2e807b1c5c01e40978f060eda04ac58f024502463b6850a811f00244bd407d8012458203cc40d00db00242074065854e0b4a02fc763014d0046090801080b70b8c170805b00bb16542cb807280b70b8c3ac842b0866048411e4049815a006a023c0dd0035009e2558c0a80130b840248061080e1c2416e805b001210240fb81f3091204ac0138759049e11d41ae82b3008e432c5ba8ac70036306c83040498092102420c805d080e48ca02ec009009d0126004847f158e0b7402d800901ea07dc09584f50a8602fc5a98b75161a306ca048a7c808f011c024405b83e607dc0048409080e0b84095805b00be26d401385cb09121b840ba81790ffe1d642ef85b508ea2d944a08ac316c5016e38a804f058e1e32027cb790d1e2dea026cb5306e629f2023c76f008e0dec1b88a78809329fc5ab836f161d011e1058b04807b10ec2bb93fc8023167c3ac4009802200240af8409080e05e401e931d06c20d7c343827b0dee04140198435025500f60f9801b08123c6c20381f300121c64204803d008e0cb43a74047880e03d40f9800902f2057c2048a130e32019486e90f50052033c2cd844d170100f60928008802300240928407001205e40f98719246a0044204874f0efa0cb2013c2b1087a1d62008c40722ca4372004c1f30012102420383e10022013401e802706c21bac37180490eda19f4a3184870ef61e343f8807d017e1d3c3a2806d064a01e47ae403d80c2009e203840906be0026027804d0812101c013903300120b743c686eb21ce2312004c04d080e009c204903300ba00f486e9005046a0b74004805f118900f60268407004e03d4170803d0fe2011c9208f3d017e04a46178bf8808f0b8407a844d03ee01ca01ec2c111d6058c2b2402780ba01340088409080e0f84165803d00b6023c17693f310a643f4048802704623d1488780470d622cfa013c0f50e9e056c92091d11f1e14fc01380fb019e3a2c04a905b0aba417c0d9801a812b1d1c4e788951fea115413180728123459486e874f24c64902047c0f51632011c1318f450e9e402c0ad9241046a01cc2268ba4807b00f41964079849a0c040a7801d1eae1d1c1a388431a661854782403d809a0044204840707c208dc01e805f00f21ef47ae801d189a3d5a03cc301029e03f4192806d00f2405412d8347108634cc9b94079803a3134809406d8e8a1d1c80a801d202501760088079083201740368301157501760268409080e016c55d80471e8a1d3c8e8802d00b901e620c8ad1009a101c204903300da2aec1b88afa80db102420390e70dd6017c3c684b080bf10243fd801d0a6d013e2048f1a809b101c204804d00be013c0f7801b07960f1c19382dd24662b04581837b14cd01a61e383bd15a1017e032805f0e9d019687a90dd263a459444f893c80bf03d48e88f89004e033c02f8e8480b71024203803d00b61d3a030c0cd0dc61bac00e875280bf06c400d404d86420c8c0088409080e013417d83010606017c5058f450e9d017e20491d1005a43d47ef805d85ba32e2026c04f03de013455d404f809e0ef400d404f95a201361e3801a802310242038011009a0e0c02781f323a200f4084835f00ba3ad4767805f0696098c7618ad105fe0f1c51b405d880e004420481f323a204241af8027009e01341c180f506423adc1a580cf00ba2b4202fc407002210240f991d102120d7c085802d007a4904027804d07063ad4767834b15a20f1c1e48a3714920cdc17f83ad148a3b0c385822a80bb0c8415f8e36809f101c76d804d1da6093402e8409070600440f980bf080e10248e8810906be00b4920853f007a3b6c02e8c9902b60f841cc804f1dea1d640ab860505623bcc2c3889d008e159a027c70901ea164c16c88c4809b00440f991d1005a43d2008c407009a0044204804f1e8a0194036873d00be0d54771405f809a097c0db8163087a007423a846f08aa017c5088ac900c23a742e38ea71d52181c20b86451196200c4318219085e0a2424f8ddd02fa3aba030c0f5064601847638edd1dbe181c03486451dca23248cf87ed1d6e02a40b58e37011e1f62036c06500da3a8475680bf003a1d14758406d880e0134008806108fd01a63c281370aa221749cb40658af6101c026805b1e8a0044204804f28c607cc00d83bd00c23a8474e8c4d05fe03341ae8b1880c30c8c0d68eb680bf3b841918eaa8023097c20480f5080e0f8476d8ea502923d140238ec904a601741a380bf108e212c459889d00be3bd43ac801103ee1f44778405f836e007423a84551df21d44322405d8e8a1d1c77c801d1de9016e2048236809f3b6477483231d450136194804d1da60c94752404d86460c8474f404b8dc60e72024c35f05ee4742023c9ab0cf100f638c942123a100e632c8758804b1cbc3044023827204fc28881090759002e39a91c68013)) (q (ReplayFast.packedGroup 6 0x2cec1fe836109aa088425a905920be41747a1905713ae3882032c15f0a560074019817702ea14b4092811b136a24cc03b86e50dd61d341af93ab039216541598065000e191c16d808b844212d43a7906116e901960ca80d3053a2cec26983fd123612d4110842700ca0804609407788561d4a019c17700f200760bb8125014200cc00e815f048205d40bc93ab038e072c0ca852b04a64f2412b8249056645d412c808b0a5a4f4c08d83d9259a239c10e807709ca0114220871d048e096c0c98aa51262081c10a419383be09741bc81c50336067c0c9819d12ca526212ec21512622c920efc37506f6085449881de84b725144a1837506f60702123c24716fe25144a182111cfe3fe46ff93d51fed096612080330142094c1724257803a14ac4fc90ca84a7057c16d859504910286019801d04824eac0e590a515fe4084a4782e48067057c120817502f24eac0e381cb032a14ac01983d5214a4084a0984bf024a088419d811f1c2a4fb4742403384824eac0ba81c7039614ac1e98aff0cbe0acc092811b04a60f649668077045a13940508033089e0914134425395fe197ca1c42479c4a41c483293d51d1d09060048247048209360048489132a1342123caad0012057c0158c6a8483057c63540d381a631aa11ecb3f0f2606d20a6c36d029908eea238daa8473511c26c4237a88e12c2115d4470fe1013ea23804e8447511c5fa4221a88e238a10cd44716f9085ea2394168137511c04d4215a88e2882109d447154d083ea238d2e8417511c3104207a88e4f6a101d447278107fea23897e83fb511c4ab41eba88e46aa0f2d447181d077ea238bcc83bb511c5dc41d3a88e2d720e6d44715bd0716a238abe8387511c55941c1a88e2f1a0ded447180106eea238a048373511c50041b7a88e2de20dad447167906cea238bd08363511c60a41afa88e30720d6d4471751069ea238bf6834b511c61541a3a88e2f920d0d44715f5067ea238b4a833b511c598419ba88e2cd20c9d447168905b6a238ae882d7511c5964161a88e2a720add4471541055ea238aa882a3511c5f4414b82963d2c0a28eea8297052c0a8414f82be05d403e93f8829b511c554836b178d051e1be94568273511c462407b8d3a208c03d85c4826f1a5c5d2840115a104ce2f9872f026504d634b840082671c1c41a41318baa0f32060c15d07d9025e04b80c082134a743cd84cf03ee1804084412da64a0844348870704de0dbc175885310a20fac2f8883121562604a4686cf0616118c12b891e824708444588831184104163b18104823f128c70e9046807f0dcc01f4113939a484a085c12523d6045429a410988f603dc039410585da0ef427f940f0b5e13fc70340538cae166c0298e648207123c0d28f8b03323a1a080c7010ec613fc29840ff83423e2c96e8fb881fb03f4735819d1d1103f60cc81b31f8103ee1cd839305c903ce1de825081e32aac05f8a7d0a9a2a12076cad10d5a2bf2010c36d0041039e111803d00e50396639807281c709b408f40dd8eda03b404e40d985de1c6c3b682a30555035607c92f881a710ac36140cd817e033402b8bc8819b511c85940cb8e62483a063c0c70e8e1d0c70f40c79c361d1471640c38bb206ec0de81b51c7103060b68451149102ee0d1903c815f1da415640a78b1e162c095405d817a1e3a02dc0110825015ea3f873705f100c6021947704060a4c65c402f80220e4c20a8079005600bc1ef82ef0b6e0d8a017c393002212b2015c02b09124ab2015c02b0e624f12015c05700564c545ce402b80b64c54384805717521cc43c585cf22de00ac0178b5500621c0c87f8b4e805f016c98a870900ae2ea40158ad1005e017430e890122b24ab431d864d0f5d00be0158483262a1c2402b8ba90b76016c568916f0e621c6c26787530c7619345d285f50d5e0b4445f87a70eba2e9a015c011082a4c5402b802f00560e4c292402b805e4c5402b8011082a0e5c5418709175245bc5c887030be62d34568802b0e621e2c2e780af162a02ec3ac857b0b1a029a05dc63b0c9a48845d288b5117a0b42057d1ff0b9615ec053c05f17a90176398878b0b9e45bc58d80310e0a43fc5cc405780ae016e1b380110829015e02d8057005600bc4da83a5262a1c240188aa70b3a074c9f9885123522fac5b780a70d8e18c46d5405b80b6015c015802f22de1c242dd803117aa4f041988b6280b7016c02b93150e12267c015802f22de00c455386a90b3a214442a87ab17ee16bc27f848317d22d9c3ba8b2a80b700ac3848af516e6445442891a900622fbc05385150d8d015e384805d1802017402d802b005e1cc43c585cf02ce02bc35488550f56169c0188056815f1c240188aee80bb00ac01787310f16173c4da83a500ba059c01090d706a2477c562405d80b600bc4da83a522de144c0188b6917da2bac17687032685008634984830041016e384916f136a0e94398878b0b9e00bc015805b015e1b5c17680bb00ba14f456540bb815e1b2c384916f136a0e94398878b0b9e00bc015805b21fe167458540af805600bc398878b0b9e26d41d2916f002204441a7805d0a2602bc57987030626454c531826b0d3e11c2057c34f04e24fcc8a988510e060e245b8405d8e122bd45b981290e621e2c2e789b5074a1c241389115014e009442882310d8a45d413b8c0680b7) (q (ReplayFast.packedGroup 6 0x4405f403d80ba100c031801105ba0b8c09583810079033606687450d41018e031815d080600240ec80090091018e2018367021602fc16e8381072608f447280bf03c218ec35c80bf009e018c076403d8726082407880bf007a239402790cb18620cdca16410b8806002402d41078e3e215c3c981bc8203026c05f4077955a07cc202824d00ed03ee2e78343128103d61f7815681df04a439788910aad01d607b807481bf023c1f0814d035901d607a80e913c9012e38685330556012c0c2818309f6041a028c0df00ea065c02840df9e223bf40cc8e3c81b708f405f40d395262c9c1bd81b281a326740f48c52806700cc0e040cd9556304414d8baa818f1e5405182bb155503162e1839e815f4bdc03d40a380da1e54555406d8036023c1f0806d01461e6454f80bf0ba645bc552870321fe23dc54c40a38f3216fa036caa3014601b401193c481470abc551408f811e0d9ca2b8501040d023e3ca808f06da2eaa047c3bb00db0f8433a877e80d7062425d818c806f00fc17182e101f60d9c0368011057602fc11e80370c7601ac15d823680d7013c031c0bf066e0ba447280f10bae0aa404d8c311eea305a01dc217017d00de15d8011017e03bc17182e1007e03ec11e840306ce01b400483e1032a1aec89b8699219600ec0f387fd110a02bc0318185024201cc22a8037014e14ac2b2881711d2173c051811f02a60cf43a28acd063d00de063803701b613b4035831f02a60554824406b867a3fbc12a904e80c7002400882e105c601b401f8403015e06541f0803b03ce1ff444280fb0d761a6486587ff057602fc077823d147a03340628063018e036c035808f00e6115418f84ed067a28445368f8c80d706541f081e70ffa22143fc8d3303ea01cc22a831f09da28fc508406380221ffc0668a3d017e00241f08195014e148c06880d303b2136c031806b14bd018e0f387fd110a1fe469980df00c628442768a2481bf28f40f387f91a660c7c1028a3f12a1034e04781cf102d034626f81d4818b002400882e105c601b401f8403031602be89b87ff017e0aec0c38181252212440ea80c50bd2023c26f89c50a6900ee17182e1007e03ec03686bb0d32432c89b82bb002202fc11e946d0806002401d818703021a943888219041e0f0c109403b80120b84036803f226e1aec34c8011017e034405782e301f6432c50a82bb01de034c06f803b18dd03be0dd8793141900ee01d8c6681bf037c61e8df281a700fc17082bb05c603ec00880bf047a100c004833f11ca3ee2068cfd70e8a3eea066c2e305c2004400481430682276403980a70b12073c26f40af943e08fc7e840a395ca2f545f38b2b14e22e3a01fc2e100f20e9403682e300220aec05f80ed01e200fc09281210412150c6189409042d00fe00882bb01e202fc111869500120b2c3c9818917562dec051803e80db0b8c008800905760b2c35c84f5019a02fc039946d0242063403680ed044603c4064826d015e27e42918165035207441b983770d4d02be07880bf044608a46188139041208444a580ae80db0b8c03680cd85760b9400884f500e602fc35c80090806023c3f740af8d2a1c0442780a1866e013a047c15d11ca0782045c5f30e0602a2043c7170ab501de0478618805b081c59c81c0804748d403b87370e6202fc04180230c1a03349cf8799036206f40da81010341008e39880bf0106008c39b802d18c60912041c2f5036d00b6398802d017e1cdc0418799036208d40d040838e6e4bfc5e1402d80361cc4011878f017e01dc0168b5b0252020c1e38ada81073cbc1c790130e8e4012016c01b0f3206dc19c83b12009008e39880bf011601dc39b87390e3a1ba436d83a50f120f5400d802d00461e640ab81b1036e068419c8129046a2c24949832e80472b6c5ad8bc3046a02845ad8bc300362b6c09482350106008c044808725e6313a050c76907422edc00d8b5b0252139c04181c1003629cc8ee85390bba10a42548bbc81073cc42e985dd177900b63c487370e621ce41228243005200b4041808715fe480c09e80cf025d022e39880770e6e1c7405f934b0036022c0e08b5b17861d7c37e85f507220c6c5db8bbd290213fc2e988a30a3243fc591836728ad022e3cc81b1036e04a419c83b103421abc11a832f063620ec41e81bd22b2223c30d87430c5102163cc8bba80ef1bac03b83d127ed01de39c8bbb0e621dfc39c81a6803b00449294007824a07dc0fc81ed024a07dc08581f9289e0a7a002c005010a057c2cc800501ee03a40fc81f1022204ec09281770e7a149c077852b0986146c07a80d10106043c5e586c3188251dc9f482f3029e4a24173801d07c6047c1fd82150036001c03b87c503563e4c15e8f8080ef05245478129068900ce5e08b230a1e2a4200ec6c30c7651dc019801d16562f7c0f18a98806707740b5816102da329c0a8401d957a2caa003cf630f9e3d82002c15f000e504c295852d003a00cc0bb817902ea166446e812527fa408406987ff049e4fec1b08249229e1e3c05789330d3e095c1108005017e0cec11d82030c7a40fa002ca191e9a418c8338e23207605240024065976e2f9c3ca81a280c3074c53d8b06800f16540af8033023604940ba817902ee4eac00e852b136a0194159842b022204f40ed8077000e191c16d806106be022a03bc0d3053a) (ReplayFast.packedGroup 6 0x106c1418ff306023b2a098c0a701e2033406d81950eda03ec08793f10d1e0e8427a8245011a01cc134863b0aee04c207bc0f70267005c20292cd014e00240a38227028e1af434c822c81ef005c20292cd0b9e04840048195022648d406680f72296148419a81330c76029c078804f01b608dc411812f011a04041bd896f207504ce0fb81f90c76005c20280cd0242029c08992350b7203c402780db046e15dc09781010263143c6084101820206c2097c68f2262446c0d8412b860a036a07bc017001204ac36180f703ee13d4039412b802e1014966800904d2091459d86c302161bac0c84127a74e12f2090c017080a0932089c3a5002d043e0ff81ae82131e545bd408387c2028404180be815f1a7405740a1836e45bc5ba90a50bce173c1f0807b0bba0282081c64d11d6134c36140a1811e1c0c5b18b6b21fe2dba03dd0a50bda179c3b483151046121403d8295014103a64da834907ad01a627f80570036059c85285cf136a0e9417691af111201a430d409d8ba6059c27f872105da041409483bd235e20dc4448316812f1944327807281272e3c175895e80a7002c084401380160922007c01b007e014c3c782490036003c97280e90f1e024c2b9873d09aa07ec098815f1eb63bdc009907481274b94124891d0205003e580878f003604c43c78249001e1e3c074873d123a07ec0a1810302be41f483c828d1ded003e3c780e9021e044c0bf817d0ce2025c65e8f551bd6024c0078f5301d2027433d86990d3a047e11f84dc82271e3c00d811302623d6a089c78f01d24eac124891d0866030a087c78f003604c4782410b86ca10141b14107807e50ec1b241038b9e10cc95389408187173c2d8894080a7030c029408d8b72023410741018552069207fc1fd034e07040ab81b7037a00a40f240f195561a3c0ab40ed84460dc410b40eb9e763e240d58e8481cf002c41140e38d5602e42e48c4313da1322067c76d074102f634985ac806f02f401b8adb01930e0401e40bd806e261c0d0879515f902de5b18b6f0b7606da05ac6e322d6143a056c1bd036e069c05681b48147055c0518a90815b14740f24081827e0504040858280430eac010404d809a06da053c69f0159028634e848a80f31d84150405f8ba6017a035c06b00f102261c985c3024a4512035c0090829010639a870b00f21d5432d8009008101a62bd88fa80930e4c03c40418b2212f2008c76509fe044a005c00b002100fe0ec8048802301e4004c0bd002208dc01f840328ae0b7438d83a505960494020804f001227e449d863b00ce03c405f879301c6305a004c03f080602f4092831105c60b7402080e70112482c37586f105c20bc405080690012515c21c86170a4619240b88c7b0d3601ac2f040a1807e100c00490ba80d30b74171803f017a100c0928311008201a406480e680d307bc1ef4067820206ba01fc067079e100c16e803e80cf02dc16e8011017a1a3c5558b3f06f6100c0008011017a08dc05082dd014e006c1d28009059602fc5048a0d00ce01a407d903d0e8e41b2050c0b7014e004405e80cf167e02fc16e80bd080600245048a0d15560dec03380b50b8617ba033c40303521ad4004849305c60f8429f80a11ad23edc81c9037013a055403393b70f6d028605e80a0819f02dc008868e816f06d400880bd019e08dc35882cb0012100c05e801b0022029c16e80b7019e03ac09c80bf035a4aa408340eb874a08dc02780bf066e06e40dd81570a4209b40ff8c330d4e41447e082330926495482640b7817a06bc0538011003602f411b85cf05ba02f420183a500120b2c358804f05d2433c486890b22b246a405b80bf283609442778115036203ac0d340b78d62173c867890b235224348ac80b501da070c13680b681db0ba4a0d84ef0a0a06c4075c1270ae9029e00880a7017d02de0d2872904722c4a053c011017a08dc16e801b08060e9400482cb047a02dc00080a700d2148407d804f0bde2dda034c701042e1d94470827110a645742f88903122203ac3c9806915561c5c34a868b28ce0a3c85f8be7182e1abc25340eb835e075c0d340b7817a004416e8139009e100c11e83370036029c29080b701f647742f7930a819f02f40d740cd85de516a035c159001201ac21640b7834e2cbc1bd8a9e816750448c2409f813e02cc1dc801a816702cc1da801a816726d41f082490f1a008c059409f816e26d404f40b787c2092462289b501670f8405f80830f320e9c0d6409f87662bf41d78b7a80bb250418c857080b70d0c20283fe807b07cc1e78011082100de01b803b879e005a01bcc45049100a627f813280170024201805b001600dc02e803d0806002443c81950bde0e342ae80b7189a040a005c037032a017401e8403001203ac1cb839301660dfc005803b09ae136c11b80cf078200a467d8da51ada368465c809f1a3102ce1c98397070202cc02e80090596042c01d869900d1002e36e800b135902ce06680b280770e0401d40cd8022017401e85cf06ce02fc38f8393047a219c11b40b38702004402e803a806f0b74008805d04560e0401b4069817e033411e405d90b6006c02e885b08061da4004926305c648d403480ed23ba043c00480ff0e8a02ca087d1dd0d6a02741c640ed83c21ad404e81030e8e02da034cc1b00d22b1a031ca85035a2c642818ba280bb)))) (q (q (ReplayFast.packedGroup 6 0x4832015d459004100960088021001e17bc4a09459036a07040d3801b036e490409483331e81008600d8021004a06f40d381ad02de06da012c02100362f1440d8795177605bc5ad40218022250400d81af18062f245fc8bab011e008401d92e9182217cc38180590211008e3ca81ac8023004405f802b006100462ee803f00ae006c0128023246a00dc008804516662e741b880f3106e42bca068af0808b004401192350016015c00d803f013a01142f985f5174650145d2404580220094011923500ae006c01f809d16320ba401b86fd00160194411803a8023008c01b86fd246a009402b801b007e1c842ee8b5316de2c340b3837105d613fc2e983530ce619bc008402380ba177401180510379008e02b801b007e0274022895d008a1bf401f80570036174c27f8763004a1cf419d8721014e008c01690ff00761e6459182e9009a1b6441f878d074a489a026c5c9004a1cf419d8057003600fc094853f0be632c40008bc123ba0152022c057003600fc04e80250e7a0cec094853f0bba1da40da81c1035a1c0405280ad004632c438b8624804b015c00d803f0bba00940de80370382020c04e81ad0046024a01bc5dd037a015c00d803f246a06b404e81b6804b049417d8057003600fc29f873d0bba1d7c37e8799009a279c5de8b6f001648d41c98037008a04a45ce855315460bb41de837323ce09bc0128ea3000202640a58f351e96214442a824b022e27d42a087f50199013637e8057003600fc39084ff0ba6014c91a803701ce00ec87f90ed009a22944518e07025246a44458a8515a2186c2ac813718361d1c2208737241218e2029c7990dfa015c00d803f0e4201740829459171100fe9d0803e808f049438d8473131500fe01f81a7165e1bf404285dd17d6069c91a885b006e039c5cb8b6b00362a7c038803a807f1774380804727422fac3cc8bbb246a216c5cb8b6b1296006c1b88723066e0ef40b391df10a621448ae83eb106246a445b8903060e0c2427780bd041a051401d803f090218ec5f8874b0d1a09cc275860a80a31e645de4047a742069a018c75b006101161c9800b15fe049a01fc00b285500de1c98052806300c44da403582262392018c057006100ce42a915d0f56240c87486c909fe02f40d3403180620f5c38d85dd000a23ea018d0a500f600ec02e85cf22de03a40188763006607045dd8bc1164605a439784ff21da17cc962403381d242942ee807b0076017400d85cf22de02b44b183850b76023c3bb90ff11fe2e5c5f88b2f1062029c19982e90c6601b2018c05d003617745f58bbd16662fec5ce922f014e20ec5788bb51545003e00280cb0bde00cc007857f0e1a00dc29c400f8066001400780cb0bde00d401880378e3200fa018c70d0eda4a9408394590d0e00c408f40358afe00ce00280cb07b9003e386800511f6003c1ee85ef008d003e00280dd0d661d62002c005136a00dc8ee85ef001d001601b801b014e0014a2c803509e201e42f784d709a6008c47591dd01661c342cb804512da014403784c10066061c06883f500c2025c11a80d280df085407a82cf042500d603c800500361cf405385ef004601ec8ee8075252201f429381870e1a165c2ca89cb01a201bc4b68035112d01f6332929116be00ec8ee8839003501d62f78023000a00cc3b6818f03160d5c08c403380461db429385170e1a06241ab82aa800b006c1d2857b014e1db40b192e5000a199427980750b9e17bc901807d01622c04011807b0e1a16541178103023a2d448ee8441084a34742dc817f05ce00cc07580bb14fa03bc0ad808f151d00ce361863b0cca02841fd8032814301ec01d801b13c22d0418289fb07e2289c050407580ea4eaa03cd0a507b900de4c380a7006e1a6402186530d7a03543324037814e5164016803701e203dc06c8079062a00ea07bc795005307f46018c1116f62fe45558029167d03c605380ff036901e65e481c117762c8c5ad8bc3177a258c2e884ff00f103665e481c117762c8c4768bbc814302845834069806e2b42032c75f09fe1cbc89794808077068c01d83e100ca01a43bf803a80d32d8c85285ed007617743ad801b17aa1c348b7873117ae2f7c034851d171e2cac049c38701b100ee5db803b0126216c00d4093812600ee01d8be681272edc0498b8f01e24e845ea802b017e02745b140f18bba2f5a049cbb7007648d45f3403b8f06019401d801b0126037e00480c1870201aa01dc0930076030206bc7170702431c1e792cd0a9e168c1b0409383461e4c05f80d701262e3c0d1878316562d8c03283710e0a00745ef85f301b62a641378e0b0d06169442885b909fa1c3409140db80164a6c1cb879b0912124a06bc1a3018200bc34740cd81ae06fa060c78300c902ee24d8287050637f204bcab9039a0dec530408d8dd61bc42c680c080bb020c5ad405b852e300a00ac0df152207041b98b888013005c2028133019a03dc09080a70012065491a876d012e1c64966805b02f205d406d80f1009e131c02e810f07420914347837b011a22e43158014812f07e400b8009024204ac361863b1882101409980cd01ee029c0ca8113246a016c08581f705ee036c078804f046e025c8e8810106f625bc05d4101832a043c09781008257005c2028133019a03dc09080a7001248d4966805b03ee036c078812b0262) (ReplayFast.packedGroup 6 0xc5ce8af10d6200040de8aa304da1264a2c8b328007004443c80010be600141a4800d05da000c60181bd002e1c0c05f8013154609bc1b98683083a16942dc8851005e13f438681231665004e43c83490006005c009400f8b0a0012003c0e70009000e00a86fb0022000400781af0d1a003443c820f0a3e0044007800317f2001400a8397024a002c10f801903ee07e40038073008e12fa00cc005099e0052001c011000a0054000800f035e1c0c006872f09fe0414001847f099e2cfa00ac011001e2aac008800f10f2001400a80e7041d0056008800f035e0004381800d05da001401a8312801f00341a48001000a153405f802f001e1c0c00a81390016208c01d85bb0af21a0c3ad8a9e802b00342a68013817e036c002400f800a00342a680bf01b60014006854d017e00bc0da870d077e0d2443c80010c06055c09c80190e6a003a006c1b700260034002868f005e2c32009c01100021a341a48879000a0f8400689a311ca2b1c3eb801f009e026c05b812d0b8229f2006c01116f5000e0088005072e0dc417d800110f209cc47f87a9041e170405c801328e2038c59d40018022003400a80bf00021e4c6084001801a00540028003028e1a3c00040178022016c5ce4001802208945558b7b000a0e4c05f86fd17560dcc00080210112016c00e8bf909fe02a400b401d802202fc5d58005004202241128aab16f60bb409286fd012a424400e4021802200141128aab17562dec17680bf0016006c1e291e710a62144a0291592352305ca0d8afc8007003400a8002802f21442fd400380221a3c59f8017175602fc001801106e22dec19b801116f64fbc60b832b15f9005e008868f000602fc37e8005014e148457e8aab002e300ca33803b017a240409a93ef182d000e00880bf00420824076868f00220084104894b017e1bf45fc8bab00462aac10d800300222fe45bd872f1756006c08280c51805000e0088b7b0e5e1bf4002800300b6083c01a89768047004405f802104122dec5fc872f1756252c37e8023003651b402d84ff28ce083c4728662804703cc8be91e680430044002800b017e1bf41f08381014e035c290801b01f617bc0048021000240947e480e10d1e28345048b7b167e2fe457e8aab18060ba402f82cd0afa0da2010c0a70d1e005e0089402802b005c00a401d841e23941894017803a001200ac017001a00144b18b3716ea00840118011002a2fec608800d000a1a0c8f88ba311f20e0401e909d15ee006c2d49130802b004400a8c11001a00140128aa50d0647c45d188f907020d0c01e909d15ee173c898801a804b001400683a3070a2bdc00f8ba3061e03040be80aa80430014010802381b62a92010c01116ea0054011800d18222e8c01085b9000a002c20e915d1222141c28692612552030c0818026804300140058020804716e4002800b061e00864118202802f00bc0024015802230440028113077e2e8a006c1e5002200140068393002e0124035804103ee07e403b8014802f0044002814700cd005629d875900720392006c0110d32001400a8687003a02fc11183810019005600a80110d32001400e82c300cd005600881af03421ac40db8729002a06f434c81b50ec200140ab801d017e1c5ca3382230e020cdc01d876d01ae120c34b82ad0036043c13d827905be138c00b800905220bf42fa86d306b6024408d810d036213a42d5873b01020cd407e4015800a00740088005017e1484111400f837a06dc0da81eb03ca069c00787290be61c1c27f93870cd61692007c1a70b9e4aa410540038bc6000a002c879002209243ad873d001e005401080051712029c54840058e7a003c00280150042008c053879502ad005639e800f000a00540128795034e082c0d08727125209c448490af22a206da012c015011e069c10581a1036e0fcc1188024802b00441a484b503822eec5de8adb0e4e13fc2e886b10f0e242c4849121215e43b43eb803b164600a400a90b51782022c5ad4029a15e44545ad402184fe00845c4802906ce515c01640298022516406c80af007500968ba82350361008603480050042069c1058727293223c4486823121fa45d40d88b09036d00863ca80058022300c5fc84ff035e2f240478005014e2eac5bd872f05da0e9c37d820f0cc600440d787050e062cfc1128c10800b00842e780111806009401d81af1792031c0fe8029182e45d43268005279203e43ff89188053004457e8483035e1a545e4882516f500160088afd004a083c01d81af1792031c0478c03000a305c86f81350086240446a40058022009410780290022193439983d90e1a00143ab40298022193439981af1792031c57e82cf00522eac8f6808701ed00a6008870d035e023c1d490292032355408a817f05561d5c04681d8804b0d3434291750c9a4f24a154021802206bc5e480c718062fe427f8021175600949748c110be61c0c70c8b7a804b00446018bf9035e023c01d820f21fe00cc365856f074a027a010c01118062fe40d78bc9011e008401d90ff0e0a516459f4021802200145e485c925d21274014400f802202fc2df89410bde008400781af18062f245fc808f28b22cfc38290ff019e00ea007c0bf0b7e00940158795002202fc2df8021014e028c016800f240617bc4a08b2301b200ec2e492e9178208bc1088ffb02f6)) (q (ReplayFast.packedGroup 2 0x3e002801b002603240088005002600bc23f80030002180c5d58ad10d62001c01d800f00c5004e00880bf0006085c002847f0036002c1c08012801b00140058003035a0e04006801b08fe004e1e7840a801b001400180df03590026003800510f2000c5ce800d218e006c0048172801b004401d88791806) (q (ReplayFast.packedGroup 1 0x140058009000621e430185f30e7a00bc386811100262c645a9894b000e00ec10c8065172e141439a835905aa01fc4a7804b016a2a12009c00501be) (ReplayFast.packedGroup 0 0x7800101be0012000c011000202fc00182168003003c000800d0e06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33173 : (runProg 6 (evenMask 217) (s33173,get4 s33173 0) p33173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5976 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h77 h78 h87 h91 h92 h103 h106 h112 h120
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33173 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z7568,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R Z4665 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1627,(R (R Z5821 u48 48) u112 112),Z1627,Z1627⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6798,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z168 68),Z3690,Z7797,(R u68 Z168 68)⟩,⟨Z1082,Z5102,Z1082,Z1082⟩,⟨(R u53 Z1877 53),Z6094,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2748 117),(R Z6960 u92 92),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3877,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1300,(R Z5311 u87 87),Z1300,Z1300⟩,⟨(R u57 Z2097 57),Z6326,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2950 57),(R (R Z7177 u77 77) u92 92),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4262,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1529 78),(R Z5500 u91 91),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6537,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3209,(R Z7316 u77 77),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3539,Z7647,(R u65 Z24 65)⟩,⟨Z903,Z4708,Z903,Z903⟩,⟨(R u65 Z1689 65),Z5855,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6839,Z2611,Z2611⟩⟩,⟨⟨(R Z225 u77 77),Z3735,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1118,Z5163,Z1118,Z1118⟩,⟨Z1937,Z6162,Z1937,Z1937⟩,⟨(R u117 Z2784 117),(R Z7042 u92 92),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z4094 u48 48) u112 112),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1346,Z5343,Z1346,Z1346⟩,⟨(R u106 Z2171 106),Z6378,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3002 57),Z7198,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z711,(R (R (R Z4342 u48 48) u91 91) u112 112),Z711,Z711⟩,⟨(R u78 Z1546 78),Z5564,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2310,Z6576,Z2310,Z2310⟩,⟨Z3323,(R Z7389 u77 77),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3581,(R Z7700 u92 92),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z967 u91 91),(R (R Z4972 u48 48) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1765,Z5982,Z1765,Z1765⟩,⟨Z2690,(R Z6906 u92 92),Z2690,Z2690⟩⟩,⟨⟨Z302,Z3787,Z302,Z302⟩,⟨Z1148,(R Z5207 u87 87),Z1148,Z1148⟩,⟨Z1971,Z6206,Z1971,Z1971⟩,⟨(R (R u120 (R Z2909 u119 119) 120) u128 128),Z7078,(R (R u120 (R Z2909 u119 119) 120) u128 128),(R (R u120 (R Z2909 u119 119) 120) u128 128)⟩⟩,⟨⟨(R Z545 u91 91),Z4142,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1415,Z5403,Z1415,Z1415⟩,⟨Z2190,Z6430,Z2190,Z2190⟩,⟨Z3068,(R Z7245 u92 92),Z3068,Z3068⟩⟩,⟨⟨Z736,Z4414,Z736,Z736⟩,⟨Z1567,(R (R Z5632 u48 48) u112 112),Z1567,Z1567⟩,⟨(R u106 Z2379 106),Z6658,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3375,(R Z7441 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3632,Z7739,(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R Z5060 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),Z6042,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2716,(R Z6927 u77 77),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z351 4),Z3830,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u120 Z1226 120),(R Z5246 u87 87),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R (R u103 Z2027 103) u119 119),(R Z6272 u77 77),(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u121 Z2933 121),(R Z7122 u92 92),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4202 u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1497 u77 77),(R Z5446 u91 91),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2224,Z6482,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7268,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z766,Z4510,Z766,Z766⟩,⟨Z1606,(R (R Z5688 u48 48) u112 112),Z1606,Z1606⟩,⟨(R u103 Z2441 103),Z6734,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3422,Z7492,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R Z7586 u92 92),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R (R Z4669 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1646,Z5837,Z1646,Z1646⟩,⟨Z2579,(R Z6818 u92 92),Z2579,Z2579⟩⟩,⟨⟨(R u68 Z172 68),Z3718,Z7812,(R u68 Z172 68)⟩,⟨Z1093,Z5113,Z1093,Z1093⟩,⟨(R u117 Z1905 117),Z6112,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z6989 u92 92),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R u65 Z427 65),Z3882,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1311,(R Z5315 u91 91),Z1311,Z1311⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6338,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2973 121),(R Z7182 u77 77),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 (R Z699 u77 77) 78),Z4292,(R u78 (R Z699 u77 77) 78),(R u78 (R Z699 u77 77) 78)⟩,⟨Z1533,(R (R Z5514 u48 48) u112 112),Z1533,Z1533⟩,⟨(R (R Z2268 u42 42) u48 48),Z6545,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3256,(R (R Z7343 u77 77) u92 92),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,Z7656,(R u65 Z29 65)⟩,⟨Z913,Z4907,Z913,Z913⟩,⟨Z1712,Z5867,Z1712,Z1712⟩,⟨Z2635,Z6871,Z2635,Z2635⟩⟩,⟨⟨Z251,Z3741,Z251,Z251⟩,⟨Z1124,(R (R Z5176 u48 48) u112 112),Z1124,Z1124⟩,⟨Z1945,Z6178,Z1945,Z1945⟩,⟨(R u117 Z2788 117),Z7046,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,⟨Z1358,Z5351,Z1358,Z1358⟩,⟨(R u106 Z2176 106),Z6390,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3012 57),Z7209,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z715,(R Z4350 u91 91),Z715,Z715⟩,⟨Z1555,(R (R Z5570 u48 48) u112 112),Z1555,Z1555⟩,⟨Z2320,Z6602,Z2320,Z2320⟩,⟨Z3333,Z7402,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3586,(R Z7718 u92 92),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),Z4978,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1790 u39 39),Z5990,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2694,Z6911,Z2694,Z2694⟩⟩,⟨⟨(R Z307 u39 39),Z3793,(R Z307 u39 39),(R Z307 u39 39)⟩,⟨Z1155,(R (R Z5217 u87 87) u91 91),Z1155,Z1155⟩,⟨Z1975,Z6222,Z1975,Z1975⟩,⟨(R u57 Z2917 57),Z7086,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4166,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,Z5416,Z1447,Z1447⟩,⟨Z2196,(R Z6450 u92 92),Z2196,Z2196⟩,⟨Z3072,Z7251,Z3072,Z3072⟩⟩,⟨⟨Z740,(R (R Z4444 u48 48) u112 112),Z740,Z740⟩,⟨Z1571,(R (R Z5637 u48 48) u112 112),Z1571,Z1571⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6682,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3382,Z7450,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3639,Z7756,(R u4 Z156 4)⟩,⟨(R Z1018 u92 92),(R Z5073 u91 91),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u4 Z1838 4),Z6052,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2726 53),Z6934,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3839,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),(R Z5256 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2052 u39 39) u48 48),Z6296,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u121 Z2937 121),Z7128,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z619,(R (R (R Z4226 u48 48) u87 87) u112 112),Z619,Z619⟩,⟨Z1501,(R Z5473 u91 91),Z1501,Z1501⟩,⟨Z2232,(R Z6496 u92 92),Z2232,Z2232⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7287,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z4624 u48 48) u112 112),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1614,Z5696,Z1614,Z1614⟩,⟨(R u103 Z2445 103),Z6754,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3428,(R Z7512 u92 92),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,Z7597,(R u1 Z15 1)⟩,⟨Z882,Z4674,Z882,Z882⟩,⟨(R Z1656 u128 128),(R (R Z5842 u48 48) u112 112),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2598,Z6825,Z2598,Z2598⟩⟩,⟨⟨(R u1 Z176 1),Z3724,Z7846,(R u1 Z176 1)⟩,⟨Z1101,(R (R Z5120 u48 48) u112 112),Z1101,Z1101⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6126 u92 92),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2760 53),Z7004,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3886,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1335 u92 92),(R Z5326 u91 91),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u121 Z2125 121),(R Z6358 u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2977 121),Z7189,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 (R Z703 u77 77) 78),Z4308,(R u78 (R Z703 u77 77) 78),(R u78 (R Z703 u77 77) 78)⟩,⟨Z1537,Z5526,Z1537,Z1537⟩,⟨Z2276,Z6553,Z2276,Z2276⟩,⟨(R Z3263 u119 119),(R Z7357 u77 77),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3566,Z7682,(R u65 Z33 65)⟩,⟨Z917,(R (R (R Z4930 u48 48) u87 87) u112 112),Z917,Z917⟩,⟨(R Z1736 u42 42),Z5958,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2649,Z6884,Z2649,Z2649⟩⟩,⟨⟨(R u78 Z263 78),Z3757,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1128,Z5186,Z1128,Z1128⟩,⟨Z1954,(R Z6189 u92 92),Z1954,Z1954⟩,⟨(R u53 Z2821 53),Z7051,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z520,Z4118,Z520,Z520⟩,⟨Z1367,Z5388,Z1367,Z1367⟩,⟨(R u106 Z2182 106),(R Z6406 u92 92),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z3026 121),Z7224,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z719,(R Z4366 u91 91),Z719,Z719⟩,⟨Z1559,Z5576,Z1559,Z1559⟩,⟨(R Z2344 u77 77),Z6618,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3351,Z7421,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3593,(R Z7724 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5022 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1808 103),Z6006,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u120 Z2699 120),(R Z6917 u77 77),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z334,Z3799,Z334,Z334⟩,⟨Z1185,(R (R (R Z5228 u48 48) u87 87) u112 112),Z1185,Z1185⟩,⟨(R u103 Z2007 103),(R Z6242 u77 77),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2925 57),Z7097,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4182,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1471,(R Z5423 u91 91),Z1471,Z1471⟩,⟨Z2207,Z6456,Z2207,Z2207⟩,⟨(R Z3099 u128 128),Z7255,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z750,Z4452,Z750,Z750⟩,⟨Z1583,Z5645,Z1583,Z1583⟩,⟨Z2413,Z6716,Z2413,Z2413⟩,⟨Z3388,Z7462,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3645,Z7763,(R u68 Z160 68)⟩,⟨(R u53 Z1038 53),(R (R Z5081 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),Z6061,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),Z6938,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3860,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z5285 u48 48) u87 87) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z6308 u92 92),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u121 Z2941 121),Z7138,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4242 u87 87),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1507,(R Z5482 u91 91),Z1507,Z1507⟩,⟨Z2237,(R Z6506 u92 92),Z2237,Z2237⟩,⟨(R u64 Z3169 64),(R Z7297 u77 77),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4652 u48 48) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u64 Z1619 64),(R (R Z5796 u48 48) u112 112),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2507,Z6779,Z2507,Z2507⟩,⟨Z3445,(R Z7518 u92 92),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,Z7643,(R u65 Z20 65)⟩,⟨Z890,Z4692,Z890,Z890⟩,⟨(R u1 Z1666 1),(R (R Z5850 u48 48) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,(R Z6833 u92 92),Z2605,Z2605⟩⟩,⟨⟨(R u65 Z207 65),Z3729,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1113,(R (R Z5131 u48 48) u112 112),Z1113,Z1113⟩,⟨Z1929,Z6136,Z1929,Z1929⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7037 u77 77),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u78 Z472 78),Z4050,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1339,(R (R Z5333 u48 48) u112 112),Z1339,Z1339⟩,⟨(R u106 Z2164 106),Z6368,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2981 121),Z7193,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z707,(R Z4320 u91 91),Z707,Z707⟩,⟨(R u78 Z1542 78),Z5553,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R Z2293 u112 112),Z6561,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u64 Z3277 64),(R Z7365 u77 77),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3575,(R Z7692 u92 92),(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,(R (R Z4945 u48 48) u112 112),Z940,Z940⟩,⟨(R u106 Z1746 106),Z5972,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2665 u119 119),(R Z6901 u77 77),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u78 Z274 78),Z3780,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1137,(R Z5195 u87 87),Z1137,Z1137⟩,⟨Z1963,Z6196,Z1963,Z1963⟩,⟨(R u120 Z2904 120),(R Z7071 u92 92),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R Z540 u91 91),Z4128,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1401,(R (R Z5398 u48 48) u112 112),Z1401,Z1401⟩,⟨(R u106 Z2186 106),Z6414,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3037 121),Z7232,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z723,(R (R Z4396 u48 48) u112 112),Z723,Z723⟩,⟨Z1563,Z5596,Z1563,Z1563⟩,⟨Z2348,Z6638,Z2348,Z2348⟩,⟨Z3357,(R Z7435 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3613,Z7734,(R u4 Z144 4)⟩,⟨(R u4 Z989 4),(R (R Z5039 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1825 4),Z6022,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2706,(R Z6922 u77 77),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z341 4),Z3806,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1219,(R Z5239 u87 87),Z1219,Z1219⟩,⟨(R u103 Z2014 103),(R Z6258 u77 77),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u57 Z2929 57),(R Z7118 u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4192 u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1475,(R Z5430 u91 91),Z1475,Z1475⟩,⟨Z2215,Z6466,Z2215,Z2215⟩,⟨(R (R Z3103 u92 92) u128 128),Z7261,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z754 u77 77),(R (R Z4486 u48 48) u112 112),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R (R Z1601 u87 87) u91 91),Z5681,(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R (R Z2423 u39 39) u48 48),Z6721,(R (R Z2423 u39 39) u48 48),(R (R Z2423 u39 39) u48 48)⟩,⟨Z3415,Z7480,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3671,Z7784,(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R Z5088 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1862 68),Z6080,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),Z6943,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3873,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1282 u91 91),(R (R (R Z5295 u48 48) u87 87) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u120 Z2068 120),Z6314,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2945 121),Z7143,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4252 u87 87),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1515,(R (R (R Z5492 u48 48) u91 91) u112 112),Z1515,Z1515⟩,⟨Z2241,(R Z6518 u92 92),Z2241,Z2241⟩,⟨(R Z3205 u128 128),(R Z7302 u77 77),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u78 Z798 78),(R (R Z4661 u48 48) u112 112),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1623,(R (R Z5801 u48 48) u112 112),Z1623,Z1623⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6791,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3470,Z7527,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7578 u92 92),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z4666 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1634,(R (R Z5822 u48 48) u112 112),Z1634,Z1634⟩,⟨Z2560,Z6803,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z169 68),Z3691,Z7801,(R u68 Z169 68)⟩,⟨Z1087,Z5103,Z1087,Z1087⟩,⟨(R u53 Z1879 53),Z6102,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),Z6972,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3879,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,(R Z5312 u87 87),Z1302,Z1302⟩,⟨(R u57 Z2100 57),Z6328,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2951 57),(R Z7178 u77 77),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4286 u48 48) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1530,(R Z5507 u91 91),Z1530,Z1530⟩,⟨(R (R Z2265 u42 42) u48 48),Z6538,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨Z3211,(R (R Z7321 u77 77) u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3540,Z7648,(R u65 Z25 65)⟩,⟨Z905,Z4722,Z905,Z905⟩,⟨(R u65 Z1692 65),Z5856,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6844,Z2613,Z2613⟩⟩,⟨⟨Z228,Z3737,Z228,Z228⟩,⟨Z1119,(R (R Z5165 u48 48) u112 112),Z1119,Z1119⟩,⟨Z1939,(R Z6170 u77 77),Z1939,Z1939⟩,⟨(R u117 Z2785 117),Z7043,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4095 u48 48) u112 112),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1347,(R (R Z5345 u48 48) u112 112),Z1347,Z1347⟩,⟨(R u106 Z2173 106),Z6380,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3003 57),Z7199,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z712,(R (R (R Z4343 u48 48) u91 91) u112 112),Z712,Z712⟩,⟨Z1548,(R (R Z5566 u48 48) u112 112),Z1548,Z1548⟩,⟨Z2316,Z6578,Z2316,Z2316⟩,⟨Z3325,(R Z7392 u77 77),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3582,(R Z7703 u92 92),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z968 u87 87) u91 91),Z4973,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R Z1787 u39 39),(R Z5986 u92 92),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2691 u56 56),Z6907,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R Z303 u39 39),Z3789,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1151,(R (R Z5208 u87 87) u91 91),Z1151,Z1151⟩,⟨Z1972,Z6210,Z1972,Z1972⟩,⟨(R (R u120 (R Z2910 u119 119) 120) u128 128),Z7082,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R (R u120 (R Z2910 u119 119) 120) u128 128)⟩⟩,⟨⟨Z546,Z4154,Z546,Z546⟩,⟨Z1418,Z5407,Z1418,Z1418⟩,⟨Z2193,Z6434,Z2193,Z2193⟩,⟨(R u64 Z3069 64),Z7248,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z737,Z4418,Z737,Z737⟩,⟨Z1568,(R (R Z5633 u48 48) u112 112),Z1568,Z1568⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6662,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3376,(R Z7442 u92 92),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3633,Z7744,(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),(R Z5065 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),Z6044,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2722 53),(R Z6928 u77 77),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3833,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u120 Z1228 120),(R Z5250 u87 87),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R u103 Z2028 103) u119 119),(R Z6278 u77 77),(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R u121 Z2934 121),(R Z7123 u92 92),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4206 u87 87),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1498 u77 77),(R (R (R Z5447 u48 48) u91 91) u112 112),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2225,Z6486,Z2225,Z2225⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7279,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4596 u48 48) u112 112),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1609,(R (R Z5690 u48 48) u112 112),Z1609,Z1609⟩,⟨(R u103 Z2442 103),Z6742,(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3424,(R Z7501 u92 92),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7588,(R u1 Z12 1)⟩,⟨Z859,(R (R Z4670 u48 48) u112 112),Z859,Z859⟩,⟨(R Z1653 u92 92),(R (R Z5838 u48 48) u112 112),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2581,Z6819,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z173 68),Z3719,Z7821,(R u68 Z173 68)⟩,⟨Z1095,Z5114,Z1095,Z1095⟩,⟨(R u117 Z1907 117),Z6114,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,Z6992,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z428 65),Z3883,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,(R Z5319 u91 91),Z1313,Z1313⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6342,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2974 121),(R Z7184 u77 77),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u78 (R Z700 u77 77) 78),Z4294,(R u78 (R Z700 u77 77) 78),(R u78 (R Z700 u77 77) 78)⟩,⟨(R u78 Z1534 78),Z5519,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u106 Z2270 106),Z6546,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R Z3258 u119 119) u128 128),(R (R Z7344 u77 77) u92 92),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3548,Z7661,(R u65 Z30 65)⟩,⟨Z914,(R (R Z4914 u48 48) u112 112),Z914,Z914⟩,⟨Z1724,Z5872,Z1724,Z1724⟩,⟨Z2639,Z6872,Z2639,Z2639⟩⟩,⟨⟨(R Z253 u14 14),Z3749,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1125,(R (R Z5177 u48 48) u112 112),Z1125,Z1125⟩,⟨Z1948,Z6182,Z1948,Z1948⟩,⟨(R u117 Z2789 117),Z7047,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z514,Z4104,Z514,Z514⟩,⟨Z1363,(R (R Z5356 u48 48) u112 112),Z1363,Z1363⟩,⟨(R u106 Z2177 106),Z6394,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3013 57),(R Z7216 u92 92),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z716,(R Z4352 u91 91),Z716,Z716⟩,⟨Z1556,(R (R Z5571 u48 48) u112 112),Z1556,Z1556⟩,⟨Z2321,Z6606,Z2321,Z2321⟩,⟨Z3337,Z7407,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3587,(R Z7719 u92 92),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4984 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1791 u39 39),Z5994,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2696,Z6912,Z2696,Z2696⟩⟩,⟨⟨(R u103 Z316 103),Z3794,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1182,(R (R Z5220 u87 87) u91 91),Z1182,Z1182⟩,⟨Z1976,Z6226,Z1976,Z1976⟩,⟨(R u57 Z2918 57),Z7092,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4170,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1450,Z5417,Z1450,Z1450⟩,⟨Z2198,Z6453,Z2198,Z2198⟩,⟨Z3076,Z7252,Z3076,Z3076⟩⟩,⟨⟨Z741,Z4446,Z741,Z741⟩,⟨Z1572,Z5638,Z1572,Z1572⟩,⟨(R u106 (R u78 Z2393 78) 106),Z6690,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3384,Z7456,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3641,Z7759,(R u4 Z157 4)⟩,⟨Z1023,Z5074,Z1023,Z1023⟩,⟨(R u68 Z1848 68),Z6054,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),(R Z6935 u92 92),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3840,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),(R Z5277 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2053 u39 39) u56 56),Z6298,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u121 Z2938 121),Z7132,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4228 u48 48) u87 87) u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1502,(R (R (R Z5474 u48 48) u91 91) u112 112),Z1502,Z1502⟩,⟨Z2233,(R Z6498 u92 92),Z2233,Z2233⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7294 u77 77),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z783 u48 48),Z4626,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u64 Z1616 64),(R (R Z5789 u48 48) u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2446,Z6755,Z2446,Z2446⟩,⟨Z3430,(R Z7513 u92 92),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,Z7600,(R u1 Z16 1)⟩,⟨Z885,Z4682,Z885,Z885⟩,⟨(R (R Z1657 u92 92) u128 128),(R (R Z5844 u48 48) u112 112),(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨Z2600,Z6826,Z2600,Z2600⟩⟩,⟨⟨(R u1 Z180 1),Z3725,Z7849,(R u1 Z180 1)⟩,⟨Z1103,Z5122,Z1103,Z1103⟩,⟨(R u117 Z1914 117),Z6129,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2761 53),Z7006,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3891,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1336 u92 92),Z5327,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u121 Z2126 121),Z6361,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7190,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u78 Z704 78),Z4310,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u78 Z1538 78),Z5529,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2278,Z6554,Z2278,Z2278⟩,⟨(R u64 Z3265 64),(R Z7358 u77 77),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,(R Z7688 u92 92),(R u65 Z34 65)⟩,⟨Z922,(R Z4932 u87 87),Z922,Z922⟩,⟨(R Z1738 u42 42),Z5962,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2660 u119 119),(R Z6885 u77 77),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨Z264,Z3763,Z264,Z264⟩,⟨Z1132,Z5190,Z1132,Z1132⟩,⟨Z1957,(R Z6190 u92 92),Z1957,Z1957⟩,⟨(R u120 Z2897 120),(R Z7053 u77 77),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z523,(R Z4122 u87 87),Z523,Z523⟩,⟨Z1395,(R (R Z5390 u48 48) u112 112),Z1395,Z1395⟩,⟨(R u106 Z2183 106),(R Z6408 u92 92),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z3027 121),Z7225,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z720,(R Z4368 u91 91),Z720,Z720⟩,⟨Z1560,Z5584,Z1560,Z1560⟩,⟨(R Z2345 u77 77),Z6622,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3352,Z7424,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3594,(R Z7728 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5029 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z6010,Z1815,Z1815⟩,⟨(R u120 Z2703 120),(R Z6919 u77 77),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u4 Z335 4),Z3800,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1203,(R Z5233 u87 87),Z1203,Z1203⟩,⟨(R u103 Z2008 103),(R Z6246 u77 77),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z2926 57),Z7098,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4184,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1472,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1472,Z1472⟩,⟨Z2210,Z6458,Z2210,Z2210⟩,⟨(R (R Z3100 u92 92) u128 128),Z7257,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z751,Z4458,Z751,Z751⟩,⟨Z1589,Z5646,Z1589,Z1589⟩,⟨Z2414,Z6717,Z2414,Z2414⟩,⟨Z3390,Z7466,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3647,Z7778,(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),Z5082,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),Z6070,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),Z6940,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3861,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R Z5286 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u103 Z2060 103),Z6309,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2942 121),Z7139,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4246 u87 87),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1509,(R Z5486 u91 91),Z1509,Z1509⟩,⟨Z2238,(R Z6510 u92 92),Z2238,Z2238⟩,⟨(R u64 Z3170 64),(R Z7298 u77 77),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u78 Z787 78),(R (R Z4653 u48 48) u112 112),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1620,(R (R Z5797 u48 48) u112 112),Z1620,Z1620⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6782 u92 92),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3446,(R Z7519 u92 92),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,Z7644,(R u65 Z21 65)⟩,⟨Z895,Z4702,Z895,Z895⟩,⟨(R u1 Z1668 1),(R (R Z5851 u48 48) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2607,(R Z6834 u92 92),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z208 65),Z3730,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1114,Z5135,Z1114,Z1114⟩,⟨Z1931,Z6138,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7038,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4054 u87 87),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R Z1340 u92 92),Z5334,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u106 Z2166 106),Z6370,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7194,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z708,(R Z4322 u91 91),Z708,Z708⟩,⟨(R u78 Z1543 78),Z5556,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2299,Z6562,Z2299,Z2299⟩,⟨(R u64 (R (R Z3289 u48 48) u56 56) 64),(R Z7366 u77 77),(R u64 (R (R Z3289 u48 48) u56 56) 64),(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3577,(R Z7693 u92 92),(R u4 (R u1 Z38 1) 4)⟩,⟨Z941,(R (R (R Z4959 u48 48) u91 91) u112 112),Z941,Z941⟩,⟨(R u106 Z1752 106),Z5974,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2666,Z6902,Z2666,Z2666⟩⟩,⟨⟨Z277,Z3783,Z277,Z277⟩,⟨Z1140,(R (R (R Z5201 u48 48) u87 87) u112 112),Z1140,Z1140⟩,⟨Z1965,Z6198,Z1965,Z1965⟩,⟨(R (R u120 (R Z2906 u119 119) 120) u128 128),Z7073,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩⟩,⟨⟨Z541,(R Z4130 u91 91),Z541,Z541⟩,⟨Z1407,(R (R Z5400 u48 48) u112 112),Z1407,Z1407⟩,⟨(R u106 Z2187 106),Z6418,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z3039 121),(R Z7238 u92 92),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z724,Z4398,Z724,Z724⟩,⟨Z1564,(R (R Z5618 u48 48) u112 112),Z1564,Z1564⟩,⟨Z2356,Z6642,Z2356,Z2356⟩,⟨Z3359,(R Z7438 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3615,Z7736,(R u4 Z148 4)⟩,⟨(R u4 Z990 4),(R (R Z5040 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1827 4),Z6030,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2707,(R Z6923 u77 77),Z2707,Z2707⟩⟩,⟨⟨(R u4 Z345 4),Z3808,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u120 Z1221 120),(R (R (R Z5240 u48 48) u87 87) u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u103 Z2021 103),(R Z6262 u77 77),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u121 Z2930 121),(R Z7119 u92 92),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4194 u87 87) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1484,(R (R (R Z5436 u48 48) u91 91) u112 112),Z1484,Z1484⟩,⟨Z2220,Z6470,Z2220,Z2220⟩,⟨(R (R Z3104 u92 92) u128 128),Z7262,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z755 u77 77),(R (R Z4488 u48 48) u112 112),(R Z755 u77 77),(R Z755 u77 77)⟩,⟨(R Z1603 u87 87),Z5682,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R (R Z2426 u39 39) u48 48),Z6725,(R (R Z2426 u39 39) u48 48),(R (R Z2426 u39 39) u48 48)⟩,⟨Z3417,Z7483,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3674,Z7787,(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R Z5089 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1863 68),Z6082,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),Z6946,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z387,Z3874,Z387,Z387⟩,⟨Z1288,(R (R (R Z5296 u48 48) u87 87) u112 112),Z1288,Z1288⟩,⟨(R u120 Z2072 120),Z6316,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2946,(R Z7173 u77 77),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z692 78),(R Z4254 u91 91),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1518,(R (R (R Z5493 u48 48) u91 91) u112 112),Z1518,Z1518⟩,⟨Z2242,(R Z6522 u92 92),Z2242,Z2242⟩,⟨(R Z3206 u128 128),(R Z7303 u77 77),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z809 u112 112),(R (R Z4662 u48 48) u112 112),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u64 Z1624 64),(R (R Z5817 u48 48) u112 112),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6793,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3471,Z7528,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R Z7579 u92 92),(R u1 Z8 1)⟩,⟨(R u65 Z845 65),(R (R Z4667 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1635,Z5823,Z1635,Z1635⟩,⟨Z2572,Z6808,Z2572,Z2572⟩⟩,⟨⟨(R u68 Z170 68),Z3692,Z7805,(R u68 Z170 68)⟩,⟨Z1088,(R (R Z5108 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6106 u77 77),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2750 117),(R Z6982 u92 92),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3880,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1305,(R Z5313 u91 91),Z1305,Z1305⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6330,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2953 57),(R Z7179 u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4288 u48 48) u112 112),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1531,Z5509,Z1531,Z1531⟩,⟨(R Z2266 u42 42),Z6541,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u64 Z3221 64),(R Z7322 u77 77),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3543,Z7649,(R u65 Z26 65)⟩,⟨Z908,Z4726,Z908,Z908⟩,⟨(R u65 Z1700 65),Z5862,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z6845,Z2623,Z2623⟩⟩,⟨⟨(R Z249 u14 14),Z3738,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1121,(R (R Z5172 u48 48) u112 112),Z1121,Z1121⟩,⟨Z1942,Z6174,Z1942,Z1942⟩,⟨(R u117 Z2786 117),Z7044,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R Z4096 u48 48) u112 112),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1349,Z5346,Z1349,Z1349⟩,⟨(R u106 Z2174 106),Z6382,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z3010 57),Z7202,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z713,(R (R (R Z4344 u48 48) u91 91) u112 112),Z713,Z713⟩,⟨Z1553,(R (R Z5567 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2318,Z6580,Z2318,Z2318⟩,⟨Z3327,Z7398,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3583,(R Z7706 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z969 u87 87) u91 91),Z4976,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R Z1788 u39 39),(R Z5988 u92 92),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2692 u56 56),Z6908,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R Z304 u39 39),Z3791,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1153,(R (R Z5210 u87 87) u91 91),Z1153,Z1153⟩,⟨Z1973,Z6214,Z1973,Z1973⟩,⟨(R u57 Z2914 57),Z7083,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4162 u48 48) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1419,Z5410,Z1419,Z1419⟩,⟨Z2194,Z6438,Z2194,Z2194⟩,⟨(R u64 Z3070 64),Z7249,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z738,Z4422,Z738,Z738⟩,⟨Z1569,(R (R Z5635 u48 48) u112 112),Z1569,Z1569⟩,⟨(R u78 Z2383 78),Z6664,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3378,Z7444,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3635,Z7745,(R u4 Z154 4)⟩,⟨(R u68 Z1012 68),(R Z5071 u87 87),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),Z6046,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2724 53),(R Z6929 u77 77),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3835,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1229 u87 87),(R (R (R Z5251 u48 48) u87 87) u112 112),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R (R u103 Z2029 103) u119 119),(R Z6282 u77 77),(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R u121 Z2935 121),(R Z7125 u92 92),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4218 u87 87),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1499 u77 77),(R Z5449 u91 91),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2226,(R Z6493 u92 92),Z2226,Z2226⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7284,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4620,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1612,(R (R Z5691 u48 48) u112 112),Z1612,Z1612⟩,⟨Z2443,Z6751,Z2443,Z2443⟩,⟨Z3425,Z7502,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3500,Z7589,(R u1 Z13 1)⟩,⟨Z864,(R (R Z4671 u48 48) u112 112),Z864,Z864⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5840 u48 48) u112 112),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2582,Z6821,Z2582,Z2582⟩⟩,⟨⟨(R u68 Z174 68),Z3721,Z7837,(R u68 Z174 68)⟩,⟨Z1098,Z5115,Z1098,Z1098⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6118,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2758 53),Z6997,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z436 u77 77),Z3884,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1322,(R (R (R Z5320 u48 48) u91 91) u112 112),Z1322,Z1322⟩,⟨(R u121 Z2121 121),Z6350,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7185 u77 77),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u78 (R Z701 u77 77) 78),Z4296,(R u78 (R Z701 u77 77) 78),(R u78 (R Z701 u77 77) 78)⟩,⟨Z1535,Z5520,Z1535,Z1535⟩,⟨(R u106 Z2271 106),Z6549,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R Z7347 u77 77) u92 92),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,Z7663,(R u65 Z31 65)⟩,⟨Z915,(R Z4923 u87 87),Z915,Z915⟩,⟨(R Z1734 u42 42),Z5914,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2647,Z6876,Z2647,Z2647⟩⟩,⟨⟨(R Z254 u14 14),Z3753,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1126,Z5182,Z1126,Z1126⟩,⟨Z1949,Z6184,Z1949,Z1949⟩,⟨(R u53 Z2817 53),Z7048,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z515,Z4112,Z515,Z515⟩,⟨Z1364,Z5361,Z1364,Z1364⟩,⟨(R u106 Z2178 106),Z6402,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3014 57),Z7217,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z717,(R Z4358 u91 91),Z717,Z717⟩,⟨Z1557,Z5572,Z1557,Z1557⟩,⟨Z2323,Z6610,Z2323,Z2323⟩,⟨Z3339,Z7409,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3589,(R Z7720 u92 92),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),Z4990,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1799,Z5998,Z1799,Z1799⟩,⟨(R u120 Z2697 120),Z6913,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u103 Z322 103),Z3795,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1183,(R (R Z5221 u87 87) u91 91),Z1183,Z1183⟩,⟨(R u103 Z2004 103),(R Z6234 u77 77),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u57 Z2920 57),Z7093,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4172,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1469,(R Z5419 u91 91),Z1469,Z1469⟩,⟨Z2202,Z6454,Z2202,Z2202⟩,⟨Z3086,Z7253,Z3086,Z3086⟩⟩,⟨⟨Z748,Z4448,Z748,Z748⟩,⟨Z1573,Z5641,Z1573,Z1573⟩,⟨(R u78 Z2394 78),Z6694,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3385,Z7458,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3642,Z7760,(R u4 Z158 4)⟩,⟨(R u53 Z1027 53),Z5075,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),(R Z6058 u92 92),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),Z6936,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3841,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z5278 u48 48) u87 87) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2055 u39 39) u48 48) u56 56),Z6302,(R (R (R Z2055 u39 39) u48 48) u56 56),(R (R (R Z2055 u39 39) u48 48) u56 56)⟩,⟨(R u121 Z2939 121),Z7134,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4230 u87 87),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1504,(R Z5476 u91 91),Z1504,Z1504⟩,⟨Z2235,(R Z6500 u92 92),Z2235,Z2235⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7295 u77 77),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z4630,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1617,Z5790,Z1617,Z1617⟩,⟨(R u103 Z2447 103),Z6760,(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3441,(R Z7515 u92 92),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3506,Z7603,(R u1 Z17 1)⟩,⟨Z887,Z4686,Z887,Z887⟩,⟨(R (R Z1658 u92 92) u128 128),(R (R Z5845 u48 48) u112 112),(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,⟨Z2601,(R Z6829 u92 92),Z2601,Z2601⟩⟩,⟨⟨(R u1 Z186 1),Z3726,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1105,Z5125,Z1105,Z1105⟩,⟨(R u117 Z1917 117),Z6130,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2762 53),Z7028,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z464 u42 42),(R Z3915 u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1337 u92 92),Z5328,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u121 Z2128 121),Z6362,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2979 121),(R Z7191 u92 92),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z705,(R Z4314 u91 91),Z705,Z705⟩,⟨Z1539,Z5530,Z1539,Z1539⟩,⟨(R u106 Z2282 106),Z6557,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u64 Z3268 64),(R Z7359 u77 77),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨Z35,Z3570,(R Z7689 u92 92),Z35⟩,⟨Z935,(R Z4936 u87 87),Z935,Z935⟩,⟨(R u106 Z1740 106),(R Z5966 u77 77),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2661 u119 119),Z6886,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u78 Z268 78),Z3775,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1134,Z5191,Z1134,Z1134⟩,⟨Z1961,Z6193,Z1961,Z1961⟩,⟨(R u120 Z2898 120),(R Z7055 u77 77),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z526,(R Z4124 u87 87),Z526,Z526⟩,⟨Z1396,Z5395,Z1396,Z1396⟩,⟨(R u106 Z2184 106),Z6409,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z3028 121),Z7228,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z721,Z4370,Z721,Z721⟩,⟨Z1561,Z5586,Z1561,Z1561⟩,⟨(R Z2346 u77 77),Z6630,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3353,Z7430,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3595,(R Z7730 u92 92),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z5036 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,Z6014,Z1818,Z1818⟩,⟨(R u120 Z2704 120),(R Z6920 u77 77),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u4 Z339 4),Z3801,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1207 u56 56),(R Z5234 u87 87),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u103 Z2010 103),(R Z6253 u77 77),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2927 57),(R Z7107 u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4186,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1473,(R Z5425 u91 91),Z1473,Z1473⟩,⟨Z2212,Z6460,Z2212,Z2212⟩,⟨(R (R Z3101 u92 92) u128 128),Z7259,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z752 u77 77),Z4462,(R Z752 u77 77),(R Z752 u77 77)⟩,⟨Z1595,(R (R Z5673 u48 48) u112 112),Z1595,Z1595⟩,⟨Z2417,Z6718,Z2417,Z2417⟩,⟨Z3412,Z7472,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3649,Z7779,(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),Z5083,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),Z6074,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),Z6941,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3866,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R Z5290 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6310,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u121 Z2943 121),Z7140,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4248 u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1511,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1511,Z1511⟩,⟨Z2239,(R Z6512 u92 92),Z2239,Z2239⟩,⟨(R u64 Z3174 64),(R Z7299 u77 77),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z790,(R (R Z4654 u48 48) u112 112),Z790,Z790⟩,⟨(R u64 Z1621 64),(R (R Z5799 u48 48) u112 112),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6787,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3465,Z7522,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,Z7645,(R u65 Z22 65)⟩,⟨Z897,Z4704,Z897,Z897⟩,⟨(R u1 Z1674 1),(R (R Z5852 u48 48) u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2608,(R Z6835 u92 92),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z213 65),Z3732,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1115,Z5136,Z1115,Z1115⟩,⟨Z1933,Z6142,Z1933,Z1933⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7039,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u106 Z476 106),Z4058,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1343,Z5337,Z1343,Z1343⟩,⟨(R u106 Z2167 106),Z6372,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2999,Z7196,Z2999,Z2999⟩⟩,⟨⟨Z709,(R Z4334 u91 91),Z709,Z709⟩,⟨Z1544,(R (R Z5559 u48 48) u112 112),Z1544,Z1544⟩,⟨Z2302,Z6570,Z2302,Z2302⟩,⟨Z3317,(R Z7367 u77 77),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3578,(R Z7694 u92 92),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z4960 u91 91),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u106 Z1755 106),Z5976,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2668,Z6904,Z2668,Z2668⟩⟩,⟨⟨Z281,Z3784,Z281,Z281⟩,⟨Z1141,(R Z5202 u87 87),Z1141,Z1141⟩,⟨Z1966,Z6200,Z1966,Z1966⟩,⟨(R (R u120 (R Z2907 u119 119) 120) u128 128),Z7076,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R (R u120 (R Z2907 u119 119) 120) u128 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4134,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1409,(R (R Z5401 u48 48) u112 112),Z1409,Z1409⟩,⟨(R u106 Z2188 106),Z6422,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3052,(R Z7239 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z725,Z4404,Z725,Z725⟩,⟨Z1565,(R (R Z5625 u48 48) u112 112),Z1565,Z1565⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6646,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3372,(R Z7439 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3620,Z7737,(R u4 Z150 4)⟩,⟨(R u68 Z999 68),(R (R Z5041 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1828 4),Z6034,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2709 120),(R Z6924 u77 77),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3809,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u120 Z1223 120),(R Z5244 u87 87),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R u103 Z2024 103) u119 119),(R Z6266 u77 77),(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R u121 Z2931 121),(R Z7120 u92 92),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4196 u87 87) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1495,(R Z5441 u91 91),Z1495,Z1495⟩,⟨Z2222,Z6474,Z2222,Z2222⟩,⟨Z3105,Z7263,Z3105,Z3105⟩⟩,⟨⟨(R Z757 u77 77),Z4490,(R Z757 u77 77),(R Z757 u77 77)⟩,⟨(R (R Z1604 u87 87) u91 91),Z5685,(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨(R u103 Z2438 103),Z6731,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3418,(R Z7490 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3675,Z7788,(R u68 Z166 68)⟩,⟨(R Z1070 u87 87),(R (R (R Z5095 u48 48) u91 91) u112 112),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u68 Z1864 68),Z6086,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),Z6947,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3875,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1293,(R (R (R Z5297 u48 48) u87 87) u112 112),Z1293,Z1293⟩,⟨Z2083,Z6318,Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z7175 u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4256 u91 91),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1527,(R Z5494 u91 91),Z1527,Z1527⟩,⟨Z2250,(R Z6526 u92 92),Z2250,Z2250⟩,⟨(R Z3207 u128 128),(R Z7304 u77 77),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z811,(R (R Z4663 u48 48) u112 112),Z811,Z811⟩,⟨(R u64 Z1625 64),(R (R Z5818 u48 48) u112 112),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6795 u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3472,Z7561,Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R Z7580 u92 92),(R u1 Z9 1)⟩,⟨(R u65 Z849 65),(R (R Z4668 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1640,Z5830,Z1640,Z1640⟩,⟨Z2576,Z6809,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z171 68),Z3696,Z7806,(R u68 Z171 68)⟩,⟨Z1090,Z5112,Z1090,Z1090⟩,⟨(R u117 Z1903 117),Z6110,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R Z6983 u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3881,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1310,(R Z5314 u91 91),Z1310,Z1310⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6334,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2955 57),(R Z7180 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z698 78),Z4290,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u78 Z1532 78),Z5513,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2267 u48 48),Z6542,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3237,(R Z7333 u77 77),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3546,Z7650,(R u65 Z28 65)⟩,⟨Z911,Z4730,Z911,Z911⟩,⟨Z1706,Z5866,Z1706,Z1706⟩,⟨Z2634,Z6860,Z2634,Z2634⟩⟩,⟨⟨(R Z250 u14 14),Z3739,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1123,(R (R Z5175 u48 48) u112 112),Z1123,Z1123⟩,⟨Z1944,Z6176,Z1944,Z1944⟩,⟨(R u117 Z2787 117),Z7045,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z493,Z4100,Z493,Z493⟩,⟨Z1352,Z5347,Z1352,Z1352⟩,⟨(R u106 Z2175 106),Z6386,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3011 57),Z7205,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z714,(R Z4346 u91 91),Z714,Z714⟩,⟨Z1554,(R (R Z5569 u48 48) u112 112),Z1554,Z1554⟩,⟨Z2319,Z6594,Z2319,Z2319⟩,⟨Z3331,(R Z7400 u92 92),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3585,(R Z7708 u92 92),Z88⟩,⟨Z970,Z4977,Z970,Z970⟩,⟨Z1789,Z5989,Z1789,Z1789⟩,⟨(R u120 Z2693 120),Z6909,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R Z306 u39 39),Z3792,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1154,(R (R (R (R Z5215 u48 48) u87 87) u91 91) u112 112),Z1154,Z1154⟩,⟨Z1974,Z6218,Z1974,Z1974⟩,⟨(R u57 Z2916 57),(R Z7084 u92 92),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4164 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1420,Z5411,Z1420,Z1420⟩,⟨Z2195,Z6442,Z2195,Z2195⟩,⟨(R u64 Z3071 64),Z7250,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z739,(R (R Z4442 u48 48) u112 112),Z739,Z739⟩,⟨Z1570,(R (R Z5636 u48 48) u112 112),Z1570,Z1570⟩,⟨(R u78 Z2384 78),Z6666,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3380,Z7449,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3637,Z7755,(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),(R Z5072 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),Z6050,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2725 53),Z6933,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3837,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1235,(R Z5252 u87 87),Z1235,Z1235⟩,⟨Z2030,Z6294,Z2030,Z2030⟩,⟨(R u121 Z2936 121),(R Z7126 u92 92),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z615,(R Z4222 u87 87),Z615,Z615⟩,⟨Z1500,(R Z5452 u91 91),Z1500,Z1500⟩,⟨Z2230,(R Z6494 u92 92),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7285,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R (R Z4623 u48 48) u112 112),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R u64 Z1613 64),(R (R Z5692 u48 48) u112 112),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u103 Z2444 103),Z6752,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3427,Z7509,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,Z7595,(R u1 Z14 1)⟩,⟨Z869,(R (R Z4672 u48 48) u112 112),Z869,Z869⟩,⟨(R (R Z1655 u92 92) u128 128),(R (R Z5841 u48 48) u112 112),(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨Z2585,Z6823,Z2585,Z2585⟩⟩,⟨⟨Z175,Z3722,Z7843,Z175⟩,⟨Z1100,Z5118,Z1100,Z1100⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6122,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2759 53),Z6998,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z440,Z3885,Z440,Z440⟩,⟨Z1331,(R Z5325 u91 91),Z1331,Z1331⟩,⟨(R u121 Z2123 121),Z6354,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2976 121),(R Z7186 u77 77),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u78 (R Z702 u77 77) 78),Z4302,(R u78 (R Z702 u77 77) 78),(R u78 (R Z702 u77 77) 78)⟩,⟨(R u78 Z1536 78),(R (R Z5525 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u106 Z2272 106),Z6550,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3261 u119 119) u128 128),(R Z7353 u77 77),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,Z7674,(R u65 Z32 65)⟩,⟨Z916,(R Z4924 u87 87),Z916,Z916⟩,⟨Z1735,Z5954,Z1735,Z1735⟩,⟨Z2648,Z6878,Z2648,Z2648⟩⟩,⟨⟨(R u78 Z262 78),Z3756,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1127,Z5185,Z1127,Z1127⟩,⟨Z1951,Z6186,Z1951,Z1951⟩,⟨(R u53 Z2819 53),Z7049,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z517,Z4116,Z517,Z517⟩,⟨Z1366,(R (R Z5383 u48 48) u112 112),Z1366,Z1366⟩,⟨(R u106 Z2180 106),Z6404,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3015 57),Z7218,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z718,(R Z4362 u91 91),Z718,Z718⟩,⟨Z1558,Z5574,Z1558,Z1558⟩,⟨Z2342,Z6614,Z2342,Z2342⟩,⟨Z3341,(R Z7412 u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3591,(R Z7721 u92 92),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4995 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z1803 103),Z6002,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u120 Z2698 120),Z6914,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R Z328 u87 87),Z3797,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1184,(R Z5222 u87 87),Z1184,Z1184⟩,⟨(R u103 Z2005 103),(R Z6238 u77 77),(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u57 Z2922 57),(R Z7096 u92 92),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4178,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1470,(R Z5422 u91 91),Z1470,Z1470⟩,⟨Z2204,Z6455,Z2204,Z2204⟩,⟨Z3092,Z7254,Z3092,Z3092⟩⟩,⟨⟨Z749,Z4450,Z749,Z749⟩,⟨Z1582,Z5642,Z1582,Z1582⟩,⟨Z2401,Z6702,Z2401,Z2401⟩,⟨Z3386,Z7459,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3644,Z7761,(R u68 Z159 68)⟩,⟨(R u53 Z1032 53),Z5080,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R Z6060 u92 92),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),Z6937,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3854,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),(R Z5283 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6306 u92 92),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 Z2940 121),Z7137,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z622 u14 14),(R Z4234 u87 87),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1505,(R (R (R Z5481 u48 48) u91 91) u112 112),Z1505,Z1505⟩,⟨Z2236,(R Z6502 u92 92),Z2236,Z2236⟩,⟨Z3158,(R (R Z7296 u77 77) u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4650 u48 48) u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1618,Z5794,Z1618,Z1618⟩,⟨(R Z2450 u112 112),(R Z6767 u77 77),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3443,(R Z7516 u92 92),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R Z7633 u92 92),(R u1 Z18 1)⟩,⟨Z888,Z4690,Z888,Z888⟩,⟨(R u1 Z1663 1),(R (R Z5846 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,(R Z6831 u92 92),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z202 65),Z3727,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1108,Z5126,Z1108,Z1108⟩,⟨Z1924,Z6134,Z1924,Z1924⟩,⟨(R u53 Z2763 53),Z7031,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3963,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1338 u92 92),Z5332,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u106 Z2163 106),Z6366,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7192,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z706,(R Z4318 u91 91),Z706,Z706⟩,⟨(R u78 Z1540 78),(R (R Z5552 u48 48) u112 112),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R u106 Z2284 106),Z6558,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u64 Z3271 64),(R Z7360 u77 77),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3574,(R Z7691 u92 92),(R u4 (R u1 Z36 1) 4)⟩,⟨Z938,Z4938,Z938,Z938⟩,⟨(R u106 Z1743 106),Z5970,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2662 u119 119),(R Z6890 u92 92),(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u78 Z269 78),Z3778,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1135,Z5192,Z1135,Z1135⟩,⟨Z1962,Z6194,Z1962,Z1962⟩,⟨(R u120 Z2901 120),(R (R Z7057 u77 77) u92 92),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z532,Z4126,Z532,Z532⟩,⟨Z1398,(R (R Z5397 u48 48) u112 112),Z1398,Z1398⟩,⟨(R u106 Z2185 106),Z6410,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z3036 121),Z7230,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z722,(R (R Z4394 u48 48) u112 112),Z722,Z722⟩,⟨Z1562,(R (R Z5591 u48 48) u112 112),Z1562,Z1562⟩,⟨(R Z2347 u77 77),Z6634,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3355,(R Z7434 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3596,Z7733,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z5037 u48 48) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),Z6018,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2705 120),(R (R Z6921 u77 77) u92 92),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3803,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1208 u56 56),(R Z5235 u87 87),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u103 Z2012 103),(R Z6254 u77 77),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u57 Z2928 57),Z7108,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4190 u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1474,(R Z5429 u91 91),Z1474,Z1474⟩,⟨Z2214,Z6462,Z2214,Z2214⟩,⟨(R Z3102 u92 92),Z7260,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z753 u77 77),Z4466,(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R (R Z1600 u87 87) u91 91),(R (R Z5680 u48 48) u112 112),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨Z2420,Z6719,Z2420,Z2420⟩,⟨Z3413,Z7477,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3651,Z7783,(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),Z5087,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),Z6078,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),Z6942,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3868,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z5292 u48 48) u87 87) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6312,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u121 Z2944 121),Z7142,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4250 u87 87),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1513,(R (R (R Z5491 u48 48) u91 91) u112 112),Z1513,Z1513⟩,⟨Z2240,(R Z6514 u92 92),Z2240,Z2240⟩,⟨Z3183,(R Z7301 u77 77),Z3183,Z3183⟩⟩,⟨⟨(R u78 Z796 78),(R (R Z4656 u48 48) u112 112),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u64 Z1622 64),(R (R Z5800 u48 48) u112 112),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6789,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3469,Z7523,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,Z7646,(R u65 Z23 65)⟩,⟨Z901,Z4706,Z901,Z901⟩,⟨Z1680,Z5854,Z1680,Z1680⟩,⟨Z2610,(R Z6837 u92 92),Z2610,Z2610⟩⟩,⟨⟨(R u65 Z214 65),Z3733,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1116,(R (R Z5158 u48 48) u112 112),Z1116,Z1116⟩,⟨Z1935,Z6146,Z1935,Z1935⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7040,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4062 u91 91),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1344,Z5339,Z1344,Z1344⟩,⟨(R u106 Z2169 106),Z6374,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3000 57),Z7197,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z710,(R Z4338 u91 91),Z710,Z710⟩,⟨(R u78 Z1545 78),Z5563,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2306,Z6574,Z2306,Z2306⟩,⟨Z3319,(R Z7368 u77 77),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3579,(R Z7695 u92 92),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z966 u87 87),Z4966,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1761,Z5978,Z1761,Z1761⟩,⟨(R Z2689 u56 56),Z6905,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z289,Z3786,Z289,Z289⟩,⟨Z1146,(R Z5206 u87 87),Z1146,Z1146⟩,⟨Z1969,Z6202,Z1969,Z1969⟩,⟨(R u120 (R Z2908 u119 119) 120),Z7077,(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨(R Z544 u91 91),Z4138,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1410,(R (R Z5402 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2189,Z6426,Z2189,Z2189⟩,⟨(R u64 Z3065 64),(R Z7242 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z730,Z4410,Z730,Z730⟩,⟨Z1566,Z5630,Z1566,Z1566⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6654,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3373,(R Z7440 u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3625,Z7738,(R u4 Z151 4)⟩,⟨(R u68 Z1002 68),Z5042,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),(R Z6038 u77 77),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2710 120),(R Z6926 u77 77),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3823,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u120 Z1224 120),(R Z5245 u87 87),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R u103 Z2026 103) u119 119),(R Z6270 u77 77),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u121 Z2932 121),(R Z7121 u92 92),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4198 u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1496 u77 77),(R Z5442 u91 91),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2223,Z6478,Z2223,Z2223⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7266,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z758,Z4508,Z758,Z758⟩,⟨(R (R Z1605 u87 87) u91 91),(R (R Z5687 u48 48) u112 112),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨Z2439,Z6733,Z2439,Z2439⟩,⟨Z3420,Z7491,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3689,Z7789,(R u68 Z167 68)⟩,⟨Z1076,(R Z5100 u91 91),Z1076,Z1076⟩,⟨Z1871,Z6090,Z1871,Z1871⟩,⟨(R u117 Z2747 117),Z6949,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3876,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1299,(R Z5302 u87 87),Z1299,Z1299⟩,⟨(R u57 Z2095 57),Z6322,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),(R Z7176 u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4258,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1528,(R Z5496 u91 91),Z1528,Z1528⟩,⟨Z2252,Z6533,Z2252,Z2252⟩,⟨(R Z3208 u128 128),(R Z7310 u77 77),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4664 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 Z1626 64),(R (R Z5820 u48 48) u112 112),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6796,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3473,Z7562,Z3473,Z3473⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33173 ok33173)
