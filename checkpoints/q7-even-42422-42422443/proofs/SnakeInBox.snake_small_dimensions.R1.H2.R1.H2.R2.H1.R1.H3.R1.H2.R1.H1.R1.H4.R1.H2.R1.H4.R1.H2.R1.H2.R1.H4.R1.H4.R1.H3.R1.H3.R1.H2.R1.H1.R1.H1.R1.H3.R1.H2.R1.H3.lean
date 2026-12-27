import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s23876 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 98967589650476) (lf 155659) (lf 155659)) (node (lf 11745452171) (lf 140754334122032) (lf 11745452171) (lf 11745452171)) (lf 936861435992506508) (lf 974899)) (node (node (lf 5436088337) (lf 119858981978166) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026295952) (lf 6789140486433576091660) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 122610110881943) (lf 14020088513050675347516)) (node (node (lf 1269899) (lf 8855464088253328293964) (lf 1269899) (lf 1269899)) (node (lf 833265998702641304) (lf 1153024869437767712) (lf 833265998702641304) (lf 833265998702641304)) (lf 107598678076771388835266596) (lf 3277083)) (node (node (lf 55528894308389) (lf 1022424877619511318) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111747289283) (lf 1153043562746331192) (lf 117111747289283) (lf 117111747289283)) (lf 1859755) (lf 3424599))) (node (node (node (lf 335897) (lf 116559775957036) (lf 335897) (lf 335897)) (node (lf 130304812916909) (lf 936852083230507068) (lf 130304812916909) (lf 130304812916909)) (lf 62127843418185) (lf 1728691)) (node (node (lf 1269907) (lf 1523770) (lf 1269907) (lf 1269907)) (node (lf 33538930286629) (lf 6789077437138304417806) (lf 33538930286629) (lf 33538930286629)) (lf 119311441764553) (lf 141304358887647)) (node (node (lf 1319053) (lf 126459138850916) (lf 1319053) (lf 1319053)) (node (lf 1548349) (lf 8560118002699601379364) (lf 1548349) (lf 1548349)) (lf 135805324288167) (lf 3457325)) (node (node (lf 30239724199971) (lf 1022413883174158368) (lf 30239724199971) (lf 30239724199971)) (node (lf 117661167575234) (lf 8560289153779092930622) (lf 117661167575234) (lf 117661167575234)) (lf 16980517101) (lf 3424613))) (node (node (node (lf 10403029131) (lf 139649654702126) (lf 10403029131) (lf 10403029131)) (node (lf 97318524510351) (lf 140750239850558) (lf 97318524510351) (lf 97318524510351)) (lf 14295916691) (lf 16443416757)) (node (node (lf 1252047977019793426) (lf 119860995244116) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 34638441930775) (lf 6789194535126662774806) (lf 34638441930775) (lf 34638441930775)) (lf 1126021967331803290) (lf 3227907)) (node (node (lf 12819062935) (lf 846753702403866636) (lf 12819062935) (lf 12819062935)) (node (lf 69823216705591) (lf 1153024869840420902) (lf 69823216705591) (lf 69823216705591)) (lf 7584161865) (lf 3309881)) (node (node (lf 1384489) (lf 1022418281489170468) (lf 1384489) (lf 1384489)) (lf 13490512069) (lf 7449927727) (lf 3457393))) (node (node (node (lf 13758734477) (lf 126455917625396) (lf 13758734477) (lf 13758734477)) (node (lf 8781505959783715618958) (lf 1022439175700070488) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16443416773) (lf 16577781943)) (node (node (lf 12416393367) (lf 1884262) (lf 12416393367) (lf 12416393367)) (node (lf 105015642742935) (lf 7674638252865355120666) (lf 105015642742935) (lf 105015642742935)) (lf 14967070935) (lf 3293453)) (node (node (lf 158331889188880) (lf 1022418280012775438) (lf 158331889188880) (lf 158331889188880)) (node (lf 1597507) (lf 8191291214212866113584) (lf 1597507) (lf 1597507)) (lf 893027) (lf 3211591)) (node (node (lf 12416524453) (lf 1022435873809694758) (lf 12416524453) (lf 12416524453)) (lf 13758980235) (lf 13577312604388730732592) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 116559775957036) (lf 548883) (lf 548883)) (node (lf 33538393350181) (lf 1022424879901212728) (lf 33538393350181) (lf 33538393350181)) (lf 1062963875027648652) (lf 2056437)) (node (node (lf 11879456911) (lf 8486421108292781178934) (lf 11879456911) (lf 11879456911)) (node (lf 3959857203) (lf 7231916387398939181068) (lf 3959857203) (lf 3959857203)) (lf 122609976631447) (lf 9445872513900345131196)) (node (node (lf 12550627467) (lf 119860995244116) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399003) (lf 7674737335355692335136) (lf 34638710399003) (lf 34638710399003)) (lf 128108474179749) (lf 3277089)) (node (node (lf 10773348927599102173218) (lf 1022439171270885398) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 125907840344261) (lf 8560172059089269456956) (lf 125907840344261) (lf 125907840344261)) (lf 9224444023323630321834) (lf 3277145))) (node (node (node (lf 1253521) (lf 138550008840236) (lf 1253521) (lf 1253521)) (node (lf 8707655931444491223180) (lf 1022439173821022268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 114912656949392) (lf 958565)) (node (node (lf 12013723795) (lf 9298077849736501100602) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 8560081961807954444302) (lf 101716973740197) (lf 101716973740197)) (lf 119311374647448) (lf 9445881521099734106302)) (node (node (lf 103364831690892) (lf 138553901154406) (lf 103364831690892) (lf 103364831690892)) (node (lf 68723570810925) (lf 8560172045895129923620) (lf 68723570810925) (lf 68723570810925)) (lf 9076870068535266394278) (lf 3178801)) (node (node (lf 10847144912192706764834) (lf 1022421579755667488) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 126458200121538) (lf 1153049061109858372) (lf 126458200121538) (lf 126458200121538)) (lf 15906676941) (lf 3424615))) (node (node (node (lf 7453250302387237781643) (lf 131953073193006) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155279) (lf 1022439174357893188) (lf 105015240155279) (lf 105015240155279)) (lf 14698569923) (lf 974935)) (node (node (lf 118209782161559) (lf 131955623329876) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 7231952421693516349462) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 8389353557) (lf 3416479)) (node (node (lf 14966841499) (lf 1022425976460066828) (lf 14966841499) (lf 14966841499)) (node (lf 1432213954964701230) (lf 1153049059096592422) (lf 1432213954964701230) (lf 1432213954964701230)) (lf 128108608659657) (lf 3473723)) (node (node (lf 7046766631) (lf 1022425978070679588) (lf 7046766631) (lf 7046766631)) (lf 14027399365) (lf 16175194343) (lf 3424627))) (node (node (node (lf 11745239183) (lf 8043699249423435006004) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688749) (lf 140752387334238) (lf 62125695688749) (lf 62125695688749)) (lf 52232775721031) (lf 1693418338862825528)) (node (node (lf 1777817) (lf 126459138850916) (lf 1777817) (lf 1777817)) (node (lf 9076653869361651925158) (lf 1153035864151556122) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 827491) (lf 3244303)) (node (node (lf 158331889188880) (lf 1022431474152505358) (lf 158331889188880) (lf 158331889188880)) (node (lf 14161584323) (lf 8560289146082511536176) (lf 14161584323) (lf 14161584323)) (lf 909355) (lf 3342663)) (node (node (lf 15637881001) (lf 1022420481317765168) (lf 15637881001) (lf 15637881001)) (lf 1679437) (lf 132506789224625) (lf 3441021)))) (node (node (node (node (lf 1335435) (lf 125355869110316) (lf 1335435) (lf 1335435)) (node (lf 59927477723173) (lf 1022435875017654328) (lf 59927477723173) (lf 59927477723173)) (lf 6375923727) (lf 2056439)) (node (node (lf 14026940557) (lf 119858981978166) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 7674674273965792755724) (lf 12550856883) (lf 12550856883)) (lf 135804116066455) (lf 2089087)) (node (node (lf 12550627467) (lf 125358687682646) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 1153049058693939232) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 9003074083391570215076) (lf 3227941)) (node (node (lf 125906229502117) (lf 1022413882771505178) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404162) (lf 8560226102284798001212) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 7584194637) (lf 3440987))) (node (node (node (lf 1646745) (lf 102266258800686) (lf 1646745) (lf 1646745)) (node (lf 1433647) (lf 140750105829436) (lf 1433647) (lf 1433647)) (lf 1080978823225868432) (lf 8389566549)) (node (node (lf 1745043) (lf 116561923440716) (lf 1745043) (lf 1745043)) (node (lf 12685090997) (lf 1153035863346249742) (lf 12685090997) (lf 12685090997)) (lf 1794139) (lf 141304359002353)) (node (node (lf 14966595739) (lf 1022395190134030348) (lf 14966595739) (lf 14966595739)) (node (lf 16980091067) (lf 1153040262869221412) (lf 16980091067) (lf 16980091067)) (lf 1908841) (lf 3375413)) (node (node (lf 127005338427555) (lf 1022431475360464928) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 1153049061244076102) (lf 5973286983) (lf 5973286983)) (lf 15906480301) (lf 3391851))) (node (node (node (lf 9887797121270329483274) (lf 7822257255745224917044) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 105015105904783) (lf 1022435875957178438) (lf 105015105904783) (lf 105015105904783)) (lf 5973385299) (lf 8523800631)) (node (node (lf 2214797335) (lf 126458199326806) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091735) (lf 1153022669743390742) (lf 105015777091735) (lf 105015777091735)) (lf 191323345469524) (lf 3227913)) (node (node (lf 14966841487) (lf 1044959917515800588) (lf 14966841487) (lf 14966841487)) (node (lf 12819325103) (lf 8560136023695180660784) (lf 12819325103) (lf 12819325103)) (lf 132506789388457) (lf 3547567)) (node (node (lf 3825606697) (lf 140752723410980) (lf 3825606697) (lf 3825606697)) (lf 15638077641) (lf 16040911023) (lf 3252619))) (node (node (node (lf 1140973581) (lf 125356405981236) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914660876304) (lf 6493893502061884063756) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 52232641372183) (lf 1007707)) (node (node (lf 1269787) (lf 138554572243056) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 1153011675298037792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1876195) (lf 3211543)) (node (node (lf 2617548835) (lf 140754333843470) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 7674692312553558081592) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1941731) (lf 3490127)) (node (node (lf 3959791659) (lf 1022431476434206768) (lf 3959791659) (lf 3959791659)) (lf 7315497029) (lf 8892402629997261095088) (lf 3408255)))) (node (node (node (node (lf 106663500726410) (lf 139649520484396) (lf 106663500726410) (lf 106663500726410)) (node (lf 103915728511147) (lf 855787289937690684) (lf 103915728511147) (lf 103915728511147)) (lf 5436448841) (lf 2056419)) (node (node (lf 7674638256168252850316) (lf 9298194941127789690934) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824083) (lf 1153024868095590412) (lf 12550824083) (lf 12550824083)) (lf 9076798001593970114710) (lf 14093884496544365527102)) (node (node (lf 10805797005) (lf 125358956118106) (lf 10805797005) (lf 10805797005)) (node (lf 9224227824150620029082) (lf 8560081973902582349860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 108203214782563847118798886) (lf 3211559)) (node (node (lf 1026919682631049378) (lf 1022435873004388378) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5839069255) (lf 1153049060572987452) (lf 5839069255) (lf 5839069255)) (lf 8389501005) (lf 3318163))) (node (node (node (lf 1006739467) (lf 119858445107246) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 1022431477373730878) (lf 34637770711055) (lf 34637770711055)) (lf 6107619411) (lf 16980549845)) (node (node (lf 1745077) (lf 126457528238156) (lf 1745077) (lf 1745077)) (node (lf 9002857885867424759972) (lf 8560009908611962896406) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 104576584825607806998102042) (lf 17249059056)) (node (node (lf 12819112079) (lf 1022407284762116108) (lf 12819112079) (lf 12819112079)) (node (lf 16980091053) (lf 6936804525309719674918) (lf 16980091053) (lf 16980091053)) (lf 7584161893) (lf 3424567)) (node (node (lf 1035923583082487970) (lf 140752723378208) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 7047028805) (lf 925807) (lf 3285391))) (node (node (node (lf 13758472331) (lf 117659824472116) (lf 13758472331) (lf 13758472331)) (node (lf 7010555477762724118670) (lf 1022439175163199568) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 14564368595) (lf 17114783975)) (node (node (lf 5972959257) (lf 125358956118106) (lf 5972959257) (lf 5972959257)) (node (lf 135802102669463) (lf 1153035863883120662) (lf 135802102669463) (lf 135802102669463)) (lf 69825364451415) (lf 3178765)) (node (node (lf 999903581619568782) (lf 1022405085873045518) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 140200551833775) (lf 7674728336952530599984) (lf 140200551833775) (lf 140200551833775)) (lf 1049465172316979368) (lf 3260741)) (node (node (lf 11879653543) (lf 1022421580158320678) (lf 11879653543) (lf 11879653543)) (lf 6107537483) (lf 13577312605488510992464) (lf 3449251))) (node (node (node (lf 2214731789) (lf 9298185932829023305780) (lf 2214731789) (lf 2214731789)) (node (lf 797232803100295312) (lf 1153006176397639692) (lf 797232803100295312) (lf 797232803100295312)) (lf 122610110882003) (lf 2056411)) (node (node (lf 1270064574753816586) (lf 119860458373196) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 11511025036863824265240) (lf 8560081971703559094304) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1876069) (lf 3326231)) (node (node (lf 12013854883) (lf 1022408384944848918) (lf 12013854883) (lf 12013854883)) (node (lf 11953940561512800755778) (lf 7969876246530466807864) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 1958115) (lf 3342673)) (node (node (lf 12550774955) (lf 1044959919931719728) (lf 12550774955) (lf 12550774955)) (lf 130306155323589) (lf 958547) (lf 95669054717996))))) (node (node (node (node (node (lf 286731) (lf 102266124582956) (lf 286731) (lf 286731)) (node (lf 12550758563) (lf 846777891659677752) (lf 12550758563) (lf 12550758563)) (lf 8707800064226900869260) (lf 811059)) (node (node (lf 5436219409) (lf 1490998) (lf 5436219409) (lf 5436219409)) (node (lf 1080961228892078224) (lf 7674584201973245181964) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 135804250415303) (lf 141304224719037)) (node (node (lf 1532059) (lf 8043744303011894837332) (lf 1532059) (lf 1532059)) (node (lf 101717040758936) (lf 7305793446681575456800) (lf 101717040758936) (lf 101717040758936)) (lf 130307766132933) (lf 3178785)) (node (node (lf 55528894341157) (lf 1022425977131155478) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 1153049060304551992) (lf 125907840311491) (lf 125907840311491)) (lf 2056395) (lf 3490135))) (node (node (node (lf 598041) (lf 9298113870836938735660) (lf 598041) (lf 598041)) (node (lf 103915460010125) (lf 1022431477239513148) (lf 103915460010125) (lf 103915460010125)) (lf 12396716465226405969936) (lf 9224480056518695862450)) (node (node (lf 1466515) (lf 126456320278586) (lf 1466515) (lf 1466515)) (node (lf 93091568025198314593337380) (lf 6493974567954688507918) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 119311441764505) (lf 141304358756543)) (node (node (lf 1548449) (lf 131956697071716) (lf 1548449) (lf 1548449)) (node (lf 33539064504365) (lf 1153022670682914852) (lf 33539064504365) (lf 33539064504365)) (lf 128108608413863) (lf 3408175)) (node (node (lf 56628540203047) (lf 1022418281220735008) (lf 56628540203047) (lf 56628540203047)) (node (lf 126457260597442) (lf 8560181070686570725444) (lf 126457260597442) (lf 126457260597442)) (lf 16175177933) (lf 3457381))) (node (node (node (lf 10403045515) (lf 112161863598126) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155303) (lf 1022425980218163268) (lf 105015240155303) (lf 105015240155303)) (lf 14698602707) (lf 2023543)) (node (node (lf 10256777044238889312274) (lf 1736788) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 31339772698647) (lf 7674638250666331865110) (lf 31339772698647) (lf 31339772698647)) (lf 1126020317460381850) (lf 3260675)) (node (node (lf 14966546583) (lf 1022420478901846028) (lf 14966546583) (lf 14966546583)) (node (lf 69823216705583) (lf 8191210143922015158310) (lf 69823216705583) (lf 69823216705583)) (lf 7584161833) (lf 3359035)) (node (node (lf 2751782949) (lf 846766896543399972) (lf 2751782949) (lf 2751782949)) (lf 14027399367) (lf 1040495) (lf 3482023))) (node (node (node (lf 918828891648401546) (lf 131953475846196) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8781505959233624260750) (lf 1044959922616074328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1098997070630109380) (lf 16577650871)) (node (node (lf 14563877015) (lf 1966192) (lf 14563877015) (lf 14563877015)) (node (lf 135802505322647) (lf 1153018271965249562) (lf 135802505322647) (lf 135802505322647)) (lf 17114587355) (lf 3326221)) (node (node (lf 19327623192) (lf 846754801915494414) (lf 19327623192) (lf 19327623192)) (node (lf 4765294659) (lf 8560226095687728234544) (lf 4765294659) (lf 4765294659)) (lf 1007725) (lf 3227975)) (node (node (lf 15637749925) (lf 1044959919260631078) (lf 15637749925) (lf 15637749925)) (lf 14698504387) (lf 132507191877809) (lf 3375485)))) (node (node (node (node (lf 548899) (lf 117659287601196) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 1022425979412856888) (lf 26941055082509) (lf 26941055082509)) (lf 6376005703) (lf 2007267)) (node (node (lf 14026940559) (lf 8486457137089800208438) (lf 14026940559) (lf 14026940559)) (node (lf 3959873587) (lf 7674638245168773726220) (lf 3959873587) (lf 3959873587)) (lf 118211661586583) (lf 1153060609606975676)) (node (node (lf 14698373275) (lf 125358553464916) (lf 14698373275) (lf 14698373275)) (node (lf 34638576050203) (lf 8560181050895361425440) (lf 34638576050203) (lf 34638576050203)) (lf 9003074085041039229124) (lf 3293473)) (node (node (lf 99517413499043) (lf 1044959918186889238) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377247941) (lf 1153029269363392572) (lf 125908377247941) (lf 125908377247941)) (lf 1941613) (lf 3342681))) (node (node (node (lf 1384593) (lf 8855473077860397006892) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488486540) (lf 1044938474623098940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1080978823225868432) (lf 958549)) (node (node (lf 14161207443) (lf 8412670162993851039802) (lf 14161207443) (lf 14161207443)) (node (lf 12416622771) (lf 1153018271159943182) (lf 12416622771) (lf 12416622771)) (lf 977398781112287384) (lf 9445881521099733975230)) (node (node (lf 10805797015) (lf 138554572243056) (lf 10805797015) (lf 10805797015)) (node (lf 12685107381) (lf 1153030367264423972) (lf 12685107381) (lf 12685107381)) (lf 8781695141208057757862) (lf 3244337)) (node (node (lf 10847144912193109426215) (lf 1022424878290599968) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1646665) (lf 8560226107782356140102) (lf 1646665) (lf 1646665)) (lf 15906676909) (lf 3457383))) (node (node (node (lf 1155085) (lf 138550143057966) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 1044959921273897028) (lf 131404458762415) (lf 131404458762415)) (lf 14698569875) (lf 974903)) (node (node (lf 14429905047) (lf 139652204838996) (lf 14429905047) (lf 14429905047)) (node (lf 105015777091763) (lf 7305739397988488773654) (lf 105015777091763) (lf 105015777091763)) (lf 8389353549) (lf 3383707)) (node (node (lf 12819030159) (lf 1022431474018287628) (lf 12819030159) (lf 12819030159)) (node (lf 105015911309487) (lf 8560118009296671146032) (lf 105015911309487) (lf 105015911309487)) (lf 128108608659625) (lf 3522875)) (node (node (lf 3288670245) (lf 1022431475628900388) (lf 3288670245) (lf 3288670245)) (lf 14564270277) (lf 17114734831) (lf 3473779))) (node (node (node (lf 11745222795) (lf 112162266251316) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688745) (lf 140752723886174) (lf 62125695688745) (lf 62125695688745)) (lf 52232775720983) (lf 1693418338862694456)) (node (node (lf 12416458905) (lf 131956697071716) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651925142) (lf 1153049058291286042) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 843875) (lf 3260687)) (node (node (lf 1319065) (lf 1022435872199081998) (lf 1319065) (lf 1319065)) (node (lf 13624729795) (lf 1153043562209460272) (lf 13624729795) (lf 13624729795)) (lf 811051) (lf 3408207)) (node (node (lf 8560118009301034123428) (lf 1022421580829409328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5436448837) (lf 141303419117745) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 126455380754476) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 1044959920468590648) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12322920488879407054918) (lf 2023651)) (node (node (lf 11879587985) (lf 126456051843126) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 8560117989505461846028) (lf 12282388643) (lf 12282388643)) (lf 9076798002144061571270) (lf 14093884496544902529118)) (node (node (lf 14698111115) (lf 126458199326806) (lf 14698111115) (lf 14698111115)) (node (lf 105016045559987) (lf 1153012775078117412) (lf 105016045559987) (lf 105016045559987)) (lf 1892455) (lf 3309861)) (node (node (lf 810742502202319010) (lf 1022418280818081818) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1026937276964839618) (lf 1153035866433257532) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7584194605) (lf 3539291))) (node (node (node (lf 1646761) (lf 112161863598126) (lf 1646761) (lf 1646761)) (node (lf 34637904994343) (lf 140754334220348) (lf 34637904994343) (lf 34637904994343)) (lf 1728595) (lf 8389566517)) (node (node (lf 14295670931) (lf 119860458373196) (lf 14295670931) (lf 14295670931)) (node (lf 12416622757) (lf 1153043559927758862) (lf 12416622757) (lf 12416622757)) (lf 6376087579) (lf 141304291885296)) (node (node (lf 10805764239) (lf 1022399588180606988) (lf 10805764239) (lf 10805764239)) (node (lf 12685058221) (lf 6789194543922755797030) (lf 12685058221) (lf 12685058221)) (lf 62129454243941) (lf 3424565)) (node (node (lf 127005875298467) (lf 1022435873407041568) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047028807) (lf 1153043564356943952) (lf 7047028807) (lf 7047028807)) (lf 1957999) (lf 3441003))) (node (node (node (lf 1207006484530044938) (lf 102266661453876) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 105015105872015) (lf 1022439174492110918) (lf 105015105872015) (lf 105015105872015)) (lf 48933972369477) (lf 7986798679)) (node (node (lf 3825410071) (lf 131955757547606) (lf 3825410071) (lf 3825410071)) (node (lf 135802505339063) (lf 7010609507207108591638) (lf 135802505339063) (lf 135802505339063)) (lf 191323345420364) (lf 3260681)) (node (node (lf 855771900466610318) (lf 140752723214348) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 140200551866543) (lf 1153024870511509552) (lf 140200551866543) (lf 140200551866543)) (lf 1080992019110461640) (lf 3178821)) (node (node (lf 7046832169) (lf 140754334023716) (lf 7046832169) (lf 7046832169)) (lf 15638143177) (lf 17114718383) (lf 3375481))) (node (node (node (lf 2214731791) (lf 138550545711156) (lf 2214731791) (lf 2214731791)) (node (lf 132503030849709) (lf 7674485122781442850828) (lf 132503030849709) (lf 132503030849709)) (lf 65427317907479) (lf 1007675)) (node (node (lf 50031738707987) (lf 139654083887216) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 6789194540624220913696) (lf 1515577) (lf 1515577)) (lf 1892579) (lf 3227927)) (node (node (lf 11208532131) (lf 1022401787874983958) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8560136028093227171896) (lf 1613893) (lf 1613893)) (lf 2056429) (lf 3211601)) (node (node (lf 3959808043) (lf 972874283179769904) (lf 3959808043) (lf 3959808043)) (lf 5167947789) (lf 9445818464107209818288) (lf 3441023)))) (node (node (node (node (lf 204817) (lf 112161729380396) (lf 204817) (lf 204817)) (node (lf 103915728511141) (lf 882808887701962812) (lf 103915728511141) (lf 103915728511141)) (lf 7583965261) (lf 2056371)) (node (node (lf 1204243) (lf 112162668904506) (lf 1204243) (lf 1204243)) (node (lf 6863008549520194945170) (lf 1153029266142167052) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1777753) (lf 115457101795695841518534718)) (node (node (lf 12684894363) (lf 138553095848026) (lf 12684894363) (lf 12684894363)) (node (lf 9224227824150619963546) (lf 1153018272636338212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 108203214782563297027211302) (lf 3227943)) (node (node (lf 1026919682631073957) (lf 1044959918455324698) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 6912925767) (lf 8560226103384309628990) (lf 6912925767) (lf 6912925767)) (lf 8389500973) (lf 3514795))) (node (node (node (lf 1812045835) (lf 1425454) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 972881979761164350) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14430150867) (lf 16980549813)) (node (node (lf 116560313385106) (lf 131955086458956) (lf 116560313385106) (lf 116560313385106)) (node (lf 1499191) (lf 6789140491931134230550) (lf 1499191) (lf 1499191)) (lf 122610245066907) (lf 17249042672)) (node (node (lf 14966595727) (lf 1022408384273760268) (lf 14966595727) (lf 14966595727)) (node (lf 1135011022429913260) (lf 8560118003799113007142) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 62129454227497) (lf 3473719)) (node (node (lf 1035927981128999074) (lf 140754333990944) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 5973352521) (lf 7584210991) (lf 3375473))) (node (node (node (lf 112711552835723) (lf 119858847760436) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715651750) (lf 1044959922079203408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14295916741) (lf 17114783959)) (node (node (lf 5973155865) (lf 126458467762266) (lf 5973155865) (lf 5973155865)) (node (lf 105015642841255) (lf 1153049058022850582) (lf 105015642841255) (lf 105015642841255)) (lf 8523604059) (lf 3195149)) (node (node (lf 999903581619536014) (lf 1022407284896333838) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 17114325175) (lf 1153029268558086192) (lf 17114325175) (lf 17114325175)) (lf 1080992019110232232) (lf 3293509)) (node (node (lf 12416524455) (lf 1022424878693253158) (lf 12416524455) (lf 12416524455)) (lf 745547) (lf 13577312605488510992432) (lf 3473785))) (node (node (node (lf 3288473613) (lf 102266795671606) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328744) (lf 6493974566855176880140) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 119311441748119) (lf 2056379)) (node (node (lf 1270064576834265106) (lf 125358016593996) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 833265998702641304) (lf 1153018272367902752) (lf 833265998702641304) (lf 833265998702641304)) (lf 57731139018789) (lf 3162395)) (node (node (lf 12013887651) (lf 1022413882503069718) (lf 12013887651) (lf 12013887651)) (node (lf 11953940565910847266882) (lf 8560172056890246201400) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 1958091) (lf 3375445)) (node (node (lf 11611234443) (lf 140749300326448) (lf 11611234443) (lf 11611234443)) (lf 114912724033677) (lf 958515) (lf 6715425585324827770924))))) (node (node (node (node (node (lf 548875) (lf 7822257251347178405932) (lf 548875) (lf 548875)) (node (lf 12550758539) (lf 855785090914435128) (lf 12550758539) (lf 12550758539)) (lf 1062963875027697804) (lf 111830139851395718072385586)) (node (node (lf 9731956877) (lf 131953610063926) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 8560027917512914272268) (lf 1466419) (lf 1466419)) (lf 119311441649815) (lf 141304224653501)) (node (node (lf 1794203) (lf 8412679184486756958292) (lf 1794203) (lf 1794203)) (node (lf 101716906541208) (lf 7674728328156437577760) (lf 101716906541208) (lf 101716906541208)) (lf 130307766132901) (lf 3211553)) (node (node (lf 10773132750418941878306) (lf 1022431474689376278) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 125908377182403) (lf 1153025970828460092) (lf 125908377182403) (lf 125908377182403)) (lf 2056363) (lf 3178841))) (node (node (node (lf 598057) (lf 119858310889516) (lf 598057) (lf 598057)) (node (lf 6936768500368374268044) (lf 972880880249536572) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 132505178579089) (lf 2007157)) (node (node (lf 1728659) (lf 138550948364346) (lf 1728659) (lf 1728659)) (node (lf 11363716799950966136882) (lf 7674566188674247294990) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 119311374647496) (lf 140204310257855)) (node (node (lf 12684894349) (lf 138553766936676) (lf 12684894349) (lf 12684894349)) (node (lf 68723570860085) (lf 7674692301558441803812) (lf 68723570860085) (lf 68723570860085)) (lf 131407143297191) (lf 3440943)) (node (node (lf 10846928735012546469922) (lf 846764697520144416) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1035945575462789314) (lf 8560226106682844512324) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16175177901) (lf 3359079))) (node (node (node (lf 11476787339) (lf 116559910174766) (lf 11476787339) (lf 11476787339)) (node (lf 97318524477583) (lf 1022431477776384068) (lf 97318524477583) (lf 97318524477583)) (lf 14430134467) (lf 1040503)) (node (node (lf 1252047979033067543) (lf 125358553464916) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 34638307680279) (lf 1153018271696814102) (lf 34638307680279) (lf 34638307680279)) (lf 9224371956382669815962) (lf 3293443)) (node (node (lf 12819062927) (lf 1022421578413490188) (lf 12819062927) (lf 12819062927)) (node (lf 69823216672815) (lf 8560226090190170095654) (lf 69823216672815) (lf 69823216672815)) (lf 108807456308923179341512744) (lf 3391803)) (node (node (lf 3288670247) (lf 1022420480512458788) (lf 3288670247) (lf 3288670247)) (lf 14564270279) (lf 8523735087) (lf 3359091))) (node (node (node (lf 1171471) (lf 138550545711156) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 140751984681048) (lf 1450033) (lf 1450033)) (lf 1761367) (lf 7047159865)) (node (node (lf 1319065) (lf 2064508) (lf 1319065) (lf 1319065)) (node (lf 135801968320663) (lf 1153022670011826202) (lf 135801968320663) (lf 135801968320663)) (lf 17114587351) (lf 3162383)) (node (node (lf 19327623184) (lf 1022424877082640398) (lf 19327623184) (lf 19327623184)) (node (lf 13356277955) (lf 1153035865627951152) (lf 13356277955) (lf 13356277955)) (lf 892971) (lf 3260743)) (node (node (lf 12416589993) (lf 1022418282294476848) (lf 12416589993) (lf 12416589993)) (lf 14698504331) (lf 132507057660081) (lf 3391869)))) (node (node (node (node (lf 1161964990027153418) (lf 119858310889516) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 33538393350157) (lf 1022431476971077688) (lf 33538393350157) (lf 33538393350157)) (lf 5436399631) (lf 2007251)) (node (node (lf 10805715085) (lf 117659958689846) (lf 10805715085) (lf 10805715085)) (node (lf 12282405043) (lf 1153018271025725452) (lf 12282405043) (lf 12282405043)) (lf 122609976533143) (lf 1153060609606910140)) (node (node (lf 12550627475) (lf 126458065109076) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 8560226086891635212320) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 9003074085041039229092) (lf 3178789)) (node (node (lf 125905692565667) (lf 140754333909014) (lf 125905692565667) (lf 125905692565667)) (node (lf 954875284611965122) (lf 8560181066288524214332) (lf 954875284611965122) (lf 954875284611965122)) (lf 7584194661) (lf 3359067))) (node (node (node (lf 1646737) (lf 98967723868206) (lf 1646737) (lf 1646737)) (node (lf 8707709974640019669132) (lf 1044959920737026108) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 131955422757008) (lf 958517)) (node (node (lf 14295441555) (lf 119859250413626) (lf 14295441555) (lf 14295441555)) (node (lf 12685058227) (lf 1153024868229808142) (lf 12685058227) (lf 12685058227)) (lf 119311374549144) (lf 9445881521099197104318)) (node (node (lf 10805797007) (lf 9298194966416557129828) (lf 10805797007) (lf 10805797007)) (node (lf 139100906021045) (lf 8560226089090658467876) (lf 139100906021045) (lf 139100906021045)) (lf 9076843046387410583718) (lf 3260721)) (node (node (lf 10847144912193109418018) (lf 1022425977802244128) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4899528773) (lf 1153035867104346182) (lf 4899528773) (lf 4899528773)) (lf 16980484301) (lf 3211625))) (node (node (node (lf 1206988890464952330) (lf 100067638165556) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 131403519221903) (lf 140752723673156) (lf 131403519221903) (lf 131403519221903)) (lf 8043744303020015894674) (lf 8523800679)) (node (node (lf 963870386017198226) (lf 1753174) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101717107957927) (lf 7674674279463350894614) (lf 101717107957927) (lf 101717107957927)) (lf 8389304397) (lf 3178761)) (node (node (lf 14966513807) (lf 1022435872064864268) (lf 14966513807) (lf 14966513807)) (node (lf 12819325111) (lf 1153022671488221232) (lf 12819325111) (lf 12819325111)) (lf 132506789404841) (lf 3162431)) (node (node (lf 3825541157) (lf 1022435873675477028) (lf 3825541157) (lf 3825541157)) (lf 15638012101) (lf 16175194287) (lf 3506547))) (node (node (node (lf 95667176464522) (lf 8412634130898297126964) (lf 95667176464522) (lf 95667176464522)) (node (lf 11215841098488869093392) (lf 140753059471464) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 48934106488855) (lf 1024123)) (node (node (lf 14563942553) (lf 138553766936676) (lf 14563942553) (lf 14563942553)) (node (lf 9076626847213796245654) (lf 7674584212968361459744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 811075) (lf 3293455)) (node (node (lf 1319057) (lf 1044959917650018318) (lf 1319057) (lf 1319057)) (node (lf 14161600707) (lf 1153049059767681072) (lf 14161600707) (lf 14161600707)) (lf 109412288176133264657432618) (lf 3440975)) (node (node (lf 1400875) (lf 1022424879364341808) (lf 1400875) (lf 1400875)) (lf 44535388872717) (lf 9445818464107210014928) (lf 3359103)))) (node (node (node (node (lf 1597587) (lf 131952938975276) (lf 1597587) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 140752723574840) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 12322920488879004368910) (lf 2023635)) (node (node (lf 14027071633) (lf 139650191573046) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 7674692288364302270476) (lf 12282388627) (lf 12282388627)) (lf 9076798002144061571222) (lf 14093884496544902529086)) (node (node (lf 14698373275) (lf 139652339056726) (lf 14698373275) (lf 14698373275)) (node (lf 105015911276699) (lf 6789194542823244169252) (lf 105015911276699) (lf 105015911276699)) (lf 57731273252903) (lf 3326245)) (node (node (lf 1026915284316102818) (lf 846761398985261082) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1026937276964864197) (lf 1153040264479834172) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 8389501029) (lf 3195229))) (node (node (node (lf 109962438312080) (lf 116559910174766) (lf 109962438312080) (lf 109962438312080)) (node (lf 26941189316623) (lf 1022424880303865918) (lf 26941189316623) (lf 26941189316623)) (lf 5839167571) (lf 7852564533)) (node (node (lf 1482905) (lf 1671244) (lf 1482905) (lf 1482905)) (node (lf 16443187381) (lf 6493974572352735019030) (lf 16443187381) (lf 16443187381)) (lf 6107586587) (lf 17249059068)) (node (node (lf 12819112087) (lf 1022401787203895308) (lf 12819112087) (lf 12819112087)) (node (lf 139100905971885) (lf 8560081975002093977638) (lf 139100905971885) (lf 139100905971885)) (lf 7047274597) (lf 3522869)) (node (node (lf 127005875364007) (lf 1022439171941974048) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416069) (lf 1153049061915164752) (lf 5436416069) (lf 5436416069)) (lf 7584211047) (lf 3457387))) (node (node (node (lf 1207006484530069517) (lf 112162266251316) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 131403384938639) (lf 1044959921408114758) (lf 131403384938639) (lf 131403384938639)) (lf 5973385285) (lf 7986798647)) (node (node (lf 5972893719) (lf 138552827412566) (lf 5972893719) (lf 5972893719)) (node (lf 101717107859607) (lf 1153024868766679062) (lf 101717107859607) (lf 101717107859607)) (lf 1826911) (lf 3293449)) (node (node (lf 999887088542466190) (lf 140754333827084) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 17114325179) (lf 8560145030894435418160) (lf 17114325179) (lf 17114325179)) (lf 1080992019110461608) (lf 3195205)) (node (node (lf 7046897705) (lf 1022418281623388198) (lf 7046897705) (lf 7046897705)) (lf 1663051) (lf 1974385) (lf 3408249))) (node (node (node (lf 3288473615) (lf 139650057355316) (lf 3288473615) (lf 3288473615)) (node (lf 132503030849705) (lf 1152999579327774732) (lf 132503030849705) (lf 132503030849705)) (lf 103367511432038939215151174) (lf 2072827)) (node (node (lf 50031738707979) (lf 7896161338824648720460) (lf 50031738707979) (lf 50031738707979)) (node (lf 3825655861) (lf 7231916398394055458848) (lf 3825655861) (lf 3825655861)) (lf 1859779) (lf 3277079)) (node (node (lf 12013838499) (lf 1022405086409916438) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 1153024871048380472) (lf 55531042086981) (lf 55531042086981)) (lf 1941707) (lf 3244369)) (node (node (lf 11745468587) (lf 1022435874480783408) (lf 11745468587) (lf 11745468587)) (lf 7315496973) (lf 974965) (lf 3473791)))) (node (node (node (node (lf 335889) (lf 8855355984270085161004) (lf 335889) (lf 335889)) (node (lf 97318390243469) (lf 1022424880169648188) (lf 97318390243469) (lf 97318390243469)) (lf 5436448785) (lf 1859795)) (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 1153035863212032012) (lf 1482805) (lf 1482805)) (lf 5973401685) (lf 141304358953183)) (node (node (lf 1269901) (lf 139652607492186) (lf 1269901) (lf 1269901)) (node (lf 9224218816401005428890) (lf 7231952429390097743908) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 131407277777095) (lf 3260711)) (node (node (lf 1368103) (lf 1022407286104293408) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858498) (lf 8191327250706466537534) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7315497005) (lf 3375461))) (node (node (node (lf 1812062219) (lf 125356003328046) (lf 1812062219) (lf 1812062219)) (node (lf 97318524510375) (lf 1022435875420307518) (lf 97318524510375) (lf 97318524510375)) (lf 14698586323) (lf 16443547861)) (node (node (lf 1237015) (lf 138552156323916) (lf 1237015) (lf 1237015)) (node (lf 31339772796951) (lf 1153011674626949142) (lf 31339772796951) (lf 31339772796951)) (lf 1126021967331868874) (lf 3162371)) (node (node (lf 14966841505) (lf 1022413881831981068) (lf 14966841505) (lf 14966841505)) (node (lf 1564735) (lf 7010609516003201613862) (lf 1564735) (lf 1564735)) (lf 7047258185) (lf 3178809)) (node (node (lf 1035927981531660455) (lf 1022408385884373028) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 7047094345) (lf 8523735143) (lf 3408241))) (node (node (node (lf 11611021453) (lf 1474612) (lf 11611021453) (lf 11611021453)) (node (lf 8781442908838841073806) (lf 140752723771472) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14564368581) (lf 17114783927)) (node (node (lf 1253527) (lf 139652607492186) (lf 1253527) (lf 1253527)) (node (lf 105015642841239) (lf 7674566195271317061658) (lf 105015642841239) (lf 105015642841239)) (lf 8523604055) (lf 3244301)) (node (node (lf 1318945) (lf 1022408384407977998) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 8560181059691454447664) (lf 17114325167) (lf 17114325167)) (lf 1080992018976014504) (lf 3342661)) (node (node (lf 15637749927) (lf 1022425978204897318) (lf 15637749927) (lf 15637749927)) (lf 13758980291) (lf 13577312605488510795824) (lf 3506553))) (node (node (node (lf 5435957261) (lf 112162400469046) (lf 5435957261) (lf 5435957261)) (node (lf 8855234388183685070992) (lf 7674566187574735667212) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 122610110881991) (lf 2072701)) (node (node (lf 1270064576834265098) (lf 126457528238156) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 101717040857256) (lf 7674674284960909033504) (lf 101717040857256) (lf 101717040857256)) (lf 107598678076773038304280644) (lf 3195163)) (node (node (lf 1351717) (lf 1022418280549646358) (lf 1351717) (lf 1351717)) (node (lf 11953940565911115702338) (lf 8560226100085774745656) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 1958059) (lf 3359063)) (node (node (lf 11745452195) (lf 140752723509296) (lf 11745452195) (lf 11745452195)) (lf 130306155323533) (lf 974947) (lf 98967589650476))))) (node (node (node (node (node (lf 286739) (lf 112161729380396) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 1022421581366280248) (lf 1417261) (lf 1417261)) (lf 1062962225558880396) (lf 2023669)) (node (node (lf 10805715087) (lf 138550679928886) (lf 10805715087) (lf 10805715087)) (node (lf 3691421747) (lf 1153011673955860492) (lf 3691421747) (lf 3691421747)) (lf 135804250415255) (lf 1153060609606975724)) (node (node (lf 12550627475) (lf 8486466160781729382484) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 8560172043696106668064) (lf 1531963) (lf 1531963)) (lf 134705812644005) (lf 3244321)) (node (node (lf 10773348923201055662114) (lf 1022435872735952918) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 117111747322053) (lf 7674728343549600366652) (lf 117111747322053) (lf 117111747322053)) (lf 1663147) (lf 3227993))) (node (node (node (lf 1188989886728962064) (lf 8486484153190006341676) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 8707709976289488486564) (lf 999902478013808700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 131955422757064) (lf 1024117)) (node (node (lf 10403111059) (lf 112162668904506) (lf 10403111059) (lf 10403111059)) (node (lf 11363716799950764785700) (lf 7674638246268285353998) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 977398781112287384) (lf 9445881521099734106334)) (node (node (lf 1548429) (lf 131956831289446) (lf 1548429) (lf 1548429)) (node (lf 68723570860077) (lf 1153024869706203172) (lf 68723570860077) (lf 68723570860077)) (lf 9076870068535266394310) (lf 3457327)) (node (node (lf 10847144907794660253730) (lf 1022420480244023328) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 126458200129735) (lf 1153035866970128452) (lf 126458200129735) (lf 126458200129735)) (lf 16980484325) (lf 3408231))) (node (node (node (lf 13624270987) (lf 119858445107246) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221927) (lf 1022435875822960708) (lf 131403519221927) (lf 131403519221927)) (lf 14430134419) (lf 974951)) (node (node (lf 12282175639) (lf 126458065109076) (lf 12282175639) (lf 12282175639)) (node (lf 34638307581975) (lf 6936804516513626652694) (lf 34638307581975) (lf 34638307581975)) (lf 6107603021) (lf 3326211)) (node (node (lf 14966546575) (lf 1022424876948422668) (lf 14966546575) (lf 14966546575)) (node (lf 1432213954964701238) (lf 1153035864956862502) (lf 1432213954964701238) (lf 1432213954964701238)) (lf 132506789404901) (lf 3440955)) (node (node (lf 3825541159) (lf 1022424878559035428) (lf 3825541159) (lf 3825541159)) (lf 15638012103) (lf 909359) (lf 3391859))) (node (node (node (lf 1215997189231337482) (lf 7822338320538517733428) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 26941189365801) (lf 140752723837016) (lf 26941189365801) (lf 26941189365801)) (lf 48934106587207) (lf 1693418338862825560)) (node (node (lf 1515673) (lf 2080894) (lf 1515673) (lf 1515673)) (node (lf 7010591510958326464662) (lf 1153024869035114522) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 139652943790294) (lf 3211535)) (node (node (lf 158331889188880) (lf 1022425976594284558) (lf 158331889188880) (lf 158331889188880)) (node (lf 13624713411) (lf 1153040263674527792) (lf 13624713411) (lf 13624713411)) (lf 909411) (lf 3293511)) (node (node (lf 15637815465) (lf 846773493613166640) (lf 15637815465) (lf 15637815465)) (lf 981896882577490058) (lf 141303419314385) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 1409068) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 972878681226281016) (lf 33538124849165) (lf 33538124849165)) (lf 6376005647) (lf 2007219)) (node (node (lf 11879456909) (lf 8486466144289054965814) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 7231952416195958210572) (lf 12550840499) (lf 12550840499)) (lf 135804653068439) (lf 1139548161054703804)) (node (node (lf 14698111123) (lf 138552693194836) (lf 14698111123) (lf 14698111123)) (node (lf 94905178115550791936065562) (lf 1153035864554209312) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 9003056068993060733092) (lf 3195173)) (node (node (lf 125906229436579) (lf 1022405086678351898) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878649893058) (lf 1153030368875036732) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 8389533805) (lf 3391835))) (node (node (node (lf 1384601) (lf 100067235512366) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488437388) (lf 140750105632828) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 131955422724240) (lf 8389566565)) (node (node (lf 1482899) (lf 131953878499386) (lf 1482899) (lf 1482899)) (node (lf 12148170917) (lf 1153030365788028942) (lf 12148170917) (lf 12148170917)) (lf 119311240331416) (lf 9408965512754617893054)) (node (node (lf 12819112091) (lf 138001326563388) (lf 12819112091) (lf 12819112091)) (node (lf 12685107373) (lf 1153035864822644772) (lf 12685107373) (lf 12685107373)) (lf 9076870067985174806694) (lf 3309873)) (node (node (lf 100617059377319) (lf 936836690067718176) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436416071) (lf 1153043563685855302) (lf 5436416071) (lf 5436416071)) (lf 16980484269) (lf 3359083))) (node (node (node (lf 1207006482650996746) (lf 102266661453876) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 96218744414351) (lf 1022431477910601798) (lf 96218744414351) (lf 96218744414351)) (lf 1744981) (lf 8523800663)) (node (node (lf 1253401) (lf 125358687682646) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 8560117995003019984918) (lf 101717107957911) (lf 101717107957911)) (lf 191321063718988) (lf 3211529)) (node (node (lf 14966841495) (lf 1022439170599796748) (lf 14966841495) (lf 14966841495)) (node (lf 140200551866551) (lf 7674692308155511570480) (lf 140200551866551) (lf 140200551866551)) (lf 132506789388489) (lf 3350935)) (node (node (lf 7046766629) (lf 1044959919126413348) (lf 7046766629) (lf 7046766629)) (lf 14564335817) (lf 17114718439) (lf 3539315))) (node (node (node (lf 1187857) (lf 119858847760436) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795094032) (lf 5903597691702104670220) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 52232641470487) (lf 1040507)) (node (node (lf 14564139161) (lf 138553901154406) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651826838) (lf 8560027928508030550048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 811043) (lf 3162391)) (node (node (lf 1335331) (lf 140752723230734) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 7010609525898806263864) (lf 14161633475) (lf 14161633475)) (lf 1958125) (lf 3457359)) (node (node (lf 3154485291) (lf 1022425978875985968) (lf 3154485291) (lf 3154485291)) (lf 5436448781) (lf 9445818464107210014896) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 138550008840236) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 140754334187576) (lf 97318390292645) (lf 97318390292645)) (lf 1712209) (lf 2023603)) (node (node (lf 14027202705) (lf 8486529194683838267446) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 8560136003903971360780) (lf 12550824099) (lf 12550824099)) (lf 9076770979996205891734) (lf 14093884496544902398014)) (node (node (lf 1319067) (lf 8486529212276024311894) (lf 1319067) (lf 1319067)) (node (lf 9224227824150620029098) (lf 7674638258362913259556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 108203214782563847118798918) (lf 3162407)) (node (node (lf 1026919682362613922) (lf 1022424877887946778) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1630279) (lf 1153043563014766652) (lf 1630279) (lf 1630279)) (lf 7315693613) (lf 3244381))) (node (node (node (lf 1138699) (lf 117659421818926) (lf 1138699) (lf 1138699)) (node (lf 34637904994319) (lf 1022425979815510078) (lf 34637904994319) (lf 34637904994319)) (lf 6107603027) (lf 16980549861)) (node (node (lf 1745049) (lf 125358016593996) (lf 1745049) (lf 1745049)) (node (lf 12685058213) (lf 7674566193072293806102) (lf 12685058213) (lf 12685058213)) (lf 52232909905947) (lf 141304291885296)) (node (node (lf 14966595735) (lf 1022405085738827788) (lf 14966595735) (lf 14966595735)) (node (lf 16980091061) (lf 1153018272770555942) (lf 16980091061) (lf 16980091061)) (lf 7584161895) (lf 3408183)) (node (node (lf 819750800968704162) (lf 1044959918857977888) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 5973286981) (lf 1153049062854688862) (lf 5973286981) (lf 5973286981)) (lf 8523751535) (lf 3506539))) (node (node (node (lf 11610988683) (lf 116560312827956) (lf 11610988683) (lf 11610988683)) (node (lf 131404458745999) (lf 1022435876628267088) (lf 131404458745999) (lf 131404458745999)) (lf 12544308436063486623812) (lf 7986667575)) (node (node (lf 3825475609) (lf 1785946) (lf 3825475609) (lf 3825475609)) (node (lf 135802102669479) (lf 8560226081394077073430) (lf 135802102669479) (lf 135802102669479)) (lf 6376087639) (lf 3326217)) (node (node (lf 999903581619568790) (lf 1022399588314824718) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 12819292335) (lf 1153025970023153712) (lf 12819292335) (lf 12819292335)) (lf 8855486620552901755048) (lf 3227973)) (node (node (lf 11342766245) (lf 846767996055027750) (lf 11342766245) (lf 11342766245)) (lf 630859) (lf 62129454063665) (lf 3424633))) (node (node (node (lf 5435957263) (lf 8486529193584326639668) (lf 5435957263) (lf 5435957263)) (node (lf 132503030849681) (lf 6789077436038792790028) (lf 132503030849681) (lf 132503030849681)) (lf 103367511432038939215151126) (lf 2089211)) (node (node (lf 1270046982567772170) (lf 116561923440716) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 3825639449) (lf 7674638256163890004000) (lf 3825639449) (lf 3825639449)) (lf 1859747) (lf 3293463)) (node (node (lf 11476983971) (lf 1022407285433204758) (lf 11476983971) (lf 11476983971)) (node (lf 11953868503918762827842) (lf 7674728341350577111096) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 1941675) (lf 3260753)) (node (node (lf 11611234467) (lf 1022439173015715888) (lf 11611234467) (lf 11611234467)) (lf 114912724082829) (lf 958563) (lf 3539327)))) (node (node (node (node (lf 598033) (lf 9298077842039919706156) (lf 598033) (lf 598033)) (node (lf 130304007577765) (lf 891816086956720188) (lf 130304007577765) (lf 130304007577765)) (lf 7583965201) (lf 1859763)) (node (node (lf 1237139) (lf 119859250413626) (lf 1237139) (lf 1237139)) (node (lf 31339638579237) (lf 1153049057351761932) (lf 31339638579237) (lf 31339638579237)) (lf 12691760790363645214744) (lf 141304358953151)) (node (node (lf 1548443) (lf 8486529214475047567450) (lf 1548443) (lf 1548443)) (node (lf 9224227823600260169882) (lf 7674674287159932289060) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 131407277777063) (lf 3309863)) (node (node (lf 30239724216359) (lf 1022408385615937568) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044291) (lf 1153040264614051902) (lf 127008023044291) (lf 127008023044291)) (lf 16175177957) (lf 3391845))) (node (node (node (lf 9597722763) (lf 138550143057966) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155307) (lf 1022439173955239998) (lf 105015240155307) (lf 105015240155307)) (lf 14295916739) (lf 16443547829)) (node (node (lf 1252030384833749010) (lf 117661971955796) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 34638441930791) (lf 6936723451720333836310) (lf 34638441930791) (lf 34638441930791)) (lf 1126021967331868826) (lf 3195139)) (node (node (lf 10403111055) (lf 1022418279878557708) (lf 10403111055) (lf 10403111055)) (node (lf 34638576148527) (lf 8560136018197622521894) (lf 34638576148527) (lf 34638576148527)) (lf 7047258153) (lf 3227961)) (node (node (lf 1035927981531652258) (lf 1022413883442593828) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 7047159881) (lf 909415) (lf 3441009))) (node (node (node (lf 13758505101) (lf 125356405981236) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715651726) (lf 999917871176597592) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 16443449557) (lf 16577781975)) (node (node (lf 10805780631) (lf 1867876) (lf 10805780631) (lf 10805780631)) (node (lf 100617327796375) (lf 1153011674895384602) (lf 100617327796375) (lf 100617327796375)) (lf 140202699612375) (lf 3260685)) (node (node (lf 158331889188880) (lf 1022413881966198798) (lf 158331889188880) (lf 158331889188880)) (node (lf 1144019321196298414) (lf 1153030368069730352) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 909421) (lf 3162439)) (node (node (lf 11879653541) (lf 1022431475763118118) (lf 11879653541) (lf 11879653541)) (lf 14698520779) (lf 13577312605488242360368) (lf 3187075))) (node (node (node (lf 3288604689) (lf 117659958689846) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328720) (lf 8560009903114404757516) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 135804653084887) (lf 8389500989)) (node (node (lf 1269907) (lf 138552156323916) (lf 1269907) (lf 1269907)) (node (lf 101717040857240) (lf 8560118000500578123808) (lf 101717040857240) (lf 101717040857240)) (lf 107598678076773038304280612) (lf 3244315)) (node (node (lf 29140078338083) (lf 846759199962005526) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953940565911115726917) (lf 1153035866164822072) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 1859787) (lf 3408215)) (node (node (lf 12550791339) (lf 140749300523056) (lf 12550791339) (lf 12550791339)) (lf 1062963875027697860) (lf 974931) (lf 7822230229749414133804))))))
set_option maxRecDepth 524288 in
private def p23876 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12f633c84bc898719e42614c8f8cf2323a345c6750d150dc627a83708a5f13cc297450d89e21432287c4f10a1d14b6279852c8a5713cc295452989e614a2293c4f30a4d0c5e33d8316863319ec18c431b8cf60c6a18ec67b06392f4e3368bd28a2313c4288468f8cea1a3a346c6750d191a2633a86888d0f19d43434c7b8cf231ea640c67919012a1e1068209150d1af635e800c808f011c2c44cd796da2d9c3328b4c907f23c441f8269102d33561d284f506da188a223c581040a080c3118445888a111c00c4cd38b0215fc0248c3e99a30ba40a782ec999f0dbc1f3800f08990dae1b583a2847b08fc11e82e88427165c0c18212999b0a441a68c548cab03bc17d45c189d6170432a81a30a311d0e33687428c5f18bc2ca86818cda1a02390c7c30e412f3e0f98bce983717242f747438d02306c3a1476f8f861dba665c4d90d25332614d8622998f19cc0f9833f06191f263ec84330f91278e0e189e2998b0904124831e9973009c65c80549987172c3544cc18b9214a2635c4e518d51ea63d487d90ed91e8e3e187a293a728044e9820b12a91b463e886d1004d32fe07080348487090c0dc47858f0a1bbe3ef86ee994b03ac65247c78fce1f1c302484f909e200c19287fc909f0c9c194884e997b0584655ccab0de532e665486ce9213242426688f891ef132c26488f6922b32e426b89149977235c65cc4d9119932de46b8cb58992230a608c91b11fe131c48746db98221b6a39cc7d90e7132ce31a8cb18fb21f263e486048f0f1f443c34caf8e061b963ef86e4995b05843c38cab8fa21c1a443c8a50682221a3b9c77319531f8436d4ca781da329604980349947025401a46d3804e1b4c3c447118fa21c42650c08b0069327e0778034993b166c4084c9b8b9a097a5e2c67517893266221836d0741322633c84c1097e15ec6444c9782062f2e1978bca992b0a6414b878e989b19dc2e98c4c992719dc32c85cf0d51307e33c8c1e992319d460f47818fb21e02647c43d09791dc63cd87708f5f16dc26c864f0f5d308604b80348e971d443a547ab8f861eaa3f6c673068230823a1c7ed0e861a5633786950c020c32646cbe50fc5322e2ed826504b5322630a86ae990f15cc2b7835b177132160198282984b13ac6124c838c9a16f43494c818afe18742614c7f8736145a63ec3cd006931ee1ef843d09852f0e33d8bc1063a2f0c14b8299188931e6198867b0c722f143458c778b421ae25f1c67b0d161a343078be28df71f7c37d4c7582c20ec4639c70918e31b4c0134bc18cf6161c1018205178131be383873f8fa21cfa636c1e30ab51d063cc87408f6b1ed42b64c6b8b961a9a621c65b0d4d1f9633d8621052e0a6462184c48d931b243f24c69852230b2633c1ff0b1131963c7858898c70e2c1ff4c61820612a262ec5b118b9317e0fc832f18bb0184115478d8fde1e3234cc66f0d31316e31c868a97bf19ec5ef4c598b961ab262bc6510d2d12a633d8291069a0c62252c4a5006212a221fc43f0882006213fc67b06aa1aba13dc27f005609ea61ec67b022a30f262ac66301960bc2629c5c50cde19441a2869498a319bc32685bd0d29146e275851a989f1ac43544c4d86a61aa2625c3590d51312627984f703711ebe3d886928d971b2c3d7856c988f15b43f187ef0f5d31161f28c4387c600623c7c3e107ba0062216c693085a1e3a620cc290fe530fe27a84f7003130f622184e1098930ee32784dd0d2530e63fa8692986f16b43464c3589aa1262619c66f0d2930c627886370b4e1432617c4f10b562fea616c66301960baa615cc1b0fd930a63ec87a8984f07cc11d42ff85fe15b2612c39b0a35308e030822c98430a2c18646938cde1a4a60fc6390d0d3076077830498371fbc3f147278f861c9a60cc1b70ba206ea60bc09f01751b4e3dc86d2982b0a5431180ab05d5147e1b283a2848f147c12381b89827075c0b9819698231f8438240fd888612fa07dc0fd000203ea607c07902bd303605280a30c45302e147831698130a341754bbd8cc22ef223cc47908fe188a603cc0715e6075457c4c0783a2074c57f4c0581ce00d25fac523078e2fd2292c4f30a4a1622601c17303292ffe5ff8b07076a2c32581cb03075e0eb45824b0396120ed45814b0b98062c2c1d68b0698070ecc1dc8b0298030dac1d04bff877a0ee45824bbb97760e9c5fec3c107860ffa5fdc67b03f216225fcc1db00692fde0e882f897eb06ec5f9c01707492fc61e38034961f2c442eb8b0e97df0f442f3855a8e1f1f843874bed83ae05cc0dd475f8fbe1d7a5f5c6750b4e18dc3444be987a200d25f3c5610aca181418687c90fb21d1a089c029094d043e087811300312f963f78742885b1b243f84427884e00b42164bbf977e13125e6c4e90c6a165c5e64be38aee0c5a5f0c15704920552285c4f10a152f7e18c831b0c1e15dc3474bdd8de61f443744bdb8cc6188a5ecc67907be130a5ebc6750b5a0f7c347860d09852f56278838b0a212f4e319859b06521a025e8c7f10e8b1f9c3a24bcf85120c325e6c1830a012f2e0fc831a8f6315b43f882ff8fce1ec217ec2ff005e0bf25e4c6270b321a025e3c7ef0fd92f1631c868e9787130c310831c9783130c5dfc449089600625dec4f30ba206d42974bbb86d60ea25dcc65d0d5d1556014802f0505154e2a980330aa9) (ReplayFast.packedGroup 6 0x1f92665c64f199530f661e81150b0e0c7a6f7c5390ccd37b63a587f718652f5631e8bd49bd7375c3334de9986615a41864de78e660a923dfc7990f7d37962e58c429bc7060c3d987a309fd37863da87b29bbf0e545ad4ddd851a188a6edc1f1061937660b981b68f371e6c3de44fd8a7213f26ebc79b0fa92f1e5e386929bab18cc19286809ba7042c63d4dd188862f6268ec5ab1a39111e33d8446904b0d6c06648219042209426488289b9f08e40d24dcd80e6057a6e5c0cd015302ac05486229b9307f40d88dc78ba2096a6e2c5030d8d10262b7857b0805100620485750801370e14b82030639370628a81a69b7f0fec2144dbd81c2076c16a83008a071bbc05f43f98a060fe41c7451d8a3a0e8a6ddccad093d36e615980ba9b6f0f4c2ac85110ab6167c2ac4db58c7e14426d9c3c70a460e8a6d8c7690df136be2e786ae9b5b0ddc3a786e29b57156c6d4c02f0959369e01484ac9b4b02442174d41805e35026d1c0bf000e06926d0c43d020a12fa6cfc5d306ba1ab26cec56f0af610126b5c4b31ad5366e07684ac9b3300cc015842e9b2f00cc1404d958cc217440da85289b2715d42c382269b2316bc6c7c63b0d1d0bbe1fb83fd0b110b9e177861705cd36363d587b29ab302146ac4d8b8a120e426c4c175032d361e28381969b0b12146784d8388ca129a6c0c2d9059e188a6bfc7130dc135f62a6842e9af712341d04d7989661bfa6bbc001009d35d60c48d73835235c638b870c9adf0b0c0b881a89adb32a437346ff813a03e406086f30dfd35ae01d804d1ad303e46b3c6fb0db1359630f861305d91a5633986030f6a1d243fa86948c0717f43018d63986635865e8830c9abf077c0cb4d5d83c206526adc84f10ca205c19188a49ab300fc03147dd8f061f726abc6d70fa5355604e80be9aa701d40398af69aa3039c15883049a9f020403b8aa29a9b17140f987429a970eec52d4d4994a2278428a8a628c63166c31886808fbf0f043ef418582e206126a3c21d03293516124808904f134fe1488d3e9a87171434d46898c760cb414786890aee0c72605c1ff181534ee0e78c709a730d4c0ff8c4d0c2e0c7a1a7c291069e34e469d4d4180520a0269fc34b03fe0c7a3b9c07d08461dcc0284d3d83f20cbc18b4d3b8cba0d3c3544d398afa0c7a69bc6410c4534d61e9855c9a67060c31a84fe9a630a1c6584d2f89d232c2300c6010d3534b619287ca9a570bcc17547cf8cba174c3e74d298c8e32c2693c293037120762cc881c98170cac6054d1b8656346a223c28f088e302a692c3db0b8e1052631c63f18c5348e31f850a9a4300fc00c4d1f893a11da68ec1910a1920762cd881c9a370a3c18c47e18b8e1f8268cc2050635345e29885289a2b1b5c3f14c7398e6057a689c033005e12ba688c1db037932961978ca49a1f06442d585109a1b00a42574d0b82162f0a684c3df19f5341e19c868e9a0b07e418b4d0386622f7a680c3df097933fe1b4838c99fb19642e786a699f716c4030840499f3126c3334cf798561a0267ac5d10a4d33ce0ba819299e30d941d04cef8b9e19641e283d30a4d33b62e786590a5e149c0ee855c99d710ec2314ce981ce0bea673c3770e9e009a672c5a70c6e1a1a671c62909f933863e88cdf8cce1df63be87d2871316a41c4850a99bb1f1c3f84c4b8b4e312a66dc0ef095d331631485350cd132960fc831c98ff079417d4bcf979e1fca635c1ff062d09be367872f04dd318e0c882b898af1bbc3634c4f8c7a142a625c6370a15308e2d48c6297cf16a431e838b0a152f3e1448cb0977f11f425647ef8b5a1a1a3f3c1e70aad1db63b6878108e91f860f787b48fbf0d941d247d9893a199a3d7c66f0f5d1f5e33c8bbe8ac7158c5f347d18ca631fa3e7c67718951f3633d8cc48f9719cc5e747c58cee31aa3e1c1e519491f062d88c228f7319dc62747a58cde315a3cfc3cf085113f627484fc8a2f13ac28b46978cde1a5a28cc4eb0a311e6e3f3879e8daf1fbc36b477d8fde1e923bbc7ef0ef91b0e3dc86c28eb31ee43ac471d8f721c7236fc7b90dbd1cb63dc872c8dd71ee437547658f721dda3b1c7b90ec91b063e886c08eaf1f443ab471b8fa21c6a379c7d10de51d463e887628e6b1d4439a47838f361e0a3dac7c30f691e863e187c08f331f643eb47338fb21cca3aec7d90f411d3e3a7875c8f171d3c3c547798e9e1de23b4c74f0ed11cbe3cc872e8e3f1e6438f47138f321c4a35fc7e10d7d1e563f087948eab1f843aa46fd8fc21bf235ec7df0d791d363ef874c8e2f1f7c38b46058f9e18123dbc7cd0c091ece3e586048daf1f14302456d8f6e15b236ac7b30ad9009e36b80268d9f1b5401346cd8d9e009a363c6cd004d0036363800c8d871b0c00646c58d8a0032360c6c100191afe35f800c99b31fdc34d430d8ce60c32188c67306210c3e339830e979319b45e4469b8cde1a6a25cc671097113fe27484fe8a0313a42804cc38cee330a660c4f31981317e2d88c5e979719ec5e54c978cf6325a62cc67718b1310e33b8c42848f07641234c5b8cea316a61bc675186d30ee2e18c3a81fb19e407e4c0b8cf6302a601c1d718052fd60ee8bf497df07a45f746ab8cee1aaa354c6770d511ab633b86ac8d4f19dc35346af8cee1aba5dcc6771771130633c84c0897f19e425f431f8cf60c7a262c6790989)) (q (ReplayFast.packedGroup 6 0x363e19b8d8e9b0f078c6c34f3581da3a52744c1e11d113cce0f486549d070f347414ec183ba3b020c2c1c3030913f62c684fc9cc3169c7104dd98ae239826dcc0e71b7114761e3851c8fa316fc3e84d7b878635ea6a3c1df1a8d354e03b8d529a9f020c6a7481d8b1e20723e2c65b0f89090e0ec82428f73172c3dc41d783ae3762725c0851c9536be32c8dae9a1f18fc6874f318b5a2f121b5c3c306d5147e1e0851e9bdb0d046f687ec8f6313ac3d88c509c071e3c64a8107063907ee19c868c82d705b40b5803483ef18fc0c887c11c0607ec0fb80af00313cbe2af85651ac53cb62728dae9e570f4c2574c9f83ca327a794c1e70ab93c9e24380cc8e6f1f1c39b82c89e4b0b5423d80cc9e4718f42874f21879e12aa761c5ad0d1d1eb63aa87ac88c30f34761445b88b6118431140c388da02740614e199c32127a296c65f0a593c7e00980cc9e3b03543684d238326348c0ca4f1b839213ec78cc171030d0116044806d008a011a78bc20104aa011a78ac509032d3c4e0ea80db0da13c462d285f09e1f08d47364f0d87d210a2676cced0aa51c2e389870a8e5b1cb43844f0b811601b25f4c1e717d13c2604584289947037c6514f07876a11541f58f058eb20dda781c5d306ba1aa25fdcca517f63c060848107187d3bfe27a84f30c3a184c2498efd87860e8a648c5a11921369e00080be84c300b46d3425984c215f412c4efb869a346a70fc5a71c3d3be61488c6a9def13d427883909deb110c26f84bc99c3194c24e8ce09de7189c5e04ef18ade1aba777c4e30d553bb6097813d09813bae6548eaa9dd3167c2864ee787de3b8e01c8ee29dcb154c5eac5a917a93b8e038804e9dc302c42574edf82e2069276ec3b518e13b6e0748ed9879e00d276bc6db009d3b561e280349da70204768c0d118e53b3e1f48eaa9d9b1da40134ecb8e120582764c0151d9508be1e78ec8844b08942bb822e9d9712141d04ec981da328a763c0c31b620e72762c6610ab13b0e28485588eb31d6424f48f7873a23dc1bd4ec18a4606ea75fc3c307413af607783029d770f341c84eb9832638540cb4eb781de0f4c2554eb58792328a759c36507820e32758c3cb094d3abe37d80f89d5b01f41f6804e9d5700ec0274ea981a23a9e65e80c09d4b07a401a4ea3887a130a750ce931d393a7e1e283a09d3b1c140b442d387d60dda165c2d30596188a74dc1e317e13a4e65487551d253a6632e86aa9d2f10f425f430583d20c1274ac3cf095936066c080cc9d270fcc1bb8005009d0026004800107e636b40274e9187e6013a747c3cf012a10a2746c367071d146e3e387a70a353a2e1b18ce69d130aa40cb4e8783d2156248cc8fb1232132c49242b581760aac15a86229d0b0eb46394e838a120e3a6c5c3cd1b153a0611c80669c0f075c703405180720fb40284d9188761262608c3cf0861242637f80f900361c0436f804e91ef1d543b04335866a3642126c24d12123042126c8f718210906120824d0b1135fe23680c080a7014c6bf81849cff082c0284e7d878e148c1b545078a0e304a73dc3b30a2a1b3c73cc71f035134ee06a83bf1a7539de068809d197a02fa089c02d022539d60e18171031139ce21784290b46101a022c045048201b2678c3c119e12fa604b8be89ce309140dc801100d939be1db8c709cdb00f40334e6b88da262a734c043187d39862c08e609ccf029c732c101187d398e03989689cc308b472b822a9cbf175c4d84d078b5e182c6834e518c26187c09c813305e1393e7278a4b076a296a4f1ce5113c6273a72ec2d50375396e03c8e598076013272bc4f109ee357a72ac13b04c5394e07383029ca3073c0e489bc9c9f0ef41dc8a449c9b01e4040894a924f0acc4934e4b807e01b23dfc7bf0bb538ee1e28e3a9c931ed43a4830e9c8f00ac01483049c8b00c401983049c870354235878581821e1424f4e4180e231c2529c0790076013436dc6db02c1249e27884f714a5248e49189210a72249a491c5350a6e248a398cbe50e6138fe27d89aa920f0344060490589e213cc48385351209299e309861d09e613d41d18496942b29b45338665142938f627884f703c6065a71dc4f309ea11f41d24e399952013271bc2c312e938d6309861f09e613dc17582ed06ae06e2719c4e5079e369c2174e3182660baa717c0ef006a07940f082289c5b02442144a618e2e1b1a529c1e1032d26265298a6108da2622715c2730bdd38a60f482fa9c4f02840208c3e9c4b0f442f48e23812e10ba710c3391c3f18dc3474e1d8b6e19146194d1d8c7e3472369c6d3093d386e2b7857704bd38663b187889c2f304c7038e158b56142a709c0e3090a03323acc7590f11384604f8e0a9c1f038c24283c50955383624584910c45382e06e80cc9c13076c0dd4c1781ba305a703c17303251fbe31c87ee862f0a5c10183169c0b14440f1850a9c0716a41c185109c0316c411644fd8c5213f22f2c5e50bc616226ffc1150faf1f943eb4dfd87be13023ebc1150fae0c7a3f2c6210fc91f5e2c38203040a1f5a5e3cbc70fa537963588de49bf713cc32f8d37887634da5e0ccf70d2500363a7800c8fa313ac3e844bb8c4212ec5e0831e9bf3145c33383970936124a6fbc013036d37d626f86ae9be70f0c1d34ce18b7213ac29b8ce09be313ac29b86690efa1f423f2c4c507ca) (q (ReplayFast.packedGroup 6 0x22d471088de8efb0a34604877d05e11f7632e80bd06b61ee47b7850d09aa1f727c2ce1f11bd365645a8f8110b92ef6144885c8fbb233421a849d0c9233845de8d95072e1f72777c5470bdd3bb62e383d70d9535362e686790b463f0a1a5c3db1f3902f64728eef1fd602f419e8d4d05220d2c473883b0c8a171461987f10d923e4c42e8bd31f0a203a6a6c0bd1dde3bb431588e70c8a0cf4450885d06ae0c94144883b1e5e35327efc57d04553bb605e8feb1dde239c322833d114204141ab883b0b8a30cc3f886c9099a18c445a880f07be0ccc6fec0611dda04a2695c5a5045102f67fa8d2b1fd6133446680bd116a04143108bd8817b22d40828bd91bfa185426a80bd1fbd2e7e22784a50d6a233424e8b9e9fef0e0c1b84ff59f923faa695ceef11cd02f621a87810f32347c7af80bd1a553fce29c89209ddf0d6c77747dd8a621f7423a4eef9dde3fb2318c3270c6134561448d151ba91f763ee87d899c318ac47188cd19c22382738c1d91ce13fc60ec827c9fdf1e9c7ca4fed91ca3fae26488d69f0b042c6524f0f80ea3c3a6fac2931f09110e2218df49f9304147f34443820a110a77acef50af63f22221c57b08853fa632d86229fcf138407e4bdf9fd2183c63b44df82162f7c7b286a30d1618343078fe68887110c26f84c49fd33f9c3068c769fcf042c18e858709851a562e183d70d293f962e98df58cb637d2777c4e31dde1aec2e58bb88f6316f43d84c778d1631dc3474fe38b323cf22b3c66f0acd3f861988c609fbf1fcc61d4fdd8b8a30ca7c5cc811f16130a7edc10b1bf93f6627e84550ccd3f5e33782850c4234a424a87f309aa320a62acc5503b6301261ac5bd019619143378663185a0b9c1428621033a34a428d87f3072e30d46414de98e8e37a22b3c5670c0a32c43a58de98fe637a2628cc511ef21fc22b3c56b0acd10962128bf89fab056c0ab804300d9319e2e68c669df7040c77d4fd3879612ba7e8c06102513f3e0ec82789f9b19dc2e98c669f83138c7e04d97805a365a777c65d06b63bba7e5c4e50d553f2626f8c428d530d6c32e86a8998719741ad8cc29ec7138c1aa81151ec509fe32d84e504fd3f1e1998bfa9f8b138c3df4fc387be2f646408f8b8892112c7c5858897f709cc0fa8c5c83170ccc14781f917f61f040c58e029f830d6c5dc4fbf86b613945dc4fbd82a61a8c0aa4fad893a3eb21a9c35318d53eee2e785269aaf19246ab87d89f730f2c1ca4f899f120302286c65b0ba614327d8c5a70a2114362728fb0831f063c2864fb786aa346a7dac65b0925325e1aa8c969f67174c7d8c35d0d5d3ebe2528c2d19b7391466d4fad873611d27d5c4eb0b7e0f6c3da4fa9833a33027d3c5471b2934a62758d289a37040c68d4fa58afe188a645c35719153e8e35e86d89f4313ec1bc4f9f8e3606a27cec5c70f6932260828c889f37102c28b471d8e3a1c22229c66708a613f27ccc58704513e5e0d2871d0de91c2e38581889f2b16d429b86470a313e4e1958d0a9bcf0a1c6f34caf995e05827c8c03b00f23b5a7c7c5370c8e19a22edc5b90bb53e363298de08d8b1c7c3624cc9802a005c6644f8b840207f400c406980d202627c4c6c30de93e1e00b838303253e1614a80188fb318ac3ec4f5f8c563d7a7bcc62b1ef13e0e2dc8d169f0316b46c747d98c921f627bfc0811d513df60408e769ef72a441f58a8e9a2f106c2ec479b8b7214e42c68375083613f43cd85d88f7f04146fe47278b1a14e43df8f3e84771c9c3d0823b0bb6067468b4f7989d6191c7a94f778e261b127bac5cf0cb214a23bec19d05e61df26f3c62b1bcd3dbe2e98359177136d60ce85288a1b36d47b7850c9ee70da47b74d1f8c92347a7b8cd0f1a3a3dbe1e6838c98170d446054d318c9634c27b6c65f19813dae2ce87b49ed3068c3be4f6783fe0c6a7b2c4bf098218842c3831c9ec70c7c2be85870d5e18542624f618ade15ec1ff436786ce0e4a181c1e50605063e0c780189df30d2c77c4f5f8c9212743354f5d8a6205f42864f5b81d202ea1cfc39f0031371e2bd84c496bb2aa42088b5c836b06d46e34f59812e0a0a1b7c36f0899142e702855b0a153d5e081831a8efb191c2da85370a321df43344f558cd6283e50787d51ea719c421b87c69ea3040c7a741938a2238140c94d3f820634fa7a7c291069a0c7a7a6c1ff06a20c7a2f9c5a50be51cee164823b0e4e1cea7a5cd95177a0f1c64c8c0109853d267a4810f097e130422583e500313d2622483e309793d1e1ef80610b62101a7a2c103051e32926c9cd93044a04742614e498ce639227a1c5350b81322e2e88d95036a14c46454f418b9a07d413985a504b6304c1134f3f8c6a14e479d4d5f8b6238046af822a99ef33dc6194f3d9baa32346964ddb85120c8c6ed4f3b85ea192c334451b89d6146a3d8c66f0f613c161db8f049d170eb474540538386014a73dc1c91cf50ad607382b49bdb19446f641f7866607da789c3bf1e253aa604e8ea89de719147794e9380f23a4a79cc0d102c13cde06b8dcc9b6f07a46db4dab87a636aa301c3c90851159e2b386029e4b038c79240c381aa030a73fc07b1cfd35fe06a8d7e80a301dc0284a5381a2294a738c0891ce137060e48dc0998b191c6624e218b523882796c6591e593c9e0718f2688c3078c2304f1583c63c521fcc3d107f1) (ReplayFast.packedGroup 6 0x192c0ff833d0c56239415e880f0992235c2e18695064218c234acf2f19ed19ae3f1856917ca1fb2318c105099a22d41ef8dfc8c0b1c0c0b1453d8a7a1fd2219c5c90865170605d802f032d08563158375042916ce2e786591b6909fe18d857d04fd159e17a8de68a7f079460244df868a3f7223ac3df1d86183425e431185ea0d0414586451bce37a20b2c341051612f426184d501e20c4434b416382c6006c0b2445181c20332219c59f1ddd0cb61e88428858b07cc77642bd83e20c9c3188c8d0619085629c8deb09f907fe162821503fe0a3e258830708660cc426f41ff83fe0854162833117c507fe46b84370ce202f4441864b0c56113c14788e703fe0cb425288cd093a136451d87a50fe61e043cc8cb11a3e0af47af41ff91ae0a3c4738215058a02f44418345107607fc21ac3311ead0cb646b8215058a10d414786b911ce10dc3388215058a02f4441864b0c563144470865f065a217417e82f5140a1cdc7a9819d0faa33042988f3a886b0cc41428442851f085416286b1086a0a3c1988442851f233424e844f094a02f4441864b0c560a14147885d05fa0bd45078f5e8887040c18c443591c6085416280bd110618ac32d832d10ba0bd4796850d11c23da441d4215858a02f4441864b0c562284339828b086a239c1a084750886238c70e821514821fcc46f879908a232c229ec67303e211de1eb8f6a888710d447385c3058a168445080bd0886220a23ac43511ce170c16284350d72168445080bd1106239c221c3410c9618ac61987f30f32110c1a0828b0ce6159c658832109d23e12223c437017a220c473864b0c56136c1a0828b088d0c465e8831088a3169c22144478a7a27ca221c2c5017a220c325862b1b1e217417a84510cd510d605e888311420a2c162844709aa36bc4708435119a196c28684430f7220ec46b88e303463de47f74435888e13546d788e109d602f4441828b0ce60b14325862b086a1ecc3d5853f09d602f4441828b0ce61ac423a853711c5111e16280bd110611dc46b844709c6196c7f28f2d0f7220ec47088e3067e068c29b8ba1168607740de453f98b2367c471883b03463e5223bc437017a220c1458477192623847bc877f0a7e1aac62c865b19c114fe05e88830c9613947d688cc88ef02f4441828b0ce60b1435888e308ee36bc47084eb1ef214dc3d384750b822334286883a88ef02f4441828b0c9618ac22784e5094a233424e84c7116a16b46c7885d05fa0bd47aa44478ce6113c252844711990b1630282c509aa37fc7f642c58c0a239429f88e70d6a19b405e88830c9618ac22784c911ae1a5425288cd173e10d424e85b31876299423b87f3058a32c234ac11509c21f9461e460591ca14fc47380bd110622841a08ff5173d16ce3bb87d3017a220c7c98f5f05ea217229fc8e51fd623947e284cd1169111e05e88830516127421a864b0c56138c52f8b9d0f6e1b5c3c187d31a3e0b04335432d8c760cb422344758c5610d46ab4453851207c40c1830f0e620a9a14fc3430b8a07cc6b1421389fe0a7c33440bd842602f47f088a08867235c450833117bd084e109877d0866175405e86910c56302435c8ce511be115c19b833910ba203c1448475086a114a22bc5d50d221ae467288df0b6e191463b868d0c1a18ec2ba885d097a0a2426a82150d2510ce21988e288a73f244664433817a16846c7885d051218ac3be864508a6237c274866f086622d41ba8fc9119a10d424e86d70ef6115a219c5a11b1e2174144853f06420ce421981f1101d14fe0828bd688a7168433786751cc2387c4078321066e07c442e8289086622d42ce8695068620ec2e68fa7020a3f244708f8b119a13ac2de83d5086a3e32219c433068620ec0828d4c88670c342b3874b08661fdc68084d50d2d09be2c985911035085629c84e90c8a19bc31587f50fe61e8c3cc84531961084e46b8213067a10dc3be86450cde18ac10a885d051209bc46f84e90f8e1fc432284db0d2d09be14484370efa1914315826f0a7b0c842b3426f9c3e02f210ac2150179084e46b84370efa1914348866f017a18ac10985d518121ae410a885d051209bc19c880f08ea149e67288de88eb191433784e90a72378a137c62b17d6237c27485390f8e1ecc3ea87a31fb108567c08bbc8427235c05e88e3086e1df4322866f0c5611d41908339066e203c42e82890426237c29388cd0ace13641a1883b1f4e238469487f31905084e14481f10c8a19bc274859703061ecc30287a30e421cd43a58d3304260854151830d0a7e14f403d82f7068609ba293c62b017a1df432284370196198c23a833710ba0a24190844f0ace0d0c41d8fa711c230d466d8e471c8a3f5c62a4475886e1914348866f017a18ac2278c771c3e181c306860f0c76237c7d7885d09d20a243e3877f0faa1fc45e788cd093a13643ec8ccb08ea320c29885b3072e149c4704bcf8196125426a85c30d2527ce348866f18ee387c31d88df10ba13a45e786968fbb0194131479d97ca1e723bec8e706b61df446b84e319111df605e865d06b61ee44718c091fc222843ee883b03e616e4339862b089e10dc1ed877d094a233424e8649177a3e0442e82891bc213a446f8e61101e09ec13489f2977b131c45a477d8b7219cc1ad865d01963cb447084eb0c8e1df45de8de09813164c2c8858d101e)))) (q (q (ReplayFast.packedGroup 6 0x2f43204a3b8baa1aea463cdc70d5d1eee29a87d0858b13a416287bb118d283e105826c918f16e4463459789d2165a162c673058928163238df893e7161c1ff48eb96b613ec58d48c9811209147e744cd899a222243dc343068a21ea463c5391a2d190632088c28fc3034465e80c48b2f165c3f048c598de0be234ccc2b0d3123060f782fe917f138c7d9434b83e60d2a300c66f0b860f5c3da87490fea180418648b38b2e1ed2431cf9b0bb1215e1e78e22902b170c26d86928fef14e446c47ed83aa31ca3f2c3d11d491f660828bd88fa7041463d47c986b63a623e0c6450d251ee6379871b1b451ede01c80668f4b023c141479b82063d323c9c6c30e0203da2d1c5a31e9a187c64a86968f2316c40fc832f0f8201841c5818d1c06101a3c2c10319491dfe05a88e68e6b0cdc2d08bc48a5330c470385288d2f19ec633468d87723e82344c5a91f0d149e32785268c77196c7e545ef8b2e34ca2f2c0ab1e4917760ba8e888ad7168c2f74569867214062d78bc489fb151c5f344df81620a6a230c5a30b9a018413981f5045210042308f1088eb165c29a8d331bae33120fdc5af03f510de32c8fba866b1e443c98cb10e9615ac1874311866e1a22152c02d1a1907fe1458cc683db04147e840b58682192c05a847482cb18e463b40b582ca02d431d82a50d2231da0b2c3410fe21d140b2828b0c960a943f987f50f4602d418881ff03d90c4631c8673178a169c2d0831109fa20546ed8862862320446ed885e83db20246ed885682cb02d419a80b50b5e0a940b286250d1d05960f684b105760bf40b287f30f321ce43f883410d22192c1458673060e137c188843718a23d4c17a8f3b09d228141648f5f0a62233c474835f033a0c02188c7990e720d04325828b0ce6215c462831105ea3cec2748cc5059214c465888c7033a10e47b688be89bf02d41528e1e83db235c0b280b50b5e1fcc15283410d220a2c70f868d0d1e181c0f6431190ae231479f88c883db1ae418887990e72192c42b88c505ea3cec66282c90a623ea44634165816a16bc1528bc4816b0c1c47284df0d2e02d442780b9017a202205ac77f11ca1e1465a88d7016a137c31387f50f421e8c152864b0cf21cd41ef8f471a120dcc20b83c90cfe3bdc1c8844902ca07b42b487c118ba05f413285e50a021774475473583220f8e05e88b08323133446140b58c4e1fcc3cc864b1a3a14c433482f3016a064426584c903ee22c205ac2a50c9602d20c8c8c1099a07dc45940b5832202d463186211a3a343c1e685ab1b26079c1f18f7107be1cd43e043e387c600d40b2805d03da08b23c2c77f11ca137c19280bd10ad1e0e192885c8f030414261477f91ca137c19280b910b91df61b2838e8ef718f470a4777827a39522d2c5a50b9a38aa23bc5c308ed1cb6396815e8e6f18f45f3838b0a6233e4231473583da0592398c0d50f091c867bb8e748daf05cc78a469b896a32c234bc32709bd13f63cc84fc8d2b15ec20346898c761a2a27ec4e90c521f2427e46318c5a3cea315c0d51f11159e33981f10b261ed227ec4fd0ace0dcc24d84628acf18a46f742a5864218ac26f8567054a18c443242a586420d04145864b1bd21ccc152466b8dee0302152c2f50c5a0a9231fc3bf0da118de0fa85cd04e6096a318c333102d137e325862709bd18ae19b85670c5618b4318462b86420d04145864b1bd21ccc3158567066e18c619c87fc8acf0c842b3462b85ea0a922b3c1f10b8637b221bc85b10be10dc697445783e2115a293c5c309ba1a6a26fc28b06823cbc340866b0d29115e2db8dec8603197c2e88528843f00ac0148300842f085c10f858886cf04040358158851f01640808128842b01641f08404817b02f444181ff83fe08541aa8457042a0cc414788d7086e239c337845706ce085432581ff0c562fac46f84e906a220ec26f87f31a6221740818688851f115c147821488af08540ff8457098f0d54473445791ca3fac0ff864b067a11d422b8321042a1fcc7c9856710b9115e22b88e488eb170c6194457842a1324223cd0b11ad0d9e10a844706620d9a223c21503fe0d541b3831111ae239c32581ff042a0d4441d84df0fe610dc338862b177a3e04761885d0c6e34c427488de86cf1ad410a835503fd0c4610a828f042a07fc35a86a302163d920c7c63f031d085610a8321088e0d9c450828b03fe0cf43158339066e203c42e82f51bb61d1c39982a30306149a10ac44706ce30dc45a8457088e0d9c5f588df186e22d4188864b1dea1a3446685a1093a0854471444786ce22840ff833d088e11d446b8367062207fc1ae883b098e237c31b8ec31779131e1b383110d62238c2dd88a103e611d446b843718120a2c339864b0c5613a47a98de10faa0f6479f8d9488eb0d9c18886b111c607fc35188a1067a11d4223c32106720cdc407885d088e376a23ac4751c3e22d43cd88de86cf2394450828b03fe0cf415e880f06220d9c190833310ba0d7441d8d2d088f159c3a3436791420a2c0ff8feb067a0af4318880e862322840ff80bd11ce0d7c34b836706420c4419b885c86cf1a5c4738367186e22d42238457898e235a223c4570d1a168447143678d2e1ae422388d71c3e17342d088df0cea02f422781051f86363c7f38f8b116a217417e84a5119a0d9c1ba82f5093a2de234bc8e70516) (q (ReplayFast.packedGroup 6 0x12f44d58121024632844a38dd9143a3c246348d4d103512f633580b1187e044425e84811302119408089970e5a224e4a3888d80f23aa2396c111097a19ac0588c3f177a128471d8a43007e25942068e2d148919ae08884bd0902260408780e908ca1fec04d872913561cb4068866a8e5b043c074857f0ae21cbc51a8111097a12044c0810f0e5226ac3968a470ae2182c347888d024e28244a382c300f2283c4ed47298afe15c430587288ff715c461f80bb177a363c126472d822212f42408981021e03a42bf85710c1623143478a35022212f42408981118a28745238e3b148613c427980b90162128461f88930e5a28245268a4b0a2a276c6098dff138e347c3fd89ec949b28742c085711ac238f44f68227138e1fee10482a10ff51cb66da8f330e5a276a523c111097a12044c085790ae2182c15d88c50d1e3efc35a8a4c946b093462383fe918b048c08f81271356265c4a380791ced22362b88d8f19b51ca60908123080e1a3c1264111897a15fc30e858109e215c427984f70c161ca406e809f026e050c066814f029a30fc4d589970576044451a8965009201640938057098628743478309049a228c05c8463033238ec4e38a43111a0b5450480d71e6e073415088c4911b184c30f84f30c16276c17485151b6e292a394c4f309ee13d44c0872b132e1ca4018802f01ce03a41d28a091c6a291c52181bb08da276c161888c8e5702847324729821e12f42bf85710c1603c43948121024604ec203868f049a02c4669472981e2043c25e857f0c3a160430f857109ee13d430589ab0e52049c50e831d0d1e1cac5298a4507fe093405884631c76290c2068d2112c9294e2798df314863aa42368ec88e5713cc040807f00e629144f689651be605445218be9146a39c4525830913b614544514729935603c425e8947025201e45298e7700f20aec5d98a0905861ca44ed872b141d2ece6ae89ed03ca2eca394c2bb05821ca40a88a3494a7294c4a34ec9948e3a960748e94924713c427989229d33027c61f4e2386122282524c5e70aa512f65248e23132e12cc2bf861d097a235a711cdfd1c462592225c4f309ea112a634c20f041a271c63489ec9d1302f424f4e6983b209146244e618416397e01d807b0099395e114833a9abb13c427b8207041635744e34e5580e21eda71fc4f309ea3bf271bc1c90d9938c605c8e569c57027c0998ca08e7b1cf417c4e2187563584727472d8a2a292a394c9650e521cb44ed472980f213cc27b81bf141e08c439486e50f6d1cb64b280390e5a1bcc06b807909e613d40e386d1075638ac38186e51d02388451a8a490746053c52189810732241a715c0d7181d283e27984f7037606fc5f68dff038208c45074e239492388627984f5081e29142088efd1485283e4e38a0f13d91cb604d804b19a6026c732426d80fe1cb4136495f80e601fc4af4d1f8b0215c468f4e1d813e25ea704c2c712f937fe27984f703b206ea511ca231345365630f8d949bfb13dc27a8043014200626fdc0731bf332bc0334def92f2262c28a8982944738dc4cf48f3806200cc17d4841908223ca3b9ca2d138a27a44a18a2307de082c2eb87729bcf02e41c94a4f9bce293a6f6cde31359352e6a583bf077a295a6a5cd4b14c537ae1d983b114c537a61058cb89bcf296c28a89de9bc7267c28a89b69baf039c5d94dc798ee305a6dac4f309ee38226d1c033095d36567808f4c9b270fcc65c4d8183ca3d626b2ccc5136d33362c0861f19991e762f7879d1bb5358e1e98d6183ce2e7a634c4f109ee31a26abc9cb12720fb44e34d4d928e0fbc5224d33934208244d34d31928628741f68a229a5f24dc4d0820b133934b60ee81b89a3f015c1164d1d87a62e7a68bc14b05d1343e016802b173d27964e289e90416250a49fc9e51382082c49f4d0d839a07444df4d0187f60e3a67cc4f309ea12141d24ce198920ba266fc45d19113336780831c998f184c30f84f309ee0bac1218d64998b38fc4ce4ca18242045c6694c95839a31ca5dec57f0ae22ef2087c4f709ea043a646c5710c161a1a087c10f190132261e58ef690832104134881898f7184c30f81391c6131de08f80b1024e334a4fec5d713f931be0808cd2843713c427b821b18d3077c0ca4c67936e397c4d040a7814e39a228cc6470c5214d466f851898c713c4279855298b30f4c2ab4c55879e10ba628c0bd1185044610281111e9d311e1e784ae987b0f3c6504c35907209a44064c3396ca2cbc1058a9c97b733341a68c6903b60a440658efb020639147238f4d063e05ac102806d02a52ece15882fa975f37d45ed4ab1956210445d64ab397662ebc2068ab298630b9c14d47c18b861f02460c59b118130ae1e28ec91c25309633182930c45231e08a8f630c2e18844634c0981d2027c60b848108b2117c6c04beb81aa1bfa5f2c2ab1bf52f8e16181a88fbb06743ee4bdf83060a9a5ecc0d718e52f5e19381f106862f3e2e285fa898b1964781444b87860e921f2c65307c9112633c8fa50989063e224844b087a15d40c74bbd80b2101a5d0c4e90b2a311c3174b9f89e613c42ac4743866e31da2fdc743173e17ec6b04b9f986617d43a14b9d992606e25bcc58f0d012d0e2d386ba94cb15a435d4a5f83c60652101c29704060c7a520cc4d04f50f962df8c24831f0f941ef818e8c83) (ReplayFast.packedGroup 6 0x1f7c3ba882719a602b403c81110792022c01a81c10fd9209e498894d126625246fe846d13d9207e03f807912791fb63538c728eeb37ac52883bf14a91a9e06c80d1130d0e4e4b6896b12b624c44ab8967077e03640e7807908da1b4a115c0af109d08561158111042a314405c8e44845704443b986a704560e4a3b9c03304291a9e2bf84f109ee13d40ca819719f6379a1c9c0ad04a617c46a5839312da1fb44b04393815a0e4c2f8c0d901ae28421c9c0ad04a6352c088857f09e215c427a85f107260474202838f07821a9c4fe872d839e31ca353c9cb081a27222f8c0ad06ce0584118870918e2124e0e08c4913c50e4e4cd87ed13250d9e6578e6c84a70204731422d921a14d4485422b8222085401988c5015a15e42bf84f10ae213d46fe822b0726101467d8127132e305c116836704a6392c12485f11245094e05e825286cf266c52d898b0d4e3dfa129c6130c3a125c6a58253120a124c1b342538d4e22e2116c6130c3e13cc27b8252845737f408882150066231405686130c3e13cc27b844f017208ac1168253837206ec12982ea845b08b439486a706ce054424946a794c639ac52a449389e61a9c24982f510c11a9e4ea8e09140d124e6a48def08da0b0451b436792ca0d9c3328a0b08da25f21b3ca571efa261a116c6130c3a125c6a588b909e213cc4888535122508ae056815d09ea13dc08880b1003208540198031118a0534309861d0c3e124c066814b06ce338210ac4f10ae213d477b838f042a02c461f40ad82221a9c0568775104e08b40438cdf01ca048c090822b0ae2182c347810f0c2615fc30f84f109ea249c3968405138e1dcc1c980331cd202e46a288f31c560bc2396c123199a039404386130af20f2477b8bf9027202e4099813b1ca21abc473872d147e28a442788868ee733342bf84f10ae213dc27a8d4b080a0e4c05c80b1003200dc40f884f0ee5207e2bc85710be2182c347881f11da23bc478481f8ae215fc202860b0d1e28b452d89f912a20fbc106881e91df13cc29988ee91db13c4476422d845a13dc04380e50246048411584f1132e066427984f513323bdc01a80b103d6006463d806b037d266611681230c1615c43478579079217c435d422d8246182c2b8868f04f208b44e342798bd61aea116c123010e0394090822b0ae215fc27884f709ea00cc1e48279080a0e4c058806b003108ae2bf858109e215c427a822b045a37640ef80b9006a0e4c1e48404932f187c27884f70c1602e415c8ef7006606524b2c999133619944c948b994c6266c398898a905704e409d86ae904f02b408889650792251c77b4775815a044427884f51d76251c08880ad0eea0f344e34775815a021c3538111079a0e1e2f3842e815b1a9c4cb811112b213c427a8387079a0e3c75d857f0ae213dc66f89b30eea26c420283bb010a00fc00c809b013e02b44ba8c7d01aa07040f481dd03ce268c4cf89a10586020c6e2477589ea13c41c38cdf13660f341c783e909e61fec2f3851f17de1f9c49b8557135a268c4d089db03820ec406d8a1c870f0e1c3ba85eb0792022c21747758ff624dc4d0807b0b0215c451a82291a5e26dc279851f135a0ecc27884f507920e3c1f4808b133a073c2bf861d19be37f44d98a0f131e130c4d180e719722fe406a8ded12ea209c259814d13690e1e4db8a35133a073c2bc85810ae213cc27b89b1077a337c4d983871342319c2f88a4501061dd478e8975013e30fc01f8d2f045220ac45c81db1cb922e6278857109ea37b41e08215071d1dd604187751172108c61f83ef007e24da45cc4f109ea108c1f480b107250e1e66f89b3136e22e427a84f713620e1c03e8937007e006404f897519be26cc73480890c26187427981e5180a0f044d68ded092e11b44684387946a2674734899f0112337c4d98dfd136e26c41de81cf09ee13d41c38937007e006404d809f12ea03546e282c7135326a4523c2491c950e1e66f89b3136e26c41c388b98cca268a1c3c9b7077a26740e7899f070e1b3c38f804b02e216040f28c05078226b46f68e7b1b8222e415d82311bae380413c4387931e00ec4cf8cdf1366036c06a89a312ea079460283c11bda22e41f48387182e0a741588053041e269a45cc4f307de22e2522c9a3148719944db4a35924e268c4db8cdf141d287603d8cb8941f19944d946a7932e1a9c4dc4a0983d230124edc4f109ee081c52f8d2e938f15fc278857109ea271a353c11112de15e4309872b027604cc64086a70e5a29aa4e3c38f024210124cbc111138e04444ed8ef70792265a4feca5b081a29524f6c9350e63027439849db80ca251a4e3c4f30a3e26b420689b10ff60f2477b80b100ca31bc61f49ab8afe15c42024997822201944b246ed8e3e1bb24c4c4b308e21bfa3f3c4f109e617a43f3498185aa36d24b2c1210afe13c42b884f5080a0e4c4a3c0b119412316279851e912729b44fe8a5c8ff713c427a83c91a011cb647386130c3a13cc28f849919751ca64c4872908d211ac4c1472994a211c44c3466b9ada0132302c3c519f112f637786048223044404f80dd097a18743058463021e1fea088c111097a184c2bf861d0ae2182c4c08497021e118c335868f049a2ff4533466b897a0444087860b0c3a118c39489ab08ca047c0938893132d12f6088866b017202c42508c3f177a))) (q (ReplayFast.packedGroup 6 0xa041818e5112dd0a060f286130af216042f58d810502341c3bb8fb30d6d0bc61ba872f04360d64225822f00e2029c309861f09e625d44ab8def02720bc409d8729111d09e61ba872f0436029c13c8397134509e6397860b0ae2285413c844982461a3a1cbca4313650d66309861d06b2125a1bac21b045e01ec038807d014e26c44b489f11cd2277c52b89850c26187430f813914720bc409d82c714b21254235887e8437086c117807d00f627c403889691cd2029c4d8806f0c26187c1cb803307a60f1452d8a4f06ea04e41788ebc86eb08bc03e807b13e201c44b48e6913be261405683730afe15c420184f109e6283466382c3112e222427d83751aae38c444543979cd2277c0768985015a13c427984f50746327c01a8a0d198e077c0f382c31396296c52784fb112d086e03780ad06e615fc10d438f8afe15c4203431f87e6115447a422f845e25240538937063e38ec09d893100ee252c22583598786299a18fc22f1292184c30e84f309ea0c7c27984f507510c7e24a8253878a0e8a117c93300de02b41b9857f045e11c4236894f129a094c49880770436252a117c22f12960c7c205894e863f01dc4988253814e04ec49b422f814e24dc05683631266006c00f8253126201d449e872f12a2045c49a809d01821bd437c87630f160e7428a893b03b208bc744894c84a7029c49b83970c26187430f860b1bfa24d409d894f0932112405683730afe18742b8860b080e3a3c259894d08c6115448140a7803e01bc056807900e60c7c1298e4d12621cbc7348951127638fc4a483630a2a029c4998dfd126a02741ac839d1b62241a1acce3f129202b41b9857f08da253410dc3cf1ce5029e03c825300e624c4053825300f20c7c03989311cd224ec726872f12a238fc4a485150b02187c27989350436250c18e88a30612052c4a2421b84a601e418f8073126239a449d8e4d0e5e254471f89490a2a02b427884f3043624e427d88e884a70d64129803f1d3202041ac8985097a02041ac831f04a600fc61f809b1cd2277c00d80bf058e0e3a1acc4f7063e01cc279872f0dc21a341ac82430d6626043b946b382ba389c0a9435980e61b84346831f0e5e01bc3b981e50af216044b785eb1b020a047298d0704c60d64359477392d625b433289608d1b01cc3708e3f12ce02b418f872f12da13dc2788d4712b613ec03784f3079e1a344ab877312ba145464f8cc712c20b0c44b468d879e02b403986e11c7e259c1b1831f0e5e25b427b84f11a8e256c27d806f01c6327c01a896103b2257428a87750eb61a341f48e2c8eeb05c400e871f0e2606a417a8e748ee737fc64f8cc68dc31b8401f80ff187d1b8601f8c3f063e39a439784f709e2351c037861f0dc201b411887cd0eea38fc3ef809b015a15fc30e84f312e625dc4bc89831bde05c41b18dc11146130c3b987188fbf00fc74c4775863e00fc370872f1d32262a3b9c0ad09e213cc0b884fb0d7e03d448f472f87a21f9a370c03f00de01b418f803f187e092425e809b063e39a400d806f120e02fc232844b0dc20b1c1618a37140e35fc0f280e7187a28f2370c09b13b227741608d7f13aa2784353c1e51db517c67cb80be863f01fc04089f1015a0c7c22a89f5079e03a42abc44f095d0c7e40f895f007e30fc058807f103e257c04089f100de155c01f8c3f013615e42c0861f0be227dc0a3815113220c7c4f5806d04b616042788571024e02bc4f48c13061226fc11388511156060c40245f182c61c0c377890708ca11c422589ee8aaf00fc70e8c3e892713c42798a48822301fc0b440ad8222337c0564425875e31c21c9c3b318e10e3e5238a38851f1c140b142719dd61b3210ac1e918f902b60888215079a02b43fd8773173d02b610a84f5022213c41e6838f015a15fc2b884050fce0a3c13889f501b204441e6857109e213d41c7857f080a1f9c056881f1d7602c41f484f7003200dc76b4271851e02b410a8111079a15c427884f5071e15fc20287e7103e3aec05c8e3d01620fa405b84f70726006401b804f0dc21cbc71e8c6304e2179c10589d084e3318c2ea827087271f9c27884f3038234340e581c50aae270421289bc851f085408883cd0ae213c427a838f0afe101475d80b9129a04441e687e7127a38f449c81cb015a036408883cd0fce207c279851f18ea252210ac0ad0222184c30f821507921fec77b80b701620e4c14784930be201bc03f8079006a24c449e8e6903ca345a2f8c111042a1fec1e48ef7016e02c41c98493057613d427b8019006e13c41c783e9015a13cc353802101b217c44a6892705aa147c02789cd13c2352436e81711f3d1a9e088821507923bdc05b80b10e5604441e487fb015a13cc669808b0a3e00d43ba81c118e5124e73380cd19a6053477f428f822208541e48ef7016213d427b8393003213c41c780b9015a05740328dc7051d0e4e088821507923bdc05c84f109ea0e3c3fd858109ee0e4c0328493033231dc6af4493815a01cc27981110792299c3ef87750d4e3bdc22787fb092625444a68933129224e423681cf0da5124e08880ad00e613c427a83c9071e0fa401c8ee30dba1b6436886e5092608c4033439389e6044410a83c914ce1f7c77b80b1016e02e422787fb015a13c427b87ed1bfa047c1c98dd903311fb608887fb07923bdc22784f314ce) (q (ReplayFast.packedGroup 6 0x102c5574983839a074458d4903876a19aa266c4cd150e240a1c0c3810031198632084f30cc23772075c0eb012a1f924c0c1f509e216ac2c4437583e20dd24becbd306461fa439982890c662f7a4bdc3db0b7222e24bcc59b17ad18861dd80bd0e61118e307862108c50b4e1b182d292ef02441e48dbe870f0f441c3497581b236ea2eec5090bba188c21d89448bd3025c2f48430808b0914022497382e6091c1e685091806085c3c78e8c92df02041f788c50e061c143778ca91aee241a4b6c0ed094d25863368d14802300444b0496b81a2249a4b4cc1f12cf15d47514965811200d24b0c00f053514ce29988fc92bf077401a495b82ea0662106c20d12b5212620d8848915f083c27d8810914f22bc20d88a692bb2b8c57485d715d5256e592820b1529253e11b8278922b24544a749598066255e01784a6929f32ec48e494d83a231ca4a4c4e31b4117be311846306e602b228bc5330bdd119e3248c290f3234a428b84670ccd043614c810d0631082610482a10ff925161e6894386d20e4249ec03b01ed08960f281e1044924ee0388e58927301ec63840c381860ec462b493581aa0ec42368e8892670b040b38cab118d22ee06c8f0488830c94220487b90f620bc1a088308f733ab41f68dac8be3027407c42b9917609a4419428d851a0ae2001c1c50f721ba40338001000617c2498c2c1018924b604e846b0181249e0388caf1ca9248e1a18d42923f0f0c784443187a210c2290c52117d9069644b86ed0349245e04b8e25071210ba489c085141124461618e7688570f24215490d83c20bea485c7d1188230ea482cc0d1eb5068e1a281a28fcf29843f3476d813a03da1d1c237112d06fe0de81bf0066005c1d145278ca60e6c2df84d707b610e43b684128897149c1f9844a8a4f2a2c1f58a888347068c293420d841a082454149039532082c59348f58cee3fa213fc10306aa09fa293c3e51882149a479c261182123c62748635050e1f1a34cc69916f123be3e78b9c91db0f3c61048c781a602fa3ffc1cb0ffd231603c8f38918319b446048b98cda2e821a5c671069522ae27b8c2488a70c8c229468d878a1a32121c245048522660e18ede912f01cc736488f86aa231a15cc6410571222e3208d868c131824305860d0c0e117c15a44778cde11da229c63508a522261b28ebe910f0f4c0f38ca68cd70fb436886dd009e001433548778a0e21a62918cd48a0f1904283442581021092433c3ed0e5d11063648745051237542b2830c80b70e2c220843f0f1e016c2034861995a3a22428c0d902d1209e60a8c648ff70a343fd48238a9a306a40fc3b70da120162388ea88fff082c73f8003030d1fee3318d368fdb0f2c6c2436780e60d9a3f3c1cb04663b7a3efc363075a0dea3e6c1db01ce0aac17d47b7876a020406b86cc8f5311740748eb08efb11743bbc0e91fa5125e33180cb092d1dce32485b9073614dc28b87a908251ce61738d2705d51cbe03c8eaa8b670ed41de8ba285931e6439c864b05ea18c416485310b650a9e1918289030618d43f48733054d1ca606880d715411c861db83768dc3035406046b38246047c0a9468d890a384c00a83a48cd70fb41da8ce68bf72aa45aa8239166917ae2c7833f1e7913365a98a8d041e2c6a162c58d0589112e1f78b58872f0c941a181f3179d0dd619385fa86b316dc2c78bc0863f2ea41f98a9e85470bd414382a2863b39cc20042f189d232ca176c3ed1dc50a065768b0d09f62c1213cc03900e219ac3db424381123fc2117c08b085508ae1e0877c8437043414c8f4c815f305c22c845f0c45001e0538007015e04844ba40af800e029c05683730afe18742c0861f0ae2182c090811d024e263c34784c3134e0c74117822b13620ffc03b83eb12b2086c05880af048622a418489a88487269c12183251135090e43484c910cd08ae0538007024213dc278822f1a8e267408e898f013a187c2c08127063a269c2b8860b0d1e02b41b984f30e5e359413c8959007a38fc4d68363048608ac4dc8281133e37b40b888a3064a1c82140c5eb09ee13d46ff8019198e015c6c0424389e213cc27b892d02a6090c6f6422b800e04840538127134e02c408e861f0b020c7430e857f098615c4305868f049a0184115427989ee13c46a380ad06e604843978d650c3e04742c08127063a269c2b8860b0d1e13cc734821b1c7e37b405788a310ee0c94496422f800e047405381210c3e1604093831d0c3a15fc26185710c161a3c30984f109e613dc4d08075010625644d8821b1c7e02c405789ad045e09e44938c13033238f41768a2318ba378c266889884f315c4305868f0b02089c4ce8d33104108be4d385810ae208bc113899d1a661ffc4118325100908be309861f09e213cc4938c131c7a0bb45118ded1115086e27b84f51a41001e05683730c3a182c117807b04360dd41ac844b000e27bc4bd89f508da118c05683730afe15c4203831e800f0dd410d8359089608bc03880a700de02b41b984f109e61cbc13c8007057637fc1408975136626dc6f689ad08da245c4938cc4800f0dd410d8359089608bc038801b003e001c734895712d6259c23680c50df21e2c744400784f20dd4397821b06b2112c1178071014e006c00f801d00de02b417882811366267c6f689ad06c611b41ce8ec70ece001c73c428181d6) (ReplayFast.packedGroup 6 0xa042278180884315042d98bab075a2e920c0c401084a150c0c08a6d0e59060621081810a75109653d8c7301a2035c394840d15950a0e35d856905050dfe52e831508ba001c094828101d229c422785d516060dfc1f3800d086e28dc50743e7800e17544ef437f960a29f457e8ab713f22bf40e68aec8503051c4fb424381a2035c567417f960e29fc55c8aff161627e2003c3150baa1aec31c868508ba1444006800709ca3a92006c3d30aba33b40178a70800f297400383150baa1aec342845d080227542da86390a22135405c80e914e210dc522800d09ca12b41d5817f0a723b4456b417f916e233c47483d70ee5003605c85d50d7618e421b8a45147616d42124007862a175435d86850c722974198845d0a2215a405c844f08b202c408f8011094205fc7948007001905fe6cc8f58802315541bf4007880217542aa8a7102fe29bc00880ad198e001c7108dff1296278c00240118baa09ec350869d0d4600441218fbc82ff10dc2ea827b0a221a8434e86a3010216cc4f78fbd119200445098999139d004633b862305ce19ac535801109c60f9a006c45d0ad217542aa8a71086e18e428880b9089e28dc5ff811f141e100453e8aed156e2c141408add16120fcc408803b013a0d8c3ef886d02fe0032507c41f13de2c1c53f8ab9141e2bfa18ac3151496295a02ac3f300a9295e05c82fd1c8e3dbc7ea4a4b81720c541ad82fc948b17542a98a510a8628fc5a54a3b947629ba51fca51148928ee06880d71582175c56749f981a600122dac07f13f114664fc808300f629f218ac31502ae175428c811f14ae3a9228cca77062a055c2ea8daf14ba126c51d85691502117408f8bc50ade15dc542825b033a23842da851911bd27562278bff13aa292c2eb8b0514fa2adc03d8a3e9503155413d85d30d5e196c1bfc261190a12b218aca7714ba19dc2ea869f147615a418a837f07a6157401581e7085e11747d98a84862b18e41988bc5025215c422c83150c450dfe51d85d51502047c79884270cee1a7c22c8a3b0c722a0408f8bc50ae2188c79880b90162297422e80e90ad229dc2ea81451f660d6c4fb827b053602640bc899b03d600d41d58a8306fe29ea541c5d504f62a0a540c45d147615a434f8a5d0baa2a047de8fb3150a2a1e0458c54950b26f4200844b11692a0e22789d51496175c140883c9497301c4fc8a4b15e50b6e0bc82db053527565ff8af9160e29fc55c89d5147d2a062ea8be104f529ee5378c729067106c2f5c833117a21f444d85eb10a929de31e85d508ba29ce5a1851094e30f145df45b3875e16ca4f9c57713e528de2ea8553146e150c57f4a6f81a2035c56647398cba1ce2536c1cd165929ae27a8cc8945339140778a28938319744e04a679e621aea52eca5d0baa1aec31c81271d85298e01984ac9383021401f89c094bb29742ea8a651ab1297e703877b1825297608e8fbc94b3156c2a981e31f61295e32d89b894a70204212c1610e0e1c2436884250b65290e0408a4293e301fc4f84a2989ca12b24eec9f10106277236dc6db1dc501561dc84fb14520152528c1d3039607445238b20949f00e46078df90e0a09a471c4a3f980e175452780d3147e109c57e4a4f889e001636886dd07e63a440028ce6949b27a44724a4b94f62bd455a8bff141e2bda522ca471489256e4ad8199149313dc3114a478382385c4cd4a45839a075458c4a43876a31ca51fcaf30bae2bfa396cacd16e22df45bb8b1f1522034410783b9039e01e46c9466b8cee188c7e68589047e05ec618453b882e10045bd8a8f07de14ce29988fa83030fac43588fb0a7606045904421804a008404081cd03aa2ca47508a8486ff105c2008f23089e10841bf8acf14ee2b2455d83ef09f623ea1bfc081082e034439683b50cd6009c5408a930e9e13ec7bd837e8e5b03440408b7b163a0ef43964a3d87d623ea210c417080202042108bd8947302040b04a37839a07545774a3583b200d2514c6dd0eae0dfa511c57703fa07d46914a1d847209e250ac3b50f7128461da837a941f034c335486795c62a344338b5a941b15a451d4a0b96d611ac5624a07940e2ed41d98bac940f0ef41d78bb093fb01c403e8aa693f327e403c8081151527e653d807d15ed27b64f68aa300e229ea4fbc9f713f201f403b8a6e93f329f40388aa493ef01e4040807314e5133e25984ce93eb021401a49f19aa6353c55349ef8a6e3fca2f0c5e1163527b603c807314e127ae6788b5e8bc339d459b45df87a612b22afc5e10abe177a43dc87b11cd27a645a84cb11ad27861cf837093bf387c35d40478402011c12e48498baa212442149dd80ea2a9215cc80f0baa106c15c49db878200d24ecc09d1c85108621088b4815319dc412869f0151274607089d093ab01fc0418b0c93a30b540664055841601524e6c4f90455272603a807b14dd271e037815e93833ecc036483d902209a441e49bf812a31524dec80f04d220ea4dcc6bb0d723bc45e249b5813a35aa4d9c0791d9d26b61e284851353038c25642e385c63c9a4d3c641055e188a4cdc99b134e074c0e28b3a934f266c59981c91695266e0e381d503a22cd2228c2d108a1266606b8c94932f3b541e98cf49327346400c4003846a000a4c8c1230d15263e4c783ef07d62a6a4c7cba707e62a724c3caab081a2d7a4c2cab3081e))))) (q (q (q (ReplayFast.packedGroup 6 0x2914212857b0bae1572008c0b9008a175471982c506e2113c1f48c931b560a045f3845d08be3d8420086a900c2384432a8011148a27bc2bdcb8316da2ed45d88ba915b6034c0418e8a8aef034406b8ad08abb261c5b24515966e14545af454180be05b409443e788ba0f9a29dc56f0d2914964f889dc8a3302540468d9c808b01142524221838e2cfa10cc80f065221720bdc37118b62932022c04506e2316c2718a4c82030b6c14d817b04b9011625281010baa23cc07484ad19de0eac2ef82c508be11741b886770baa004413f8d510442385478187cf0ba6184c7088123043201144f78b4915b62ed45c18b11038e3b4a136c263131e1cba12dc98f1f210406252845f06e20404343856f0d52384467285d511e603a42ef84ad19de0eac16287a904b5098e5468a9f0bae2a7212dc45f1aa202e40918127148a0ffc0068a3b18e504061b885d511e603a42ef84a5095a33bc22f8a71058a1ea405c8101029a05440938123001a0ffc6a88a3b04da098c19d8d39037a266c12d426387fe28ec0068e15148a098c12d426d8f9e1ce2131c207037a08c44f7826d16d9096e52984248203175447980e90bbe049c091800d06e20ffc25280b9095a33bc1628d5102021acc1ae835b06aa06f4419842482030b146a884a51c220404354834f0ade15f472b4219858a004413f822104321f3c2e9835d04c6096c0a981bb01c63c7a288c855116e226c3ce880689bf0cdc482444b91d62db221bc5d509e613c462c8892886b078c679442595b22ba45a3891116fd107e20d88b487ff2c3c57d4063855a188a001c0d300050106020806287cf049c200404987c201221c0c15507ce056218bc5710afe0ffa0bac78f070205d2086c317021a264a1f3c0e31049064645a819111c9000e1618002874f266c368437f87a6255c2ad4371800e129218aca3f14a22c540e78b4a858b00cc6d442b98b56142a149c1e712c90a0e2b78fde84b733bc12d4281878a0e9a13fcd411b2e12b212dc6771eea10dc6008524841f07cc4bd405583e23922003c0b90baa001c02a8e4505fa366c32e835b09ca048c4dc420d909e0c8c40b40a9908e132c4214055800e02a4272805519de366a104cac716de0b1c59c4055941a001c07680a909ca177c351813b0172175435d8e331b36004431c803307960f9c0cd81231e622f1470d828100a906762ba8f988153001c0b680a901da02e42ea86bb0ad2067432d8d910a1a09ec12d8e9b0412387c7988bc504fe26e41158c11190e04e409781210506083c41e820d100e200c16287f8841f2b0c5a78ae116c22a2c58b89fd041e26d2141c5d504f6217442485bb11be0ae4393844a84b7001c2ea86bb0ad20674286827b0876196c250816b0c7219dc05c82091c3e2f1413f895b0ae2321c0f588f502f2137a104c123000d067600385d50d7615a431c80ed093602e42ef8d9b1e6a004401983ab079633bc1f3819b0246067402ac0b9089e048402a89ef041106762ea86bb178a15dc141856f1e6202e431c8a450ad2113c4f7841f10ba0a04453862d06ba3ecc12d81210c86067433387db0f563e54149832310250a4e54b8b7317120bdc002428386aa10d2104cb2d16fa08245b14055952a2e445928b87169e01ec02a428193de217415c8b1916a20a845a540a9800e04d409b85d50d76048c0588bc51372321c79340078152001c05c826181c6391418a82fc82eb006421f8370815302e400380a90902040400380e3015212042ef80a9000e1204071869d0d4602c4705814d08be02e435085111e4619dc2ea8a71095a098435d8ea5086e00cc1d58569050629140ba82df015e15c46e38bc482eb0aec668861f052605d44f985ad104d05d60ba837f13e227bc29d417584b227bc42482b90bf5040607185df095a00cc1e58a5f02ea004c412810082eb3ae431e81968203004c0ba80cd0cba0ba2054c101000e038c33b80b90baa109422e80a914be3dd422f84590162146441240a981c60f4c71e81e30aba18f4054843b0501109608080070cee02e42ea8daf08be116422e84250a33121c35d856907ce256a212c0b90baa04046d7842508ba297c058800701c6382c32e8c8705d2313c5318d88862b032c2564101800e038c2ea845d02020c541e9845f016220942428a7319d90c5600389ad086e117479185d50d7615a4080835d029627bc2ea827b137a2d745b4410188ba001c2ea81010942121c357856f0af60c5435785d30baa109c35d89b90ad2049c5408a848203001c4d680b108b2117c22e80e30cee12b40668ea50cba3dbc5dc857b0af20dc43118df5020205644e085188a772df45cd8b2d168a2d8c06b87e68a33175435d8d970ad22a12288c3cb13510c5620383ff00be10ba003c0070cee02e42ea83150d3a1a8422e845f08b203a453886bb0ad2381c4ad852f07cd112e225887c862b03a418a8007017217542888157023e1aec4dc85690cb6298c0cd451188ba001c2ea83151b5e109462586ba884b0f4c63643e798960f4c52c431588ba001c05c85d508be116418a437f93de2c3218ac69f0cee0a04532895a85031a7c33b84f10c4605d435d85690b4e064a0c0ceb91b122922003c0b9000e28a418a400d8b6a1462003c5d5000e00345338426801b001c18a8a5d0baa1174074812914e20dfc1f3800d028e02e421b84210252) (q (ReplayFast.packedGroup 6 0x293448a88d7066e0e3c472838909922334473880f06be193c2cd86330b862f021c7ca4d11ca0cdc1c4880f06523fac1afc35f10b90e26030810302510e0642d832910190cde19b8371817a0d7e05c88c2867323943c188a0866f1ad448a84e714d22e5c472867f119a235c21c8627119a228442e864912c10cce441877f11410c56473889f016a2202189c0ad07e60fac4a542e781960d5c17343018fe61ccc5ef42778d76290213ac3cf1e1106be06581af05cd09c613a82770069092e337864d19ba320a0cdcbd11245018e2e1859d03e2376c300874b0bfa3362006c063001a175419c827b062612841af8ce51e52066c46483010fde092c00685d509423ca44f782708337018c19c8331062a12042ea800d04f60c8428686b306ae066a18ac11f02460c4c1af824b06290c4e2ea800d00c60ce418943059dc635b472a4063860a092c2ea86bb1f920f9c093845d00c50c560aa84850a490c4e2aa82a5190a12ba182c3051f920932182c24b060a1ddc2004305801a175403087a50aaa368a16ec65b0d55092e2ea8857001908fe11f824b0b110b6e5ee8e5485970d8c1d6839c85731d7c1ce42b18e061c143778ca91aee0302156c09d1d4d0a6e04e8906850732a47564271883e2ed2136c07d120509862db869884b719c47d5424381b224b211dc0d1126107ae0e18d6e8377070c78c418b87ba3fda0c0c4e3111d05fe2dd823a82f30354369410180f209c2052c5b10315028e2c38e0280d329e41058ade801f28745ab400d801e049c091811f056203bc2ea8d511c8a09841828e4705fa336c0e081e103b62f6c21d835f08ba117c7918d99001a0ffc449895d080209b465480690596055c23e852d0842263c366853301a22b6a034c6750ae61614717833a808b0b74422400f824e003a009c8e709b6235a007c00f08ba011408f810106be004c7f38063931e27a445e40138246047c0228101001e0d7c22f8ce508ba128421d80e90baa02e419880b1131e018c32f847f0906121c52c801280c7263c343856f0b5e323467286750baa188c4ad80630a6234d42a981dd0a5e11f42428157067a1442031c25b01960a6c0bc81eb006a01a4542400f8202047c7f3824d024601140c0828319ca0404074811f066e305c007865f08fe120c795898f002714cc0bf400f808a0604141811f00c60cdc7ad8013014a028c0078c17001a03a415284af1e5600cc1e2895d07fe12641368a3b02a21b740368c2d074e265c0dd418182461a0c0748f2b008a175400683710302322419b8315182e319c51d8e4f18e5060633a84de80c7048c0c08c8d008a047c031828301d23cac12d41818246047c0c0809f19a6018a0c0c11f0baa3ef435c4101808a03a420083cb08ba12ba022c5d5008a109a031c4871fce175460b8641066e018c15640458baa2a1c199811f0a4e175422e853b0d76048c2bb8457071e0e2402280b90162032c2438481015e0c4c0808242808b0ccc08f85270876117c22e838f0baa14ec35d8123016202e41c483cf008a055423f847d08f2366418982db067614bc18f82b90aa60602199c3cf0a150ab660b847b0c820adc19982ad0c46274c4104045808a263450b8a0101a60e02031c6b70cee3ef404f8c1708f6334c03145778ae6160c2034527879e142c1af87ee8a1703a4257445789ca310a202ccff1d6612621c4c153090205621c0c9551376293c4b8437f96ae2b141608b4c837f148c0df43718cb61ae218aca4706290d7e2ea80070d710c7e2d8819d080d0ba601e85f085bb211c264884a850733941e584051f7109fe26c88d684c7381c67982e8848705640aa82dd06bd08be25980f8841b0ca419188a88337239c40788a108ae220a0bfcb1116da2edc56d8aeb176201fc402417b8f923842008c5d506e200440bd8d9f04fd05ee252817b00220dc46cf87c91c963844293812102f70dc400887c91c22117c22e844f19fa0a0424d85d5033615bc2ba86ad191e0d5405c82fd045e0fa41bf85ad17ce10042d88a45082e3cd419d8129028a05ec4f78045041a05fc5c68b8904863a2a117c01106e21f247088d9f08be11742ea8263132207ec62d811f02aa08bc542426386e200443e480b9033615bc35683551b3e11742f58ea5131d066e05c8011063e11742ea837119fa117c1c08c4f1b3e098c14182c5137a066c2bd431f80220dc435680b907120dc40088cfd08ba175422f8381189e0d544f786870f92367c18f85ea87030f4c285855284c70dc400887c91b3e11742ea8123017202c408f83810aee0bf41314577811608bc03683e1080d098e1b880110f92384422e8cfd0baa36ac12dc3ff04c625742bb825a845f0f3c117457b899a112c4084527823a0552292c98515622aca255c07701062aaa022c04513d905ee451889d0a4e227a008c011023a05ec074838909563c84292417b894a138c2bd817a83030abc0c0457b823e00422adc2af03c63622292c3cb08010e9e50383a6815302a4425420d909e0834432437f87a60dfc2ad81e31dc9101620085ad19ca10141ee83908a2b05dc0db40118022129221bc51516d9109665b88e487133a9422e8400808b01fc4e44011808a0dc422783e90cee17541628e3301720044352813d029e05441aa835d183a09fc21b852501d2117422f8459016212b42ef8a710c4633bc1c483ff05b6) (ReplayFast.packedGroup 6 0x18bc435873710e102de21d83071ab602dc2e186450f821fd43f987f10f321b242248435105224a40f884eb08ee1cdc47f44358f821fc436487f30f3219145e485350e6e206a05bc43b0cbe0c1c6ad85c30c8a1ad419d87c114661fd43f887a10d92112431e80b7062610d45f38427083e2e4a21ac531086a2f542e1847f103a2f0223fc8ff125616447c144498ce611fc48d8829124a0f6c0f884e911650f8627288e6831716fc27583db0ce6166c0f88055096a378205bc5471982381c774405f887618f41c585a917ce381405b8ceb07a600d423e805f031615dc20383e1089102d605e86270c5a02d448780b910e502d6314862d0bee189427284d5060e19d4628843b0a3621d443880b50b8622ac2b48801097621ac29e87c08a3719d4279839b860e0cca178c39b09d619cc21c83db0f8e146c6f0876b05e2158a0c9c2e503251546649814f19f914ee3768e548a6b166c34045338b721b2a031c32300c514be21d8fb4806300c44d3425d8062097211fc031047d14b60188dca808f00c402344f7806225ca27ac0310bb913ce01887fa89e300c441342178062085a249c03111e902be01880ae88b700c4604444980622eba20ac0311e2d0ffe018845a848300c412042b580620ad21f1c0311c190bbe01882ee86eb00c4606431780621622189c0310c450bde3238414859b0d8c1ce42b990720d1444042a5870a0652129c6631409092e125880a845b0ffc3eb422981a224ca0d7c357035d06c62e881b0841b0b343e6418381b22182061c0d50185043e1e38876815b166c1ba405388aa22ea018c0530ae2182c2248053006202b41b9857f021e02541e78552821f0834087818300a602b41b986130af215c418b85ed049a251c41586b4841b014c2b8860b04521124106422980a626fc018420d821e060c02980ad06e613c427b8317049a02e409181211bb23334189881b033221ac10685328307014c056812103060fcc189849312a5060e05683730afe15c4018805301da3cac090840702463334305868f0172376468e81e31ac621ac40d820d13c9029e15c86c680a702b41b9803100a60c5c1e78bbd187e03a47704053830608a402980a7006214bc29d422980a6060c1898534830713dc27a8053014e02c400c80b9021e14c40938057199a13dc27881990c1615c43478d5b0aa22462053c4f109e608b2029c031015a13dc27a82a5089e014c1e78183136e029c0588019006e38b44a883f3009e1b7465487570e0a08a40538168845302b401180d106ee262c1b1860514a9060e0298d0f0659014e01882a501d2113c05684f109e613dc27a8183136e26c46b18d0f07a634744af83b507d614b474381c103c6267c4d1899d0162006401b8229126e34bc00282f700a508a609380571a66206a0c1c44f015a0dcc27984f709ea060c7278a5b016202e400c8037045225443dc836304a62952114c5710c16049c02b868f0ade28b20c1c4f109e6358c1e98d1d1d0e07040f180b907c60c4c2c08571045202b427888fb103621ac49f82f70306290c4e543e3821e15c430581270d1e2932152c031054a344c68e83e30f3e296a1f1c0ad07d60f8a2b7cccd1ab514d627884f311f614d447e40318c3200c46284555812e1a9a299c9ab015a0dcc27884f31a62154451685331201154e0908e728aa302b44e284fb145914ee39581288a5f09d463b452d814e26c404189a0845b02f4116448f877e3c720c9c48f1c2100462cf8192801b0034008439383920e4a293c3fb1d650afe14d8ae684130afc1048ad305862cf2110c1d504410b06774822a857f082416082bf157d14962918d2c8a03140442e451181ce38a2204c383081102d643a884d016a214a285c1db1831140617a8882883f107c471442f89ce10ba261c11509850c0631a830089bf09a441a44158b7214dc43143e58b7e0e6c3b787ab082a1f741f2424b84d220da0fec4eb049506c60fe81b085e308e4692405b97aa1cdc0c6805a859318cc2c785b70591016e2d8805a84271e64316858d0a72084c17842c989ba2f02143c287059112ee2d484ba866b0cd425c44c39b2a086c1a886970406311225dc38b0c7a064a257cb9515aa11ac5cb43358ce60cd2018c6130061121e298817d1dd111fe3178c9d0d0111e633c843d0cc1117e319896088af173413985f288a726f4471419b8686066c3e5442f922a2e5a001c0750005108645088e7068620ea1ffc4bb098500c6305861f0c3a17ba014c031005210ba1f3c5510a9e00d218dc3c919fd081601d803d14e90126100804882eb370c18d820502e90f761e6895e874f0b0446342eb8c22186c175438f922e109a12ec6411bb906c60d8825c80bb017404c43378c8a2f1c33441ed98a207b419b838f1c3e2f1479885010b16168446688d711ce237c40788b511c6193c338843909d20f642db87af199607bc3f8883b1df202e444188f110b90e3e6288e1f178a3cc4280858b0b42233446b88a111ce237c40788b511c60f6427481f10f5d0cde68581ed18a2387c5e285010aea10f426180f10172228446f885d08a6203a0f6c3371a160cdc0f681050f7e3a5c0c841ed866e0e3c47288e709aa07b4407859b0b863bca0f6c4d511ce170c19b838f11ca07b445a85991de50e3e47288a106720c9c40780b903da06421c4c7bf03210d7e26588b4866f))) (q (ReplayFast.packedGroup 6 0x70463980d101b22b145b3809f0efa18245ad844b0a1e28f21c6cb4d001e2bec1128b65010207a40048119038231cc06880d9158a26b45b34225969a07a40048119001e2bec0f0802b006600bc5fc81c112ee2d6c2258e2d1b4a0fa41fe85d50ad6208c2e68e4b155601cc1128efd17760d84232837900a61d545b386cd090a0344562422596da2d7c21b83630a8a1eb41bc411b823a2b8a08ccb6d077a0ee45b2897716b500265a6800f15f62a3403c81e916da07040c28b6700120ee4086c77d16b500260e08b4d001e2bec5468079001231cc57d80d101b22b145b3814f05a2052c04f8b6b1c262aac2088b5e8013003c57d8a8d00f2078458d802b006600bc5fc8b3702e207a45b681c116ae0434555811b158a053409f8ae3007606145b382250efa2d6c22581190dba1b6438886fb1cea0a7460b844f001208ba112c3b907662d6c3f68b5e830b03641df8c72823707040158033005e2fe40f481e116362cdc0b8800f15f62a345ab810d155601e45b680d1058e046c5b38d3b0dea03140da811f88d62b8c0a38b6a823703445ab8a8d00f207a45b6802b006600bc5fc8b3703c2070458d877d16b60ee463886cd0dea1c3c0da8f1b15c6047c2664119951a00ec03c8e90821b01e459b8b6d007208e474086e90e36373c0d382bb058e144c21b8ac50d1a2d9c06c863e801f00ac019802f17f22cdc0f0810d025a0464097811b15562a34266800e821b048c5a98ae30706078458d802b006600bc5fc8b3702e207a45b68121151a0894266803b071a06146ad8307127a1e4c38083610dbe043449d81391555061614e80b9030a208438684b11d5d0e365a98ce518b630dc4578dde871326245b5438385e22b1404e8337822e2b8a117cae3045e2daa178c11715c60bc40998aab02462d4c09a8b5706120cdc16f8291166e096411c8830866f04d45ab811715c604cc5558e11026e18ec19b8b6a85e304d4178809f01be02ec188813707121092178c0b9022e048c5a9831905e10cde09081231f922a345a984b300e20c2407d87010dd639b411882b985722372187c47b0569095e1e8895e84a300cc0e083a106c2339a07fc12516a5010e0218f0b0a3e33c40a280ff1b920e7a034c06916d9055e0ab81551c96094412b82ee85830fbc6b4804e837f12cc01d8bea82b704745b380d9151a01e40b0870519520cdc0ad8b6b07062aac01c8ee31d2210441f48b5b084e2d7c11584330a3d056e5468b6701b201e40b0870519521c0c3778143028e05245628aab16ae056c01c8b4d1d2208ec5ad815d88ca11b44f5415b951a2d9c06c807902c21c14654830f0c82056c0a38aab0072013408f82b30999056e5ab833716ce036403c81610e0a32a438186e502ba2dac1c18aab02b600e44938ee31d023a44118841107d22cdc5ad842716be0b540eb81bf05810e0e3838787027e2b1449a846b16be0ac41f4891e866f2d9c06c807902c21c146548b6507763b9c0c18aab028e04fc505430f823e03fc0818b5301ce02ec178cc5b067108fe08e8a8c83f301cc0a68aaa830f0edc1d88b5b16be0d946bd409b83d22fc2034c3e903ce00cc0348b5b07d6061a034c1e707d200cc04d806909f20e5422e8b6703ce07a45a680d703c62c6c0ee8b37038207e4546807918ea01a44e68b5e83f33564093820716a60a840c241879e122d9204dc1e703d22d340e0802f005600cc389809b07ce061c017845d1e55061e0f381e9169a035c0e0802b16ce10c45b283bb01021b3a04dc7150f16035c1ca822b089e2d7c22e809b16ce007c24f846d08d22b14080c14d16d501a60f381e31636077459b8171038200bc015815d030e0624103829d1ab201a4546409b88ba31d45b3406980d2082c1ee83cd00960a4c01a8215099a2bec59b8b4d023e035c5718101182e02ec562801501360b0c1c6850307d21b64397410180f20704025845d16ce31d45af81f918660eec1f7810083f3147c2a6842b07d23e42034c3dd079a012c5788b1300f204242668b1b023e01a401a82151646035c4888abd182e1174598894d07760ec45978b2b1afa147a084c1e718f9041e064866309461252051c0a3065e0bc2051c107061e028a083c299020e3292051c32f0146317c2d8867b02122f2c11f839a8213018419781f91abe028c6178c5f0b6219ec084833700322fec11f838318d6100c307838e866f041c08483370032178c204439b865e028c03081f91abe30bc62f878505320cdc2f18cfa866f350405d430f83f20cbc03087911abd05fe0f7826902fd0bc60818dc285d70fbc7c842e7803e0582142cc99097d096e184876c836b027416380be835f01e4639419b846e37ea05bc43b0c72124a05ac65305e1017e27288e7016a13942708c51016e21741cd88d70c7210ec33a866306260a1426a83070f821fd43f887450ad2203c0f883230602376c46f842100be339445a86b90b3a3e9c12d88e0816f18e43a140b5817a230c1f08645017210ec05a84e109ca135418385c3016e1f043f987f10f321d1436486b50672066c18781f5086a09cc22b85a50b9a0f4429883370cce0bcc280849b035e0b9c0658357036a125c2ac8e7d05d6260221ac30706721f043f886c911ca2de4471430f8ce6212c41688471baa0a2419285650ac21a6c187419b8f821fc436487f30f3219140cd88731792) (q (ReplayFast.packedGroup 6 0x113c27c837a803b03446aa400f85e22b140208b6b026204ec09e8ae315562d5c01e800f0dce1bf412d812316a5003e1788ac500822dac09d813115c604f45ab800f00d22cdc00e8b6701da2aac11c84651cda12ac74a8b64803b0b1c555823908ca035423681b516be1bdc37a871f0dd639b400e84ab03562d942898df280d3003c23282f1158a01045b5813d02762aac00480690202005c0d881771936097c1d48b5f08da2d9c07689bf024a00d45b28519083d0406004816b00d208c400782f1158a01045b5813115c6027409d8aab027a00241d5810116ce03542368b5f07860f1c1e08b6516da12ac73686e90de63c4c78e80bf169a073c15d850b1636288c12f410180822dac09d80c280d301045b5813b155604045b38069079e0f1409c4125879e049209ccb5f024b10345b2410180822dac0988ae305e22b1404e813d16ae002406a81010dea0e9c05f8b4d057606dc6888203192621ea080c00f08ca0bc4562846d16be03fc5b680d500822dac0988ae3013a04f45ab813b1556002408083c316ca12ac69d8b1b02e604940eb4101813a04f40988101036e049615d88ef017e046637886fd09ce12c41744101802e080c1d28c93036621ea07fc3c70a4a148c5f9400f80822dac0988ae305e22b1407f8b67001e18845b2400f85e22b140208b6b02622b8c04e80ff16ce1b8437a87630dd604ec555803d0012003c1d583d107920f0c5ad8b5f06c60b343618513086e05bc0dc82311caa0462007c04116d602541788ac502622b8c04e80ff16ce1b84378842907d2003a07fc04116d604ec07f4041801201045b380ed02022aac0438c3d1daa2d94086c40b16bd0406032804116ce03fe03480c3879e0f142ae4069801205aa020c11715c60bc4562846b01aa0484546803b1af10026061804115c60024017c15b15f500260208ae3047e00bc00482c5090a2b1406180d300d1030e020833680d300bc162847d16d61214562846500822b8c57d807904760514555840f16ca01e40158033181e3c341584041805e00240158033008201a40618afb05e22b140698121151a00ec07f8c010f520c7207fc46508fa1bfc2598b6a818701041f4800901ae030c7c88a8c818701a402080f1001201840938b53186e030c05c8d5b1b8612ec0cc8b1b05422172061c9591ba21092034c04107d200240e08b6701b601a456282f115f603fc546815701861c1c40f8b5b12ee2d941dd8c7281ff0bc47c88afa81870bc457d815710a101a60048b6700820fa40348afb097a002404e82f3118e0b0c59b81dd19ad01a604e80db001e1bc406083a708d601a2007cca90dfa04845468ee3155604ec007406982022d5a020c04115f6030c54680790012035c0e08c7315f600ac0198c0f0e0a32a421480690e5d030e061800900822bec06b802f05e607040198e2d16ca020451c87091dba2d6c1158cf10a3e11f42a58cd6818700240208afb01ae03c4017803316d612cc14288f9038200cc7168b65083a1064639404180120bc41c18ac500822aac09d813916ae0e9c37886fd0232003e1c180f1001d010600482f1158a034c1c181c1005600cc0908a8d00822dac09e8b57074e1bc437a8ca91c8210a4771806988322d92020c02b0066103c034402f80122d7c0178ae300822bec1788ac5013a043437886fd01862a3407f813b027a2aac5ab803d024a096c5a940ff96be00bc571804115f600241788ac5013a04340618a8d0de21bf45b584b3045e04e45ab812501f60c245a940c380122d7c0208afb005e2b8c1788ac501a6030c5b5803b1311030e0048b5f00822bec0178ae305e22b1407f82f3038204ec09e8aab06fe01c420680c316ca3a3c5b3410d85e22b1406983a701822d5c2388101827a2daa020c0ff16be00ac019804115561034034c42916c901060208a8d00f200bc00480d715c62d7c0e08c731f220ecc03440418012035c07f8b5f038200cc7168b65075e0204639402f81fe00ac082802f151a01040fd8a4c805f2d7c080822515f6056c01783f3021908960968131044908ee0048ac505e60dfc3f0410182862dac5af813f08222aaa07fcb5f01fe0404571813f028608961c48aaa82030bc457d800901ae0fa40e08157020107e63d48b5a82030bc457d8f91151a3a145ad897716ca103420581011555055e07882f115f6020403c81f916ca2a345b583f70966130446b40ff87d22d7c0048a01158a034c07f8afb005e2b8c1128b6b1f222014546808102ae2d92112c00907d22b140698afb005e2b8c1128aab013a05445ab84bd074d089656280731d522b140e0846508da2d9c4ac844f1d1611745ad402f95f62b1400482f3005e00cc0ad822516d6051c0a48aab06fe01cc3f084650959089657d800901a611c41128aab028a2d5c25e823a844b01cc6e682b1047d03fe5af8225155603fc5718131071310445b540ff844a2aac56283e916be002404e803d045e04f45ab83a70de232a437e8ee304b603fc546422f955600f40048ac501a60e22112c009158a034c5af82f3027604e40968b6b06fe2b8c238809d018a1bc437e800f02330484546400f95c600ec1174009838200bc0158033169a2fe40f081e9001e2bec0048119044a0e341c7843716ca020463980d101b22b145b3809f0efa18242258f610a1e14ac490438f96ca02040f4811903c2) (ReplayFast.packedGroup 6 0xabc01883ff1289030e04f80cd1e4e0c3a04cc3af18e501061dd80db0d9d00be1598e06801f324c140400b8df21bbc3c5870305ce3a22004c00f15f60024005815b15c5002e0058aab01862d940078afb005e2a3403c8099195200245b38041158a034404e872f07d2247c5af8cbd1afd030e0178099195200245b38041158a003c57d80c315c6219c0ae8620818700245b383bb001e2bec0178a8d00f20104562800b1556051c5b5846b030500be01780c316c900be0058aab005e11940048b6700822b142368b5f19e22d6c04c8755123e3afc1f4836108aa1c82061c02f08ca002c555800916ce0104562846b16d6392c118815116ae051c571800f15f603440408161024e1c0c5a981ed0e9a0c243488348805f030c37c878b00122d9c0078afb00822b14068802f15c618845b2897716b60edc744402f801200ba061c041158a003c0788afa81330104562800f15f61bc404c80c301e30a6c08d40c38de2030c5ab8041158a03c41638b3701321c140048b67001e2bec068800b155628042368b5f1c96093c12a80f714722d9207bc2ef123d03c60048b67001e2bec0208ac501a2002c555801d023e0312061c00916ce0104562800b1556003c57d814502a22b8c1218b6a8133003c57d8a8d00f21c1402081228013002c555800901322d940748c3c8133003c57d808100822b14068800b155602645b5814702a22b8c5ab809d04522d343be81611cee1c141638ca9166e219c10681270632388c5a94099882e0104562800f15f60264571811d151a25bc1f788b508ca1ea4200409981d2003c57d8041158a034404c8a8d111a3e4423283ed03f102660058aab00120262032cdb1053501060058aab001205345b580dd008230f45b280650133021476a810c80cb002c555813f15c6003c0208afb01ba002461e8b65151a0fbc3978ca9051d01060058aab027e2b8c0078afb16ce03640328b6500820bac546404196ce01945b283bb0082002c555814d001e2bec0c1846502f6049c0f640658082002c555814d16d6003c57d80dd0012022c01a83ab07862d7c029c469030501060058aab029a2dac0078afb01ba052c004806f010201e401a8b65151a0f0c1e883c916be2d6c234836308aa014c46183e91ab2392c213812701721dec7a0400b80162b8c08e800f15f6002c571809902922dac0a08ac501a237343828ca9008201cc5468039081e3a44027806516ca10445ad83e9079e2d7c22e8483080902660058ae3020601040078afb00e62d5c08e8a8d02c61c0c38286e51952395403282310c761082032c11d0f522a345ad80391d2101060058ae3005f003c017400b81322b140078afb01a201cc08c800f01322b1457d80d100e6057c0058099158a027401e80f703e60ba4032829d001e2bec0688041067a01cc38187050e121bbc387829b003a171c32b843905760a2c06186570b8e049439d40c3801e2bec118800913fe27ec4888b37184e06dc0eb872502de2c6c4c18cb10c520622032c00f15f6026456280d100e60464004800f15f6010404c8ac501e201940aa80c3020233a45a6800b0b8e027419e803d00e60ba407b83db03e608c40078afb001227fc4fd8e7712222cdc613851503ae1c8c58d874505fe07fc2c5821106420a8411387fc82331bf474e410185760d6c08c801c8187003c04c8ac515f603440398465055902660208065001e2bec0048a01013e026406c80d716ce2d3430482e305a2114423d80c306263014155821e8133026460b800f15f601040a78b6b081e2d9406e80f100120c446e68705195210445af83c3006a0a14048824d13662a3204cc041029e2dac19e800b01e2003c57d844f1d2e373425987030e0a1bec3ca80b901f6133c2688fe310dd0106005823101e201940078afb001228045ab815902a608e459b8099169a035c02040998326027c4e882d5091206f415a8be51b7901060078afb00e603c4032815902a6002c5ab8239166e0104381874d0df608c40048b4d013203ec2588101019613940db820310f5040670884e705761a441a34099801e2bec03980f100ca05640a9800b16ae08e459b80410e0a32a406e803d00120c245a98101130631cc1d58035024e026454681871d222d9c5ad805f0f510106007804115f50496232819f034231c436183ab07320d841d08b5e82030adc70382070446396c546400b801e2bec44b800b158a034437287031b99002e005800f15f6225c3728703140204040928b4d041a04c45b3813981b23732098c09f0c1217941718312824b1b94381800f1e6e2bea080c00b001e2bec44b86e50e0603c4039806502b20106020809f001e2bec4e8848110a22d9a005c065001609641ab80090202394c5a641239e722b12080c00f15f6225c37287031e6d01a6161801c8017003c57d88970dca1c0c080800f15f601cc44b800b166e01a437482bb0dca1c0c3888123024a0a7432080b90bc21a2c428804516ce3f243be8eb708950496073800905f5048e0048dd680d3003c57d88970dca1c0c03980690566040679b8b4c80d30aec0348ac505862d34073890c80d30aec0078afb01ba2434020cb4d01ae057a005cb37001e2bec44b86e50e0601cc0af800f15f6225c37486f3003a2b1438d889916361d5c00480210046036406b81a516ce2d340b7800b0efa0acc60b819716b6)))) (q (q (ReplayFast.packedGroup 6 0x38442328041073a0a74159876113861c3c0e781888193288401080930112023c4d289631282043c51283bb019206ba087c40f144e1204206810999e2287a064c0250112258c04989a500de2884002892f1c221194020864105560f8c2068a1e8083305c227897480471c3c65484e90a4e3acc4a083e90ffd00160118a1b00820b64167800513ae0aec49784ef09d613a404f83ff182e36e414e89c3038635d2011c04105a22864070800513ae008c51282bb09de13b427584e9076e027c06481c3039207144e18a2b13ce36e4227837b0eb61d4c38f875f035a08e44b18293078e287c1ce8469029a289a020c023144a280c15d84ef09d600144eb81c70352199451587170e061c6465480dd0192286c1e68109134a045c0908995128201040f381e313ce39844e14041857613bc275800513ae071c0d4871f0046289401a8ca300de01045104109804204440b489e700de0422066c3cd051a03340f185091d89032615d84ef09d600144eb81a90e321d540118a2509da13a4063c3b7015711541bd40058046289449784ed09d613a416a82df05ca280c055844f07fe286c1db837b0ea61d543af87050cca28ac0028507062610ec0878a1f073a11a45138137029a269409c8962800b008c51282d5140602ac22784e909da0b7c172892f07fe286c1db837b0cca28ac3aa870501ba00844e181cd000a26944e382570f6e2882002c02102422504002826d00de095c51040ab85aa280c0118a25015602be3328a2a81570b9449780c705ca0b7c497860d0192063c05589e7015e077416a81871442020c0978a1b06d2362c0ae4187804628941d8802107a2328c4d2807f025e286c7b983691b160fa41fd89c31bd22502064c0ab13ce0b545018023144a0aec01084ed09d611942458a1f07620e743b3874101922fda055c0cb05ca24bc05580c784ba305a055c2e505be24bc30680ab018e061c0c7ca1f078e21a2063c0c71442020403b81651349031e03780c704ad061e05782d5125e04bc50d84f702bb0a3460b412f804628941d8802109da13ac27480270ed21d3c1ce849d06f5032614e8c16815f077416a8a0305ca0b8416f892f015e07340e8860d0156270c4f3817309ee091c50d80c9021e057450f8263032a0374282812f005a153c13e823d09e20c5c0c78cce8193008c512802109da11940648be91e0e28820aec217188a0dba097cbe9052628842068962825b07646534113890a287c010804f07663b32078c08100fe28844f380db83b223b2057c92f038e07540e689d71456270c16f82e501e1013e27684eb08ca121450f83b30739008e15d892f09de13b427584e901b6013c4d28023182e02bc090844f08ba275c4a08a1b03520fcc38c875506f9008e06d804f134a0aec49784ef09da13ac274802313ae06a438c87550226113c279845d1e6a286c5088a208227032c252402380460a3406d804f134a04dc513809f125e0b940b9825d1e9202e423d844d02660db40c340db8046280c071892f0382071c0ea81cd13ae28ac4e182e5015e0f4c018803508b211ec089404f8576008449784ef09da13ac274804f182e113c22e8a1b015e275c0d487190e2e1d5438182e706f502be16f82e5015d013e0118a0301c60aec010892f09de13ac14e804f0e2e06a44eb82e504ba02e423d82f90e7e1c1c0af808102ba129a027c023053a280c15d80210e79008e49782cf05b2032c05780b90949008649784ef09d6008402789a501b2035c0688a25140625fc01182bb059e0b5416c80af13ae35cc0964023809e2694068897f013e035c50180d9144a008c067892f09da13ac2748e110186384c232844f08ba287c47b8a1a809f045c027812f1406036c0698a2512fe04dc7088a27026612140c3c9630822287a097c12f132905960998962825f013c00d80cf09de13b40908941007604bc0b2897f01aa027451286bd0db23a443be8a1a82cb04844a08135026628644b18c7f121a279c4e1820b129d04be09089410076013c00d8021019e0acc09689c30e221b74026820b0606279a096c4ef09d204ba027c01b004213bc27582bb025a289406a80db12fe280c08b809f059e0b5416c899513ae06a438c8ca9009d04be14e82b3030d013e4978121128200ec0278e9107d20fbc50d8a2107fe0c6c15a412d82ca25fc0698a03057613bc276812d13ae076c0b5811702420f2c1e789951282286c510809d00763e8c756412d804213bc27684eb03521c6438d86e9025e258c0968995013a1afc0cbc03b02422502097c12f007a064e08b8994830f06244e1412f803613bc2768e810d7e286404e812f1329059615d801b004213bc275812b026a04cc4ca8a1912c600f40b289d703521bb474041658266258c09b8a27019624bc16f82e5015e02e44b6840f02bb0f3c510415b807601f4160415780c218dc609815682b3040c2d1415784e607d469541558ce20f6c29941538d6e048a08dc153098e046a0a9c33111861a440b241498baa09ec00484df1011051621c84d903f905062b48c5081770dd405d41318b2605fa093cb4105862dd2092ce751ae22262091c27b1082002208fc3550237040c68141198c5a18a405c8878821b3cf442e410184f6002207bc85905ea21fa078c507062502d60f980b480b31ac460f404980b20122008c63d00320e1400840cd8a12) (q (ReplayFast.packedGroup 6 0x269401082bb0102000c50d804f144a0f2c0028099038202ac4fa89e71c9603bc1248245041101d6002897f013a13bc27686bf0e0a01044d2800512fe28840408f388083000c50d804f144a0f2c51080ed022e26540908941007601d44b18087008200d203ac00512fe0274033404189da13bc002897f022e265404e8121128200ec35f8719144201f40018a1b009e28941e58021005607043668041077a28aa027c04f134a00144bf8075013a064a03ac04f134a009c03a8117032e265203ac00512fe13bc276862a80cf000c50d800512fe008427784ed0d7e1bc420680c10186287a013c00314360014013897e809f288404083bb0006286c002897f009e02041dd8003143600144bf802102c21c0c3af8069143e3acc1f48cf108ca3aa41588067132901a627684eb08da0e72027c44f12ea009e232846d0211000e0018a2509d213b401380c6806335fc6d880828007009c27684e901d2000c51583b906f20dec2278c470061000e074802709da13a41e980030aae0dea018c3eb1441000e01283b5075a288450f800312c6022c1c38a2e800703a45f489e707a600144bf80311412257c501800313ad00c627784eb0122250401889d7046a14ec0d3403181222504002897f0042148c6d98281002e11947608525057608c416d80c4804f1d6c3a9871f0dca009c1d58025076e0ed41dc83ad144a28845158a1f0062279c020808b0122258c4a08e55046208d44eb8db3002e1492020c00512fe13bc27580e91412257c5018be313ad00c601383b914560ed451083b7144a03a45f44027806226943a986ef000a25fc0278a2501d2009c03f808101e201d44f38a2113ae26542aa80691405009e3a7804f144a008401381c10082279c0e881cb1406270c1598c1c808300144bf80210e9e009c0e0804f144a03a401889a50ea61bbc3aa88ed144201044b1808912ca3b541e98a1f1456102c71b81cf144e275c4e18147048a075c4ca82bb003901060278a2501d21d5c36e840d143e010404782ed128102ae49781d1038a074c0e58a0313ae28ac4e18f3302e6141c75b8521055210fc189408388da0b2a03ac07900cf04744a0404f8ea61d3c01889a5009e265401889a50eaa1c14002897f023a23144a0404f8dde00144bf802109de13b414d809d0486119423680bf0d7a289c50f82bb006e00f401d8963128202140368151143206d44eb824517ea279c515807f03a6009a020c74f0eb6008427584e9078a3b540e080270106279c51a8c9f03be275c5018775138500c63a9800512fe13bc2768121022e25044ca803b013a1af2002c02109da13a4002804f1436027c70884650062287c7098a25076e01043ac837a8083027c0028031143e384c512804f08aa286a018c0310266258c0208411144d010609b8031809e286c0338a25076e001427684eb09d238442328031143e0b343b08755015500c60028e11134a00c403f808113ce28841e1810e80630014708848b092211940278a1b00ce28941db89a5004224bc27784e900820a74320803107c6270c1558a03039a1c2c0b34067800a38440278a1b09da13ac2748465090212145138a1f075a0b343b0875506f20fa42088963143e102c13a8a20809f013c5108067027e050c097896280cf03244f3804f1442020c010899500ce289c09b814d029e26944b18a19195e0e8a033c04f1442019c099840f12c5019e03a8a1f009e019c51280c9134a28841dd89e7010600840b387070f0e3a24061c46519e101d6027840b1441019e06489e7009e28840418005125e038c03389a5013e384422e8c171c263c9c23d80c30062287c50189c3075e2662033c04f144200140998138809f03244f380050792037c51280e1134a328c09581c1132a04d40998a1912c608dc03a803d00ce1ba43a8871b02ca275c0ee8a2b009e3842070c0c913ce01fc06f8a2501c60014010892f09de13a404f8e1108ba3c9c23d80c3182e280c14e803103a2058438589c2814f13b427583b1014d037e0708a2b0192279c0e980df134a01fc0c240e181be269406489e7000a24bc089811113ae05a450f817703a2072c50189c301c205cc445852109ea14b20bbc07f000a008427684eb0d8e1d7c1ce84651c2105a61b2851d07f205a2088c1c50221044e06489e701be269403f8005004224bc01283b1143e0d9428e83f902d2275c089816482d33b04291817706d60c5a0b2c4ef09d6069c11982351432052c4b1411180fe008427784eb0222258c0a58a190466069c089c71d02cd044627784eb046a29840d340df8792328c04a812b132a070406f80c913ce13bc2758135026628644b18075046e39b4374871b034e275c0ed83dd015e280a064c0051c2203241e4810f812e037429f8be9006a28d45018a2b0382077c4eb89c30222199451240c9821e03240898465134a2884512815d877602040c14113800a3842064c10f134a03245018a21000a038c1e5811314560a4c09cc9631c221204097c40f144d044e04081d5000a044c708410f8192280c002810f144a0f2c4438ca7025a28ac11081df13ae270c708811189d613a402781130eea1d9a087c09301be0324501810f006a079c057410f879a02ba064ca2101c207940648215197e276c51583cb143e043c4d2840d02c9043e51281e5197e0eac510800509de13b427584e90102) (ReplayFast.packedGroup 6 0x26c3f28b8f172611b41b18f0680a72e640e781c9164e2d041598a5e809b00e462881cd038e2c9c5a0821d0172381a011cb0100fe012c0e8802316e9012e01f8ad5160203447378eca804700e46288a3303a6072c0e28b99164e2d0428382b3004605cc1068e070626015c21f403996022a6403c8c51089e000426a803f15aa03440258b9502520584382814719522ab4773803880973144000845d17162a641f98129160201e401f8ad501a2051c36d8aac807300fc56a8b0101a228c40018aad12d600e40b0870519523b8c02683d70b8e0fd40f7856d0ee2104c1d8846d12e9010e1da83770eaa3a72013c46d009d00060008c5108ba2e2c62d8459089e2e5c580803f15aa02e4013846508e211cc2378b8f006e00fc56a80d102c21c0c38286ef1952010c08e8a991d263a440058da680871c143ca87030df62e5c0018ae7097e12cc267886f123603ec1f8845e804f2c0401f8ad5006e3aa4013811d15cd009e01f8ad51602034454c88c507e60ac2005c2bb007e2b54005845d01722e2c1dc8b9917ea3ccc093400b80162e641dc83bd171622245c9400b857600fc56a8eb717ea049a000c03f095e2e54580803f15aa03440ae800b17261b8414d800115ce047454c88c500f21c14158818319520fa41f983bf004e01345c58b991d0617a42664037810200dc5c9403f80962e5c04f8c51007e010c065848500ca2e3c556840b029604fc5c98b8505ba2b9c74b8275096605d444888ad06822472021c04b02f6010a01fcc51009600fc06587c900873684217403f80ce2c045ca80dd00962e5c708846506e205745c9803700a6060c5c783b7077e2e2c5cc897717d22a6409480430a2200fa01bca3300fe01e40398b5315322ab401b8e4b07ee0ff4120406782562b9c0258b970966019c07e80cb026a22445c282dd123a0d041a288ad1ece211a034c1211531019e09a8133155a04ac0258b9702f638442548b85024205b454c8421081e08c45c9830507d20fcc3018b8a80cb012c5cb841118562e3a025c137009628cc0338b8f00d20194708845b05b2097422c8e0e80cb2c04025806902862b9c0a78b8500ca2e5406c81610e061b940a68aad007a0d9c1d18e8104622d4c5a081e505aa37dc4e84069829a019c5c78069172a2c045ba80d700962ab40a78143170a2b9c1b3823104722d0433280ff173101a65808b7501ae019c5c7804b02862b9c0a68aad06ce08c46158281029e12a42a884211709019e033814315ce038c0258a33013e053c708814d170a0aec556806913a2116c3d48b41053a02e41598b8b04723adc5938b9909f60492034c03d16022dd406b8dfb0336103411c8b531726036c5a0406780962c045ca80d901ba053c7088143029a2e145738aad06ce08dc11c840d16a62d045c982d517d22dd43328b98802b2dd40e68015164d008636e87570041012e580804b00cb01cc0a68aac809712045ca848d171e0ec45808465030500fe5568b0116ea00e4025800903a2035c03f815f1bf61c143838231046a32a439f8b41009a081c2668e0703ae0a7415d82f88067033c069803516ea07840194037807e021401b806c80a70ec402940379ab200dc2d28426806f0214196401596ea28cc0e381d103aa2d045a98b9909ee005401b404f99e22e3a020c07102762ab2019cb2703b62d040b881e9173200cc3e180090382045c0908ae71532133401d807b1cbe1b7436c87111e3606ec5c584f900822b5404e86bd06c20e4422e848f1729010609a8b85046609e40998aac806f1b5c6c580b309ed009e1d883b7171e0d945c5402385ae1482010c363075a0dda00fc017054900161e7896c8007000c50d800508ba03a46238036800b289400280211281001600f8027006e000c50d800512fe149c090811d143e26944ca83b100ca01a2010c01f006e000c50d804b0042270c02081e10045010600f804b0042270c0208003143600144bf892f09de13ac501804f0cca28ac6c58509002e0da41b2855b0b82222c50f8313019a0ec403485210ece275c38f8be2809f007c0018a1b002a362c0574041806e000c50d892f0382008c50181d503a2071c51589e713ae362c00a84f68047039c6dc80a11d6a04a2010c003143600dc1e48021039607344f38a03012e14fa010c0270042008c51583bf0cca280c02087891d1101060018a1b006e0f240108c71127201bc29f89e6804700dc0018a1b000a25fc27784ed09d6008c5018041134a0254072811707ba26544eb809d00761b140f54041804e00dc0018a1b000a25fc010892f00f2029c3f08a1f05760b0c0b489d68047007c0138003143600dc1e4802101ce03ac5048be9134a01bc4f380a702c2287c0118704803f009c01b8003143600144bf8021125e13bc27584e9089e007c4a0804f134a01e402089750fc2058450f8025077e0aec381870505620d9451581690e2e1c3c1f48e8313ae270c0f5818914060a74288404f803e25040c98027000a25fc27784ed013a00ec315401f889e009c002897f023a265400f81211349007e754801f0e6101061d88e1900d100de5108041134a00dc4a080031436013c51283cb000a25fc074845d1b0625ba01bc11d144200144bf8995013a00dc4b1803d00cd00de02089a5000a25fc4ca8a210102000c50d8075006e00ec4a08ea91cee11940848a210082))) (q (ReplayFast.packedGroup 6 0x1f640148599116900ae46681050b9a0d5c7a583e511c100a621e88a111ce20ec21081f3072e217423c88e10f020f543d8401d91ca0d7c25888a10666239c32288e50c4e007427e8be711c214c42de80130d26242c3fa87f3119a1eac3cc805f0876094a00ec33311ca239c450802910760d5c45088e5003a203c193800101720cea014c6450c4e19b42e28979068607cc4078fdd0fe61fc43cc805b11be0f6c274859505fd009e472862718a2172c4a488d70052228401388cd0a1a3efc41d888303e60cfc3258a4d07b6171c05c885d0672043422088b90b361f5446f805b101d009e3248c511292235c01488a111ca189c26588b5004e00ac41d835d0172217419c8289005a13f45f388e10bce062c230880e805b237c00e897d101d00ae05c88a103e6171c47284cb116a135c1ed885d06720a2405a88b911c213f446f40299292235c472866d02060d5464b8fb70406203c42e84cb17a60f6c45a87eb02b212ec41d859711bd009e64888e50c4e252446b86710f8a233432484391986220c145802711be13f45f388e10a6213ac6c687d0804f189c3388649087213a42ca87c70f661e9c1a587bb1076131447040258baa00a2011c201008e105412f402197ce0e2c2d48c23080e0f446d2401f8676356c000401d9f8e055a00dc24b11a5005e31682a2802b10ec083400f8b420162005c0a5014500163ae82128003000400e803f15aa027400a800b000a2e2a005c021007e2b543d48b951afe013a002c00102422a6401d8015007e2b5404e800f1726025401080e507e6005c36e86d90df603e42598b9700362e541e78005006a0104019844f03823a2c05f800b0da1006e0078b930002048454c83f3012a0084072803f15aa03546bf83b708aa2e3c1e180350082094200bc3f3000200fc56a8e911dc6006c03d8aad017e03045a98017027612ba00bc00f1726000401f8ad5079e15540968126802b008400086f119521bf400a8b950f522e2c0908a990076007c74840158de21bf400a80171559007e01f8ad5013a00ec02080f909662e5a00bc03f15aa02740008121153200ec07c84b302762e5a00ac001002a01c40344015807a00fc56a80d50dea1bac378809d0002003c5c9809501ca39b4118801516a62fa45cc8d3b164e077c01a83c907862e2c5c7836300620e4c35f8513168205bc0dc4015807e2b5406a86eb0002003c5c9809501ca3c3c5a0825717320efc0e98e4100d1003e0108001007e2b5400f8ae7001e01bc0498087011a00245568a99002a2e5406a83bb081a2e3c6788b8b002e1bc437a8ca90dd6390402882671cd9005e010801f15ce003c0378001012600240438aad002a2e54016840d171e0e8400b803f15aa0354015809d017e0aec0118e6d1e1e08c40db8b4080470004007808d1532008400f8ae7010e2ab42068b8f19e22e2c10282830dcd005600f8ae70002003c043808d040a2a64556802d004225b43d4844f1716103450a8b8f06c23a7a007c025155a003c2078b96801f00945568077003e2b9c01e8023004200fc56a87a91716003c00a8a991d22359c174400f896200040118025155a008420684e7171e04f40074025800204ec01f8ad5003e2b9c04e8001172e12cc090815b1531008e5ca83bb007e2b5406a801f15ce0004072801515320fbc03e8eab0dba1b8c3c386d10ef2070421180350046113c24f846d0a862e3c1e38b9880472e5454c807d07de105c00f8ae71d5600fc56a86dd0de602740108d7f171e33c45c5840108aa22c2010c001022e008c5c58021172a0edc01f8ad515ce009c5cb802513b1009e01f8ad515ce02740108023171611940008121153200ec5ca803f15aa1b843788ca900823a42012c021172a008c22a8b8a8043008c5c5800118a2113c012847d171e045c0908ae7153200ec1f9804100423a42012c001003a2e5c0118b8b08ca000401f8ad502422a641f9803b013a12cc48440238efa0004034803f00462e5c5ca846500022b5408b81bf15cd008e00a8a99172a1194000801d007e2b5404e803b0dc21bd4375800101ca04ec09e8aad170a01c472a8e81046e2d045a9809303b200d44ed83c9171e10345c9401f822e000200ec11715cd00560908001960231442278037002a119400e8b9300022e2c22e8b95077625d2000c01d172600545808001006e3144227803f15aa03440118b9508fa2e3c1f583630085007600a84651602000401b803918a200fc56a80d10122007c5c58023003a2e5407484a1006a070436386ef023a0afa00fc977007100761db83ad172a11f45c7401598a200545ca845d171603a458080370072113c01f8ad501a2058408e87050e122b9c3aa8765003a0704012801f171e0b4c5c980911db1007e01281c1007e2b5406883c51daa27d40478091155a00245c9836707d609ac211401d960200fc56a80d1006e058438186ef00720474573801d18a200545ca845d17163a14639800b80162e3a00acb01006e00e4628844f00462e2c00a801f077625dc5c9401f807e2b540138178802b008c5c58039002a039c0178b99042a024400f402f83a6073c0e48b53164e2d0410e802e803f008c5c5801501ce07046288039079a0854489808f0012072c593811d0a82017400f8e8280472c0401b803918a200fc56a80d106e6008c5a9808f009601345ba80e700a6) (q (ReplayFast.packedGroup 6 0xe00f858f1142000c0008009004637543f5800f017216e4008880d006e0a9c00a88d907aa0082008c01f0002008c319800f0b1e00c446c87f70021002602480039f8a003a000c0011142000c004803b002e13540818bdb0a020bf401740178012007c313800f014600b42db858f0c8a005c5e04009803e00a46058008805b001c4734003800e239c00f8033001e028c00f88cd002e010442e4001807200d4183801f0b1e16e41ed8001040e00dc00185670fd6375442e4001807a00e401a800f003e0004407803111be00b4107883a805b00b4007803111be13a400f858f0a1a233421c803f1106195c22f403f8ba600ec3544001801e00043fe403d996a007a01cc01f006712c40194035803e12c4183804b006702e465b402d803e239c2dc858f07b6136c019802d006a2de413083590fc60c2c2fe8154806b007c319837110b900b601685f90bea10b425c402d96f20d6401687e280670c1c1b8804a801f01140078fc9119a00cc4a488e6806702e4019864f003e0b2442e40299e8a00a4197801f0996111a014c0a311690006018885f014600a401d804b000100a62c68539006200a403083210072338c27f837302fa100418f841704ca157c3de86c9006900e6190858d0eba1fa401ac681006900c603085b117aa0e2c058818d00a1006e01e8039007e002401d8030801300ec00d800901723e4c0a484c9186900c600d8031001100fe01e8351114100e601e803f06a200e201fc03b007d00f600f8047009a2064023804d01720cf401d803d06ae232c15e828b112901362db833d015a203a023c007008700ec0298c508083193c26c863306b100ce1908032800f1754003400d8baa003201fc5d5007d002e00588e28043175401040058baa001201ec5d5024500ee2ea803c8037175413d4019852e0062003c00700360604020803d00ad001e00d88e3007a015c0038043009e09ec4de8054800f00f402b8d0b065e001a00dc03d192e08c4003c007003500a6313804c800f001c023400d801a00ec0144059821608b202bc0071899015601e800880a702e400e404f8172028a014c27b0037114c004400d807a003200bc219003d0036081834e800f001c32e86590c86007c3138fb70a022384005804f11c5001e32e86590cb6190c30b8607003621fc4688627000e202c006883706a60c8429a87e90e661e6419580f710b211d47c78669002e233c24388d2801b006c32d80071016189c32c88d10cba21fc3038231001a014c19085350fd61fa43d58f43119e167c014832b10b1014e32d80070036014c30b869f0885014e405800106523edc42c40078c2e0cbc003401b8cb6006a006c03d001901463c78406807f00fc08040118b721e8c3d084ff0bb2176c0be841704ca0042027c5b91be100160028152809b001408c404b800a0ce2024c0050849011e0028276808b00145264043800a0112020c005015100fe002883e807b001435d403b800a1ada01cc005114900de002833a806b0014432401985320062019c0051a160ce200fc00511c90076002801e8037001446a400f800a0642006c27b003500161b88004800f0d54682400590ba0034002811f114100160058007001a003c0f882890ce618b44718593000a233462888e1129216e4275853711ae119c1ed86d4800b001c466800d001e238c00e86590b9e164c103832303e20a24339829d0c5a19f432480bd11ae16e41ed84d708720cd40028de101ea03cc46f84ed09de1afc36085290a92152c382879702d6058c26983e90836109c4d7401d8cb2173c2c9832303e20a242718fc1117e36bc19e830d0e921d1c0bf8287105d001e006800f09ca37940198de518a2238c003801c8067143432d832303e20a242e78f2d1f7e0cf418687490e8e0a1c417813111090076019851f0a5d003e0a0880e801b003c0a088e7001a314440788d71142002c19186b911c61fbc67285b704de22d400e88de801f31e4628400d98a231e40828969001e1ae2003c00d000e316a019c463016d00c64018269106100be5c084b315c900b62ff878d097100ae035804880531e6439986311eba005a013c019088a278200dc01b0011008e05c885a800b13a400286d4803b0f640f8828909d218b4322866f00aa37843da84b71871005619180030acd004e7a280a2802333ec030819c801731440058013001e235c45085a10c7219d464881410e6a2f14358880f10ba0c8447383330c5a0a24322829f107617341ab801d00be10ec0658663115600541898499092a0a541e2881504e20c04011801111bd0076466814511c23e9c46f83011029003e450843d001e239c1998fc90f02050439a87d3119a22d41ea8587101e217426e8c3b00c61fd40158420802702f408d400b98a2009c35a801d0206314401386b5003a2394005883b0026168c5264013822a259c261400b91ce191431385c50052220c62987f10d92002c46b81151ba622d45e483211785002e47386270c8a1714014888311ce314c31384cb116a12c43f987990fea1eac322866d07b6004c21d873711be3d0c2cb800b11c1004e00988e718a61fc42e288cd09ce068c53488e11182002e2e4800b101d00a61a68bdb0522233469e810318c23d4440783210b0e166c751827f1781007647388e50666007446b843d1f921e0446683d50b0e30ec26e87f50056) (ReplayFast.packedGroup 3 0xb003e003c0018007001200041ef8d0b1fb60164313832109aa0cf41a882610009000600180090022040c0038001001e007c2c788dd101a16dc00688810ca20e0442d863317a62f0467b87eb067a0ae43d1820300561e6c10d878f0c1e006434488d90a2e2f3446d8373004e32ea008c01b1a35003600180091a7e0032004c0030026003a001c00f0006010c3e98d091e8e0f2433c87d90c1a18544a1802503ee02ea001c03b0006000446e85b71142007c2c7831500220a7419283971baa007477988390fd607d43d587a119160022008c00100460122004c2f711b5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23876 : (runProg 6 (evenMask 217) (s23876,get4 s23876 0) p23876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h48 h64 h74 h78 h79 h96 h103 h110 h112 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4441 u32 32) u48 48) u96 96) u112 112)
  have u66 := (R (R (R (R Z4442 u32 32) u48 48) u96 96) u112 112)
  have u3 := (R (R (R (R Z4443 u32 32) u48 48) u96 96) u112 112)
  have u67 := (R (R (R (R Z4444 u32 32) u48 48) u96 96) u112 112)
  have u39 := (R (R (R (R (R Z5601 u32 32) u48 48) u96 96) u103 103) u112 112)
  have u60 := (R (R (R (R (R Z5635 u32 32) u48 48) u96 96) u112 112) u124 124)
  have good : Claims4 f s23876 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5081 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1065 117),(R Z6492 u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R Z1972 u110 110),(R u57 Z2922 57)⟩,⟨⟨(R u4 Z352 4),(R (R Z5435 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1233 u96 96),Z6795,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2222,(R Z3180 u64 64)⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z5694,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R Z1444 u124 124),(R Z7452 u64 64),(R Z1444 u124 124),(R Z1444 u124 124)⟩,Z2585,Z3446⟩,⟨⟨Z879,Z6202,Z879,Z879⟩,⟨Z1743,(R Z7731 u64 64),Z1743,Z1743⟩,(R u117 Z2748 117),Z3719⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5150 u48 48) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1117,Z6545,Z1117,Z1117⟩,Z2042,(R u121 Z2944 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R (R Z5514 u32 32) u48 48) u96 96) u112 112),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1299,Z6906,Z1299,Z1299⟩,Z2270,Z3245⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R (R Z5838 u48 48) u112 112),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1500,Z7520,Z1500,Z1500⟩,Z2648,Z3531⟩,⟨⟨Z928,Z6302,Z928,Z928⟩,⟨(R (R Z1813 u67 67) u103 103),Z7794,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,(R u117 Z2781 117),Z3778⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5246 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1158,(R Z6597 u64 64),Z1158,Z1158⟩,(R u121 Z2119 121),(R u121 Z2982 121)⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z5609 u32 32) u96 96),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1347,Z7227,Z1347,Z1347⟩,(R Z2345 u110 110),Z3321⟩,⟨⟨(R u79 Z743 79),Z5989,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1566,(R Z7596 u64 64),Z1566,Z1566⟩,(R u60 Z2683 60),Z3586⟩,⟨⟨Z970,Z6358,Z970,Z970⟩,(R u68 Z1848 68),(R u53 Z2819 53),Z3829⟩⟩,⟨⟨⟨(R u78 Z274 78),(R (R Z5347 u32 32) u96 96),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1180,Z6678,Z1180,Z1180⟩,(R u74 Z2182 74),(R u121 Z3040 121)⟩,⟨⟨(R u68 Z580 68),(R (R (R (R Z5633 u32 32) u48 48) u96 96) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1384,Z7337,Z1384,Z1384⟩,(R u79 Z2440 79),Z3378⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z6058,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1659,Z7675,Z1659,Z1659⟩,(R u53 Z2722 53),Z3644⟩,⟨⟨(R u68 Z1010 68),Z6430,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u117 Z1907 117),(R Z2885 u64 64),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5117 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1087,Z6502,Z1087,Z1087⟩,(R Z1976 u110 110),(R u121 Z2931 121)⟩,⟨⟨(R u68 Z366 68),Z5449,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1242 57),Z6821,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2228,Z3206⟩,⟨⟨(R u78 Z633 78),(R (R Z5761 u48 48) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1450,Z7468,Z1450,Z1450⟩,Z2602,Z3472⟩,⟨⟨(R Z888 u2 2),Z6222,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1750,Z7746,Z1750,Z1750⟩,(R u117 Z2752 117),Z3729⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5176 u48 48) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1125,Z6558,Z1125,Z1125⟩,(R (R Z2078 u103 103) u112 112),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u65 Z427 65),Z5530,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,Z6980,Z1316,Z1316⟩,(R (R Z2291 u112 112) u124 124),Z3259⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5845 u48 48) u112 112),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1518,Z7544,Z1518,Z1518⟩,Z2661,Z3545⟩,⟨⟨(R Z941 u3 3),Z6314,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z7817 u64 64),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u117 Z2785 117),Z3787⟩⟩,⟨⟨⟨Z225,(R (R Z5294 u48 48) u112 112),Z225,Z225⟩,⟨Z1163,Z6618,Z1163,Z1163⟩,(R u121 Z2126 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z529,(R (R Z5613 u32 32) u96 96),Z529,Z529⟩,⟨Z1363,Z7240,Z1363,Z1363⟩,(R u46 Z2354 46),Z3331⟩,⟨⟨(R u79 Z747 79),Z6002,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z7632 u64 64),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,Z2695,Z3594⟩,⟨⟨(R u4 Z980 4),Z6374,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u68 Z1857 68),(R u117 Z2833 117),Z3837⟩⟩,⟨⟨⟨(R u79 Z315 79),Z5355,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1186,(R Z6705 u64 64),Z1186,Z1186⟩,Z2194,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R Z5638 u32 32) u96 96),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1389,(R Z7387 u64 64),Z1389,Z1389⟩,(R u57 (R u53 Z2512 53) 57),Z3385⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z6078,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u65 Z1694 65),Z7685,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2729 53),Z3651⟩,⟨⟨(R u68 Z1016 68),Z6454,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z1924,Z2904,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5121 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1094,Z6514,Z1094,Z1094⟩,(R u39 Z1995 39),(R u121 Z2935 121)⟩,⟨⟨(R u68 Z373 68),(R (R Z5481 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1274 121),Z6833,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2235,Z3211⟩,⟨⟨(R u79 Z639 79),(R (R Z5796 u48 48) u112 112),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1473,(R Z7488 u64 64),Z1473,Z1473⟩,Z2611,Z3491⟩,⟨⟨Z908,Z6246,Z908,Z908⟩,⟨(R Z1762 u66 66),Z7757,(R Z1762 u66 66),(R Z1762 u66 66)⟩,(R u53 Z2756 53),Z3737⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5222 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1129,(R Z6567 u64 64),Z1129,Z1129⟩,(R Z2082 u112 112),(R u57 Z2952 57)⟩,⟨⟨(R u78 (R u74 Z473 74) 78),(R (R Z5588 u32 32) u96 96),(R u78 (R u74 Z473 74) 78),(R u78 (R u74 Z473 74) 78)⟩,⟨(R u74 Z1326 74),(R Z7026 u64 64),(R u74 Z1326 74),(R u74 Z1326 74)⟩,Z2295,Z3292⟩,⟨⟨(R u79 Z735 79),Z5954,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u78 Z1536 78),(R Z7560 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2666,Z3563⟩,⟨⟨Z956,Z6326,Z956,Z956⟩,⟨(R u4 Z1827 4),(R Z7832 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2789 117),Z3803⟩⟩,⟨⟨⟨(R Z251 u2 2),Z5330,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1169,Z6634,Z1169,Z1169⟩,(R u46 Z2137 46),(R u57 Z3012 57)⟩,⟨⟨(R u4 Z551 4),(R (R Z5620 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1373,(R Z7247 u64 64),Z1373,Z1373⟩,(R (R u46 (R Z2371 u14 14) 46) u48 48),Z3353⟩,⟨⟨(R u79 Z751 79),Z6022,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u79 Z1593 79),Z7650,(R u79 Z1593 79),(R u79 Z1593 79)⟩,Z2705,Z3620⟩,⟨⟨(R u4 Z987 4),(R Z6398 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u68 Z1863 68),(R u117 Z2845 117),Z3854⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5397 u48 48) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1208 u32 32),Z6719,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2207,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z599,(R (R Z5648 u32 32) u96 96),Z599,Z599⟩,⟨Z1393,(R Z7410 u64 64),Z1393,Z1393⟩,(R u121 (R u117 Z2538 117) 121),Z3424⟩,⟨⟨(R u1 Z814 1),(R Z6100 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,Z7691,Z1706,Z1706⟩,(R u117 Z2738 117),Z3686⟩,⟨⟨(R u53 Z1032 53),Z6470,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u46 Z1941 46),Z2908,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5126 u32 32) u96 96),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1104,Z6533,Z1104,Z1104⟩,(R u39 Z2031 39),(R u121 Z2939 121)⟩,⟨⟨Z384,Z5501,Z384,Z384⟩,⟨(R u121 Z1280 121),(R Z6847 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2241,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z680 78),(R (R Z5817 u48 48) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1496,Z7510,Z1496,Z1496⟩,Z2635,Z3500⟩,⟨⟨(R Z915 u66 66),Z6274,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u39 Z1770 39),(R Z7768 u64 64),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u53 Z2761 53),Z3756⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5239 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1146,Z6578,Z1146,Z1146⟩,(R u57 Z2095 57),(R u121 Z2978 121)⟩,⟨⟨(R u78 (R u74 Z485 74) 78),(R (R Z5593 u32 32) u96 96),(R u78 (R u74 Z485 74) 78),(R u78 (R u74 Z485 74) 78)⟩,⟨Z1336,Z7200,Z1336,Z1336⟩,Z2321,(R (R (R Z3315 u96 96) u112 112) u124 124)⟩,⟨⟨(R u79 Z739 79),Z5974,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u78 Z1546 78),Z7578,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u60 Z2677 60),Z3575⟩,⟨⟨(R Z966 u67 67),(R Z6346 u64 64),(R Z966 u67 67),(R Z966 u67 67)⟩,(R u4 Z1834 4),(R u53 (R u39 Z2809 39) 53),Z3823⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R Z5343 u32 32) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1176,Z6662,Z1176,Z1176⟩,(R u74 Z2166 74),(R u121 Z3036 121)⟩,⟨⟨(R u4 Z564 4),(R (R Z5626 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1377,(R Z7282 u64 64),Z1377,Z1377⟩,Z2413,Z3372⟩,⟨⟨(R u79 Z755 79),Z6042,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1597,Z7661,Z1597,Z1597⟩,(R Z2716 u124 124),Z3637⟩,⟨⟨(R u68 Z1002 68),Z6414,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u53 Z1879 53),(R Z2880 u64 64),Z3861⟩⟩,⟨⟨⟨(R u4 Z345 4),Z5406,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1229 u96 96),(R Z6778 u64 64),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2216,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5680 u48 48) u112 112),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1415 u32 32),Z7432,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2560,Z3430⟩,⟨⟨(R u65 Z851 65),Z6182,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1735 u2 2),Z7707,(R Z1735 u2 2),(R Z1735 u2 2)⟩,(R u117 Z2742 117),Z3696⟩,⟨⟨(R u117 Z1058 117),Z6486,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z1962,(R u57 Z2917 57),(R (R Z5060 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5102 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1067 117),Z6493,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z1973,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z353 4),(R (R (R (R Z5436 u32 32) u48 48) u96 96) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1234 u96 96),Z6800,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2223,Z3197⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z5753,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R Z1445 u96 96) u124 124),Z7461,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,Z2598,Z3469⟩,⟨⟨Z882,Z6206,Z882,Z882⟩,⟨Z1744,(R Z7732 u64 64),Z1744,Z1744⟩,(R u117 Z2749 117),Z3722⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5155,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1119,Z6546,Z1119,Z1119⟩,(R Z2056 u48 48),(R u121 Z2945 121)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z5516 u32 32) u96 96),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1310,Z6934,Z1310,Z1310⟩,Z2272,Z3247⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z5839 u48 48) u112 112),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1505,(R Z7521 u64 64),Z1505,Z1505⟩,Z2649,Z3538⟩,⟨⟨Z935,Z6306,Z935,Z935⟩,⟨(R (R Z1814 u67 67) u103 103),Z7801,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u117 Z2782 117),Z3780⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5251 u48 48) u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1160,Z6602,Z1160,Z1160⟩,(R u121 Z2121 121),Z2999⟩,⟨⟨(R Z517 u3 3),(R (R (R (R Z5610 u32 32) u48 48) u96 96) u112 112),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1349,Z7232,Z1349,Z1349⟩,(R Z2346 u110 110),Z3323⟩,⟨⟨(R u79 Z744 79),Z5990,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1568,Z7602,Z1568,Z1568⟩,(R u60 Z2684 60),Z3589⟩,⟨⟨(R u4 Z973 4),Z6361,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u68 Z1851 68),(R u53 (R u39 Z2820 39) 53),Z3830⟩⟩,⟨⟨⟨(R Z277 u66 66),(R (R Z5348 u32 32) u96 96),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1181,Z6682,Z1181,Z1181⟩,(R Z2183 u110 110),(R u121 Z3041 121)⟩,⟨⟨(R u68 Z581 68),(R (R (R (R Z5634 u32 32) u48 48) u96 96) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1386,(R Z7342 u64 64),Z1386,Z1386⟩,(R u79 Z2443 79),Z3380⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),Z6061,(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u1 Z1663 1),Z7676,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2723 53),Z3645⟩,⟨⟨(R u68 Z1012 68),Z6442,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u117 Z1914 117),Z2895,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5118 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,Z6506,Z1088,Z1088⟩,(R u39 Z1982 39),(R u121 Z2932 121)⟩,⟨⟨(R u68 Z367 68),Z5468,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1248 57),Z6823,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2230,(R Z3207 u110 110)⟩,⟨⟨(R u78 Z635 78),(R (R Z5768 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1461,Z7472,Z1461,Z1461⟩,Z2607,Z3473⟩,⟨⟨Z895,Z6226,Z895,Z895⟩,⟨Z1755,(R Z7747 u64 64),Z1755,Z1755⟩,Z2753,Z3732⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5183,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1126,Z6561,Z1126,Z1126⟩,(R Z2079 u103 103),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R u65 Z428 65),Z5545,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u74 Z1317 74),(R Z6981 u64 64),(R u74 Z1317 74),(R u74 Z1317 74)⟩,(R Z2292 u124 124),Z3260⟩,⟨⟨(R u79 Z732 79),(R (R Z5848 u48 48) u112 112),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u78 Z1532 78),(R Z7551 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2662,Z3547⟩,⟨⟨(R Z942 u3 3),Z6318,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1818,Z7821,Z1818,Z1818⟩,(R u117 Z2786 117),Z3789⟩⟩,⟨⟨⟨Z228,(R (R Z5296 u48 48) u112 112),Z228,Z228⟩,⟨Z1164,Z6622,Z1164,Z1164⟩,(R u121 Z2128 121),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u79 Z538 79),(R (R Z5616 u32 32) u96 96),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1368,Z7241,Z1368,Z1368⟩,(R u46 Z2356 46),Z3341⟩,⟨⟨(R u79 Z748 79),Z6006,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1590,Z7641,Z1590,Z1590⟩,Z2696,Z3596⟩,⟨⟨(R u4 Z982 4),Z6378,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u68 Z1859 68),(R u117 Z2834 117),Z3839⟩⟩,⟨⟨⟨(R u79 Z321 79),(R (R Z5356 u48 48) u112 112),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1189,(R Z6706 u64 64),Z1189,Z1189⟩,Z2196,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u68 Z589 68),(R (R Z5639 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1390,(R Z7397 u64 64),Z1390,Z1390⟩,(R u57 (R u53 Z2518 53) 57),Z3386⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z6082,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u65 Z1698 65),(R Z7686 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2732 53),Z3682⟩,⟨⟨Z1018,Z6458,Z1018,Z1018⟩,(R u46 Z1935 46),Z2905,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5122 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1098,Z6526,Z1098,Z1098⟩,(R u39 Z1998 39),(R u121 Z2936 121)⟩,⟨⟨(R u68 Z377 68),(R (R Z5489 u48 48) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1276 121),Z6837,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2236,(R Z3232 u64 64)⟩,⟨⟨(R u79 Z640 79),(R (R Z5797 u48 48) u112 112),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1474,(R Z7500 u64 64),Z1474,Z1474⟩,Z2613,Z3495⟩,⟨⟨(R Z911 u66 66),Z6250,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R Z1763 u66 66),(R Z7758 u64 64),(R Z1763 u66 66),(R Z1763 u66 66)⟩,(R u53 Z2757 53),Z3741⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5235 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1134,(R Z6568 u64 64),Z1134,Z1134⟩,Z2083,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z476 74),(R (R Z5590 u32 32) u96 96),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u74 Z1328 74),(R Z7035 u64 64),(R u74 Z1328 74),(R u74 Z1328 74)⟩,(R u46 Z2299 46),(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u79 Z736 79),Z5962,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u78 Z1543 78),Z7567,(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2667,Z3566⟩,⟨⟨Z958,Z6330,Z958,Z958⟩,⟨(R u4 Z1828 4),(R Z7841 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2806,Z3805⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),(R (R Z5333 u48 48) u112 112),(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,⟨Z1172,Z6642,Z1172,Z1172⟩,Z2138,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z554 4),(R (R Z5621 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1374,Z7248,Z1374,Z1374⟩,(R (R u46 (R Z2374 u14 14) 46) u48 48),Z3355⟩,⟨⟨(R u79 Z752 79),(R Z6026 u64 64),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1594,(R Z7651 u64 64),Z1594,Z1594⟩,(R Z2713 u124 124),Z3632⟩,⟨⟨(R u4 Z989 4),(R Z6400 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,(R u68 Z1864 68),(R u117 Z2847 117),Z3858⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z5401 u48 48) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1212,Z6725,Z1212,Z1212⟩,Z2208,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z618,(R (R Z5649 u32 32) u96 96),Z618,Z618⟩,⟨Z1394,Z7423,Z1394,Z1394⟩,(R u121 (R u117 Z2544 117) 121),Z3425⟩,⟨⟨(R u65 Z840 65),Z6170,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z7695,Z1712,Z1712⟩,(R u117 Z2739 117),Z3690⟩,⟨⟨(R u53 Z1038 53),Z6473,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u46 Z1942 46),Z2909,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z5131 u48 48) u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1113,Z6537,Z1113,Z1113⟩,(R u39 Z2033 39),(R u121 Z2941 121)⟩,⟨⟨Z387,(R (R Z5509 u32 32) u96 96),Z387,Z387⟩,⟨Z1282,(R Z6862 u64 64),Z1282,Z1282⟩,Z2242,Z3237⟩,⟨⟨(R u78 Z681 78),(R (R Z5821 u48 48) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1497,(R Z7511 u64 64),Z1497,Z1497⟩,Z2639,Z3501⟩,⟨⟨(R Z916 u66 66),Z6286,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u39 Z1782 39),Z7785,(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R u53 Z2762 53),Z3763⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R (R Z5240 u32 32) u48 48) u96 96) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1151,Z6581,Z1151,Z1151⟩,(R u121 Z2112 121),(R u121 Z2979 121)⟩,⟨⟨(R u74 (R Z490 u66 66) 74),(R (R Z5594 u32 32) u96 96),(R u74 (R Z490 u66 66) 74),(R u74 (R Z490 u66 66) 74)⟩,⟨Z1341,Z7204,Z1341,Z1341⟩,Z2334,(R (R (R Z3316 u96 96) u112 112) u124 124)⟩,⟨⟨(R u79 Z740 79),Z5978,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R Z1548 u96 96),Z7586,(R Z1548 u96 96),(R Z1548 u96 96)⟩,Z2679,Z3577⟩,⟨⟨(R Z967 u67 67),(R Z6348 u64 64),(R Z967 u67 67),(R Z967 u67 67)⟩,(R u4 Z1836 4),(R u53 Z2810 53),Z3826⟩⟩,⟨⟨⟨Z264,(R (R Z5344 u32 32) u96 96),Z264,Z264⟩,⟨Z1177,Z6666,Z1177,Z1177⟩,(R u74 Z2171 74),(R u121 Z3037 121)⟩,⟨⟨(R u4 Z566 4),(R (R Z5627 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1378,(R Z7292 u64 64),Z1378,Z1378⟩,(R u39 Z2415 39),Z3373⟩,⟨⟨(R u79 Z756 79),Z6046,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u79 Z1598 79),(R Z7666 u64 64),(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R Z2717 u124 124),Z3639⟩,⟨⟨(R u68 Z1004 68),Z6418,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u53 (R u39 Z1885 39) 53),(R Z2881 u64 64),Z3862⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z5418 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1230 u96 96),Z6781,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2219,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z5687 u48 48) u112 112),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1441 u96 96),(R Z7433 u64 64),(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2576,Z3441⟩,⟨⟨(R u65 Z854 65),Z6186,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1736 u2 2),Z7710,(R Z1736 u2 2),(R Z1736 u2 2)⟩,(R u117 Z2744 117),Z3707⟩,⟨⟨(R u117 Z1059 117),(R Z6489 u64 64),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z1963,(R u57 Z2918 57),Z5073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5105,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1069 117),Z6497,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R Z1974 u110 110),(R u57 Z2929 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z5439 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1235,Z6804,Z1235,Z1235⟩,Z2224,Z3199⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5755,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R Z1446 u96 96) u124 124),Z7462,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2599,Z3470⟩,⟨⟨(R Z885 u2 2),Z6210,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1746,(R Z7740 u64 64),Z1746,Z1746⟩,(R u117 Z2750 117),Z3725⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5165 u48 48) u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1123,Z6549,Z1123,Z1123⟩,Z2072,Z2946⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z5519 u32 32) u96 96),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1311 u10 10),Z6940,(R Z1311 u10 10),(R Z1311 u10 10)⟩,(R (R Z2289 u112 112) u124 124),Z3256⟩,⟨⟨(R u78 Z692 78),(R (R Z5841 u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1507,Z7525,Z1507,Z1507⟩,Z2658,Z3539⟩,⟨⟨(R Z938 u3 3),Z6309,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R Z1815 u67 67),Z7806,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u117 Z2783 117),Z3784⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5270 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1161,Z6606,Z1161,Z1161⟩,(R u121 Z2123 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R Z5611 u32 32) u96 96),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1353,(R Z7237 u64 64),Z1353,Z1353⟩,Z2347,Z3325⟩,⟨⟨(R u79 Z745 79),Z5994,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1571,Z7621,Z1571,Z1571⟩,Z2689,Z3591⟩,⟨⟨(R u4 Z976 4),Z6362,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u68 Z1853 68),(R u53 Z2821 53),Z3833⟩⟩,⟨⟨⟨Z281,(R (R Z5350 u32 32) u96 96),Z281,Z281⟩,⟨Z1182,(R Z6685 u64 64),Z1182,Z1182⟩,Z2189,(R u60 Z3072 60)⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R (R (R (R Z5636 u32 32) u48 48) u96 96) u112 112),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1387,(R Z7352 u64 64),Z1387,Z1387⟩,(R u79 Z2446 79),Z3382⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),Z6070,(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u65 Z1689 65),(R Z7677 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2725 53),Z3647⟩,⟨⟨(R u68 Z1013 68),Z6450,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u117 Z1917 117),Z2901,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z5119 u32 32) u96 96),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1090,Z6510,Z1090,Z1090⟩,(R u39 Z1984 39),(R u121 Z2933 121)⟩,⟨⟨(R u68 Z371 68),(R (R Z5474 u48 48) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1265 121),(R Z6828 u64 64),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2233,(R Z3208 u110 110)⟩,⟨⟨(R u79 Z637 79),(R (R Z5769 u48 48) u112 112),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1469,Z7477,Z1469,Z1469⟩,Z2608,Z3488⟩,⟨⟨Z897,(R Z6232 u64 64),Z897,Z897⟩,⟨(R Z1760 u66 66),Z7752,(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u53 Z2754 53),Z3733⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5201 u48 48) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1127,Z6562,Z1127,Z1127⟩,(R (R Z2080 u103 103) u112 112),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u74 Z470 74),(R (R Z5559 u48 48) u112 112),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u74 Z1320 74),(R Z7000 u64 64),(R u74 Z1320 74),(R u74 Z1320 74)⟩,(R (R Z2293 u112 112) u124 124),Z3261⟩,⟨⟨(R u79 Z733 79),Z5855,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1533,Z7555,Z1533,Z1533⟩,Z2663,Z3548⟩,⟨⟨(R Z943 u3 3),Z6322,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u4 Z1822 4),(R Z7822 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2787 117),Z3794⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R Z5320 u48 48) u112 112),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1165,(R Z6626 u64 64),Z1165,Z1165⟩,Z2131,(R u57 Z3010 57)⟩,⟨⟨(R Z543 u67 67),(R (R (R (R Z5618 u32 32) u48 48) u96 96) u112 112),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1369,Z7242,Z1369,Z1369⟩,(R u46 Z2365 46),Z3351⟩,⟨⟨(R u79 Z749 79),Z6010,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u79 Z1591 79),(R Z7642 u64 64),(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2699,Z3606⟩,⟨⟨(R u4 Z984 4),Z6382,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u68 Z1860 68),(R u117 Z2836 117),Z3840⟩⟩,⟨⟨⟨(R (R Z330 u67 67) u103 103),Z5357,(R (R Z330 u67 67) u103 103),(R (R Z330 u67 67) u103 103)⟩,⟨(R Z1203 u32 32),(R Z6710 u64 64),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2198,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z590 68),(R (R Z5641 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1391,Z7405,Z1391,Z1391⟩,(R u57 (R u53 Z2524 53) 57),Z3388⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z6094,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u65 Z1700 65),(R Z7687 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u53 Z2736 53),Z3683⟩,⟨⟨Z1023,Z6462,Z1023,Z1023⟩,Z1937,Z2906,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5123 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,(R Z6530 u64 64),Z1101,Z1101⟩,(R u39 Z2003 39),(R u121 Z2937 121)⟩,⟨⟨(R u68 Z378 68),(R (R Z5493 u48 48) u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1277 121),Z6842,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2238,(R Z3233 u64 64)⟩,⟨⟨(R u79 Z641 79),(R (R Z5801 u48 48) u112 112),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1485,Z7501,Z1485,Z1485⟩,Z2623,Z3496⟩,⟨⟨(R Z913 u66 66),Z6253,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R Z1764 u66 66),(R Z7762 u64 64),(R Z1764 u66 66),(R Z1764 u66 66)⟩,(R u53 Z2758 53),Z3743⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z5237 u32 32) u96 96),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1135,Z6570,Z1135,Z1135⟩,(R u57 Z2086 57),(R u57 Z2955 57)⟩,⟨⟨(R u78 (R u74 Z478 74) 78),(R (R (R (R Z5591 u32 32) u48 48) u96 96) u112 112),(R u78 (R u74 Z478 74) 78),(R u78 (R u74 Z478 74) 78)⟩,⟨(R u74 Z1330 74),Z7190,(R u74 Z1330 74),(R u74 Z1330 74)⟩,(R u46 Z2302 46),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u79 Z737 79),Z5966,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1544,Z7576,Z1544,Z1544⟩,(R u60 Z2668 60),Z3570⟩,⟨⟨Z961,Z6338,Z961,Z961⟩,⟨(R u4 Z1831 4),(R Z7842 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2807 53),Z3806⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R (R Z5340 u32 32) u96 96),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1174,Z6646,Z1174,Z1174⟩,(R u46 Z2147 46),(R u57 Z3014 57)⟩,⟨⟨(R u4 Z555 4),(R (R Z5623 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1375,(R Z7256 u64 64),Z1375,Z1375⟩,Z2401,Z3357⟩,⟨⟨(R u79 Z753 79),(R Z6028 u64 64),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u79 Z1595 79),Z7658,(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R Z2714 u124 124),Z3633⟩,⟨⟨(R u4 Z990 4),Z6406,(R u4 Z990 4),(R u4 Z990 4)⟩,Z1871,Z2859,Z3859⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z5402 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1215,(R Z6730 u64 64),Z1215,Z1215⟩,Z2210,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z619,Z5663,Z619,Z619⟩,⟨(R u60 Z1398 60),Z7426,(R u60 Z1398 60),(R u60 Z1398 60)⟩,(R u121 (R u117 Z2550 117) 121),Z3427⟩,⟨⟨(R u65 Z845 65),Z6174,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,(R Z7696 u64 64),Z1729,Z1729⟩,(R u117 Z2740 117),Z3691⟩,⟨⟨(R u117 Z1053 117),Z6474,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u46 Z1944 46),(R u57 Z2914 57),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z5134,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1114,Z6538,Z1114,Z1114⟩,(R u39 Z2034 39),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5512 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R Z6873 u64 64),Z1288,Z1288⟩,(R u60 Z2245 60),Z3243⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R Z5822 u48 48) u112 112),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1498,Z7514,Z1498,Z1498⟩,Z2645,Z3503⟩,⟨⟨Z917,Z6294,Z917,Z917⟩,⟨(R Z1789 u3 3),Z7788,(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u53 Z2763 53),Z3775⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5241 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1156,Z6582,Z1156,Z1156⟩,(R u121 Z2115 121),(R u121 Z2980 121)⟩,⟨⟨Z493,(R (R Z5596 u32 32) u96 96),Z493,Z493⟩,⟨Z1344,(R Z7214 u64 64),Z1344,Z1344⟩,(R Z2342 u110 110),Z3317⟩,⟨⟨(R u79 Z741 79),Z5982,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1553,Z7588,Z1553,Z1553⟩,(R u60 Z2680 60),Z3581⟩,⟨⟨(R Z968 u67 67),Z6350,(R Z968 u67 67),(R Z968 u67 67)⟩,(R u4 Z1837 4),(R u53 Z2817 53),Z3827⟩⟩,⟨⟨⟨(R u78 Z268 78),(R (R (R (R Z5345 u32 32) u48 48) u96 96) u112 112),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1178,(R Z6670 u64 64),Z1178,Z1178⟩,(R u74 Z2177 74),(R u121 Z3038 121)⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R Z5631 u32 32) u96 96),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1379,Z7301,Z1379,Z1379⟩,(R u39 Z2418 39),Z3375⟩,⟨⟨Z758,Z6050,Z758,Z758⟩,⟨(R u79 Z1599 79),Z7671,(R u79 Z1599 79),(R u79 Z1599 79)⟩,(R Z2718 u124 124),Z3641⟩,⟨⟨(R u68 Z1006 68),Z6422,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u117 Z1903 117),(R Z2883 u64 64),Z3863⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z5431 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1231,Z6787,Z1231,Z1231⟩,Z2220,Z3158⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z5688 u48 48) u112 112),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R Z1442 u96 96) u124 124),Z7438,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,Z2581,Z3443⟩,⟨⟨Z864,Z6190,Z864,Z864⟩,⟨(R Z1737 u2 2),Z7721,(R Z1737 u2 2),(R Z1737 u2 2)⟩,(R u117 Z2745 117),Z3716⟩,⟨⟨(R u117 Z1062 117),(R Z6490 u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z1966,(R u57 Z2920 57),(R (R Z5075 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5115 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,Z6498,Z1076,Z1076⟩,(R Z1975 u110 110),(R u121 Z2930 121)⟩,⟨⟨(R u68 Z365 68),(R (R Z5441 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1239 57),(R Z6805 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2225,(R Z3205 u110 110)⟩,⟨⟨(R u78 Z631 78),Z5756,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1447,Z7466,Z1447,Z1447⟩,Z2601,Z3471⟩,⟨⟨(R Z887 u2 2),Z6214,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1749,Z7742,Z1749,Z1749⟩,(R u117 Z2751 117),Z3727⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z5167,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1124,Z6557,Z1124,Z1124⟩,(R (R Z2077 u103 103) u112 112),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u65 Z424 65),(R (R Z5525 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1313 u10 10),Z6976,(R Z1313 u10 10),(R Z1313 u10 10)⟩,(R Z2290 u112 112),Z3258⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R (R Z5843 u48 48) u112 112),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1509,(R Z7530 u64 64),Z1509,Z1509⟩,Z2660,Z3540⟩,⟨⟨(R Z940 u3 3),Z6310,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z7807 u64 64),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,(R u117 Z2784 117),Z3786⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5285 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1162,Z6610,Z1162,Z1162⟩,(R u121 Z2125 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u79 Z525 79),(R (R Z5612 u32 32) u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1358,Z7238,Z1358,Z1358⟩,(R u46 Z2353 46),Z3327⟩,⟨⟨(R u79 Z746 79),Z5998,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z7622 u64 64),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,Z2693,Z3593⟩,⟨⟨(R u4 Z978 4),Z6370,(R u4 Z978 4),(R u4 Z978 4)⟩,(R u68 Z1854 68),(R u53 (R u39 Z2822 39) 53),Z3835⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z5353,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨Z1183,(R Z6686 u64 64),Z1183,Z1183⟩,Z2191,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R (R (R Z5637 u32 32) u48 48) u96 96) u112 112),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1388,(R Z7361 u64 64),Z1388,Z1388⟩,(R (R Z2448 u103 103) u112 112),Z3384⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),Z6074,(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨(R u65 Z1692 65),(R Z7681 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2726 53),Z3649⟩,⟨⟨(R u68 Z1015 68),Z6453,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z1919 u103 103),Z2902,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5120 u32 32) u48 48) u96 96) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1093,Z6513,Z1093,Z1093⟩,(R u39 Z1986 39),(R u121 Z2934 121)⟩,⟨⟨(R u68 Z372 68),Z5476,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),Z6831,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2234,(R Z3209 u110 110)⟩,⟨⟨(R u79 Z638 79),(R (R Z5772 u48 48) u112 112),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1472,(R Z7478 u64 64),Z1472,Z1472⟩,Z2610,Z3489⟩,⟨⟨Z899,Z6234,Z899,Z899⟩,⟨(R Z1761 u66 66),(R Z7753 u64 64),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u53 Z2755 53),Z3735⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5209 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1128,(R Z6565 u64 64),Z1128,Z1128⟩,(R (R Z2081 u103 103) u112 112),(R u57 Z2951 57)⟩,⟨⟨(R u78 (R u74 Z472 74) 78),(R (R Z5568 u48 48) u112 112),(R u78 (R u74 Z472 74) 78),(R u78 (R u74 Z472 74) 78)⟩,⟨(R u74 Z1322 74),(R Z7021 u64 64),(R u74 Z1322 74),(R u74 Z1322 74)⟩,(R (R Z2294 u112 112) u124 124),Z3263⟩,⟨⟨(R u79 Z734 79),Z5914,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u78 Z1534 78),(R Z7556 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2665,Z3550⟩,⟨⟨Z948,Z6325,Z948,Z948⟩,⟨(R u4 Z1825 4),(R Z7831 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2788 117),Z3801⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z5327 u32 32) u96 96),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1167,Z6630,Z1167,Z1167⟩,Z2136,(R u57 Z3011 57)⟩,⟨⟨Z546,(R (R Z5619 u32 32) u96 96),Z546,Z546⟩,⟨Z1370,Z7246,Z1370,Z1370⟩,(R (R u46 (R Z2370 u14 14) 46) u48 48),Z3352⟩,⟨⟨(R u79 Z750 79),Z6018,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1592,Z7646,Z1592,Z1592⟩,Z2704,Z3613⟩,⟨⟨(R u4 Z986 4),Z6394,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u68 Z1862 68),(R u117 Z2843 117),Z3841⟩⟩,⟨⟨⟨Z334,(R (R Z5390 u48 48) u112 112),Z334,Z334⟩,⟨(R Z1207 u32 32),Z6716,(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2202,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z592 68),(R (R Z5645 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1392,Z7409,Z1392,Z1392⟩,(R u57 (R u53 Z2525 53) 57),Z3422⟩,⟨⟨Z811,(R Z6098 u64 64),Z811,Z811⟩,⟨(R u65 Z1703 65),Z7688,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2737 117),Z3684⟩,⟨⟨(R u53 Z1027 53),Z6466,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u46 Z1939 46),Z2907,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5125 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,(R Z6532 u64 64),Z1103,Z1103⟩,Z2030,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z379 68),Z5494,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),Z6846,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2239,(R Z3234 u64 64)⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z5802,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1495,Z7506,Z1495,Z1495⟩,Z2634,Z3498⟩,⟨⟨(R Z914 u66 66),Z6262,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1765,(R Z7767 u64 64),Z1765,Z1765⟩,(R u53 Z2760 53),Z3745⟩⟩,⟨⟨⟨Z175,(R (R Z5238 u32 32) u96 96),Z175,Z175⟩,⟨Z1137,Z6574,Z1137,Z1137⟩,(R u57 Z2089 57),(R u121 Z2977 121)⟩,⟨⟨(R u78 (R u74 Z479 74) 78),(R (R Z5592 u32 32) u96 96),(R u78 (R u74 Z479 74) 78),(R u78 (R u74 Z479 74) 78)⟩,⟨(R u74 Z1331 74),Z7196,(R u74 Z1331 74),(R u74 Z1331 74)⟩,Z2308,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u79 Z738 79),Z5970,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u78 Z1545 78),(R Z7577 u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u60 Z2671 60),Z3574⟩,⟨⟨(R Z964 u67 67),Z6342,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u4 Z1833 4),(R Z7852 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2808 53),Z3808⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R Z5342 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1175,Z6654,Z1175,Z1175⟩,(R Z2160 u10 10),(R u57 Z3015 57)⟩,⟨⟨(R u4 Z563 4),(R (R (R (R Z5625 u32 32) u48 48) u96 96) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1376,Z7281,Z1376,Z1376⟩,(R u39 Z2412 39),Z3359⟩,⟨⟨(R u79 Z754 79),Z6034,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u79 Z1596 79),(R Z7659 u64 64),(R u79 Z1596 79),(R u79 Z1596 79)⟩,Z2715,Z3635⟩,⟨⟨(R u68 Z999 68),Z6409,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u53 (R u39 Z1874 39) 53),Z2878,Z3860⟩⟩,⟨⟨⟨(R u4 Z341 4),Z5403,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1218,Z6753,Z1218,Z1218⟩,Z2212,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5665 u48 48) u112 112),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u60 Z1410 60),Z7428,(R u60 Z1410 60),(R u60 Z1410 60)⟩,(R u121 (R u117 Z2551 117) 121),Z3428⟩,⟨⟨(R u65 Z849 65),Z6178,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1734 u2 2),Z7706,(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R u117 Z2741 117),Z3692⟩,⟨⟨(R u117 Z1056 117),Z6482,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1954,(R u57 Z2916 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z5136,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1115,Z6541,Z1115,Z1115⟩,(R u39 Z2040 39),(R u121 Z2943 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z5513 u32 32) u96 96),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1290,(R Z6883 u64 64),Z1290,Z1290⟩,(R Z2264 u48 48),Z3244⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z5823,(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1499,Z7516,Z1499,Z1499⟩,Z2646,Z3505⟩,⟨⟨Z922,Z6298,Z922,Z922⟩,⟨Z1805,(R Z7790 u64 64),Z1805,Z1805⟩,(R u117 Z2780 117),Z3776⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5245 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1157,Z6590,Z1157,Z1157⟩,(R u121 Z2117 121),(R u121 Z2981 121)⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z5608 u32 32) u96 96),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1346,Z7217,Z1346,Z1346⟩,(R Z2344 u110 110),Z3319⟩,⟨⟨(R u79 Z742 79),Z5986,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1564,Z7595,Z1564,Z1564⟩,(R u60 Z2681 60),Z3583⟩,⟨⟨(R Z969 u67 67),Z6354,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u4 Z1838 4),(R u53 (R u39 Z2818 39) 53),Z3828⟩⟩,⟨⟨⟨(R u78 Z269 78),(R (R Z5346 u32 32) u96 96),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1179,Z6677,Z1179,Z1179⟩,(R u74 Z2178 74),(R u121 Z3039 121)⟩,⟨⟨(R u68 Z577 68),(R (R (R (R Z5632 u32 32) u48 48) u96 96) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1381,(R Z7319 u64 64),Z1381,Z1381⟩,Z2439,Z3376⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z6054,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1601 u96 96),(R Z7672 u64 64),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u53 Z2721 53),Z3642⟩,⟨⟨(R u68 Z1008 68),Z6426,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u117 Z1905 117),(R Z2884 u64 64),Z3866⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R Z5434 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1232 u96 96),Z6791,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2221,(R u46 Z3178 46)⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R (R Z5691 u48 48) u112 112),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R (R Z1443 u96 96) u124 124),Z7442,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z2582,Z3445⟩,⟨⟨Z869,Z6193,Z869,Z869⟩,⟨(R Z1738 u2 2),(R Z7722 u64 64),(R Z1738 u2 2),(R Z1738 u2 2)⟩,(R u117 Z2747 117),Z3718⟩,⟨⟨(R u117 Z1064 117),(R Z6491 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z1971 u110 110),(R u57 Z2921 57),Z5078⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23876 ok23876)
