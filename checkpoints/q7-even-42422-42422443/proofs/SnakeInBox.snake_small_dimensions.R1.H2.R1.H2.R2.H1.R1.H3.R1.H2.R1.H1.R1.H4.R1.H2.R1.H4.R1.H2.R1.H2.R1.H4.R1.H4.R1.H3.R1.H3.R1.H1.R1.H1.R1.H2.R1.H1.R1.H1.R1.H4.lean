import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s25463 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 13825064965) (lf 155659) (lf 155659)) (node (lf 33538393350187) (lf 16107044918) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192777) (lf 6936804512115580141582) (lf 62128917192777) (lf 62128917192777)) (node (lf 13872496543863466164280) (lf 127555966140476) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 918813498284261508) (lf 138546787041308) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1482805) (lf 125359358771296) (lf 1482805) (lf 1482805)) (node (lf 103971162662587912732344344) (lf 990900779605344276) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3326231)) (node (node (lf 84022336846697872777953286) (lf 98959670804510) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466222637210) (lf 12617277500) (lf 104466222637210) (lf 104466222637210)) (node (lf 108203214782563847118798886) (lf 7969714100451206758426) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375445)) (node (node (lf 53328528777241) (lf 11543167020) (lf 53328528777241) (lf 53328528777241)) (node (lf 127007486189767) (lf 96766418878476) (lf 127007486189767) (lf 127007486189767)) (node (lf 7449731119) (lf 990899680899006496) (lf 7449731119) (lf 7449731119)) (lf 3441023))) (node (node (node (lf 7158066364012550996100) (lf 16643981317) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 126456320278586) (lf 103915460010125) (lf 103915460010125)) (node (lf 8855378520966094717072) (lf 127552879132686) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1024123) (lf 14765555780) (lf 1024123) (lf 1024123))) (node (node (lf 1187857) (lf 16912449564) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 139654083887216) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810587) (lf 990876590483390486) (lf 1810587) (lf 1810587)) (lf 3440941)) (node (node (lf 3825475609) (lf 688158) (lf 3825475609) (lf 3825475609)) (node (lf 139100906021037) (lf 5903624713299868942348) (lf 139100906021037) (lf 139100906021037)) (node (lf 66527500754985) (lf 7010609509406131847194) (lf 66527500754985) (lf 66527500754985)) (lf 3375457)) (node (node (lf 12013854883) (lf 9298167914032467279916) (lf 12013854883) (lf 12013854883)) (node (lf 7047159881) (lf 114358605185036) (lf 7047159881) (lf 7047159881)) (node (lf 811059) (lf 7674638258362913259556) (lf 811059) (lf 811059)) (lf 138547391594524))) (node (node (node (lf 1368199) (lf 1117018060839911524) (lf 1368199) (lf 1368199)) (node (lf 104465417232550) (lf 113263388508236) (lf 104465417232550) (lf 104465417232550)) (node (lf 12544308434414017740820) (lf 84672327663636) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1720444884832075838)) (node (node (lf 11879456909) (lf 1144027563506122780) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 1117005965339295822) (lf 34638307581975) (lf 34638307581975)) (node (lf 139653010866382) (lf 7674638250666331865110) (lf 139653010866382) (lf 139653010866382)) (lf 3424567)) (node (node (lf 12550627475) (lf 113255335444510) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672815) (lf 82472767504396) (lf 69823216672815) (lf 69823216672815)) (node (lf 136905372803241) (lf 114359544709146) (lf 136905372803241) (lf 136905372803241)) (lf 3457387)) (node (node (lf 56628540203047) (lf 7600977388355065577518) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920104460) (lf 6936651389728249266190) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8389566549) (lf 7674674293757002055728) (lf 8389566549) (lf 8389566549)) (lf 918833288956182580))) (node (node (node (lf 1646745) (lf 123151745007644) (lf 1646745) (lf 1646745)) (node (lf 797232803100295312) (lf 138552290541646) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134471) (lf 91269397528596) (lf 14430134471) (lf 14430134471)) (lf 3244301)) (node (node (lf 12013723795) (lf 1135032458745249820) (lf 12013723795) (lf 12013723795)) (node (lf 136351858458792) (lf 9298194958719975735382) (lf 136351858458792) (lf 136351858458792)) (node (lf 827491) (lf 107762206408726) (lf 827491) (lf 827491)) (lf 3227973)) (node (node (lf 18144022454287) (lf 1080987063388209182) (lf 18144022454287) (lf 18144022454287)) (node (lf 1613893) (lf 7231844329804901122060) (lf 1613893) (lf 1613893)) (node (lf 2072805) (lf 96767761055776) (lf 2072805) (lf 2072805)) (lf 3449251)) (node (node (lf 7046832169) (lf 139650057355316) (lf 7046832169) (lf 7046832169)) (node (lf 100949364581849158054887438) (lf 6789122473134578204686) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523800679) (lf 103366441533496) (lf 8523800679) (lf 8523800679)) (lf 126452763508790)))) (node (node (node (node (lf 548883) (lf 1089620) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 1144026463994478646) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595533) (lf 7969849201842958352398) (lf 132505178595533) (lf 132505178595533)) (node (lf 136905775456441) (lf 990906279982137406) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 43432789811215) (lf 1008908577555300380) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339638464533) (lf 138553498501216) (lf 31339638464533) (lf 31339638464533)) (node (lf 136904298930391) (lf 118757188632596) (lf 136904298930391) (lf 136904298930391)) (lf 3408159)) (node (node (lf 963853893275631750) (lf 442398) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064504365) (lf 14496325720) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108608413863) (lf 7010501423015074758682) (lf 128108608413863) (lf 128108608413863)) (lf 3490133)) (node (node (lf 10625756950164884619280) (lf 112161729380396) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8486466154191170060422) (lf 101164465455116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657386792662138928) (lf 990900780410650656) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 8925921287))) (node (node (node (lf 303109) (lf 17046683653) (lf 303109) (lf 303109)) (node (lf 1433647) (lf 139650460008506) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 7969669061156398088212) (lf 1728595) (lf 1728595)) (node (lf 208915598884980) (lf 1044956073117417542) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 5435957263) (lf 963882476215304220) (lf 5435957263) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 9371873843126332932172) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16980386013) (lf 6936696430122569564182) (lf 16980386013) (lf 16980386013)) (lf 3457327)) (node (node (lf 10805780631) (lf 15435874334) (lf 10805780631) (lf 10805780631)) (node (lf 138551150198964) (lf 6936642381429482881036) (lf 138551150198964) (lf 138551150198964)) (node (lf 66527500738633) (lf 103364428267546) (lf 66527500738633) (lf 66527500738633)) (lf 3514795)) (node (node (lf 88253503491431971867082756) (lf 918829986595913774) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012103) (lf 5534689832924518449166) (lf 15638012103) (lf 15638012103)) (node (lf 2007251) (lf 103365099356196) (lf 2007251) (lf 2007251)) (lf 245765))) (node (node (node (lf 598057) (lf 1144039658738401380) (lf 598057) (lf 598057)) (node (lf 1450033) (lf 125358016593996) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 6936696429023057936404) (lf 48934106488855) (lf 48934106488855)) (lf 3416479)) (node (node (lf 14027202705) (lf 136347495596060) (lf 14027202705) (lf 14027202705)) (node (lf 31339772813353) (lf 8855446074954330406990) (lf 31339772813353) (lf 31339772813353)) (node (lf 1585320401054597152) (lf 7010591492808599076886) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277113)) (node (node (lf 18143888236557) (lf 1135020364117164062) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819316910) (lf 6936669403027247153164) (lf 12819316910) (lf 12819316910)) (node (lf 9150666052579047833768) (lf 7231862355198526914592) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408241)) (node (node (lf 127005338427555) (lf 102266661453876) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027432133) (lf 990874390923231246) (lf 14027432133) (lf 14027432133)) (node (lf 7852433461) (lf 104465416306736) (lf 7852433461) (lf 7852433461)) (lf 1026919677798285319))) (node (node (node (lf 1006739467) (lf 136347495153692) (lf 1006739467) (lf 1006739467)) (node (lf 1080961229026295952) (lf 15301640276) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16577650839) (lf 7010591491709087449108) (lf 16577650839) (lf 16577650839)) (lf 3211535)) (node (node (lf 1220629) (lf 1117024657037197340) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 9150666047623862812768) (lf 1531963) (lf 1531963)) (node (lf 13134604255219359170628) (lf 118757322850326) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3227975)) (node (node (lf 34636831121423) (lf 1135032458745249822) (lf 34636831121423) (lf 34636831121423)) (node (lf 97926681079912863791333380) (lf 8560009903114404757516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2072749) (lf 7010609512704666730528) (lf 2072749) (lf 2072749)) (lf 3187075)) (node (node (lf 12416524455) (lf 1026919677798547508) (lf 12416524455) (lf 12416524455)) (node (lf 14027448463) (lf 7305631307199385174030) (lf 14027448463) (lf 14027448463)) (node (lf 7986798647) (lf 118759604551736) (lf 7986798647) (lf 7986798647)) (lf 12482723845)))) (node (node (node (node (lf 1335429) (lf 15033171973) (lf 1335429) (lf 1335429)) (node (lf 11068316686594672508940) (lf 1144039658134208566) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 132505178595473) (lf 107761669537806) (lf 132505178595473) (lf 132505178595473)) (node (lf 136905641107641) (lf 14765506622) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 81605370723237347941498886) (lf 13825064988) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103916265447603) (lf 136354743648356) (lf 103916265447603) (lf 103916265447603)) (node (lf 136904298930329) (lf 6125012669280108625942) (lf 136904298930329) (lf 136904298930329)) (lf 3244321)) (node (node (lf 1253401) (lf 138546787041310) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 6124958620587021942796) (lf 68723570860077) (lf 68723570860077)) (node (lf 127558852591782) (lf 6936768489915630878746) (lf 127558852591782) (lf 127558852591782)) (lf 3473751)) (node (node (lf 15033704600) (lf 123156845821996) (lf 15033704600) (lf 15033704600)) (node (lf 5436416071) (lf 103363488743436) (lf 5436416071) (lf 5436416071)) (node (lf 16174948529) (lf 114359947362336) (lf 16174948529) (lf 16174948529)) (lf 8925921308))) (node (node (node (lf 1351813) (lf 1026933971449659399) (lf 1351813) (lf 1351813)) (node (lf 26941189316623) (lf 9371864826031473524794) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728659) (lf 6493947549655459119124) (lf 1728659) (lf 1728659)) (node (lf 1711436586065756220) (lf 14765654096) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 3288604689) (lf 1117004865827602460) (lf 3288604689) (lf 3288604689)) (node (lf 9002857884217955877012) (lf 9371909871923351961676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843407) (lf 7674566193072293806102) (lf 1843407) (lf 1843407)) (lf 3260721)) (node (node (lf 12416393365) (lf 17046683678) (lf 12416393365) (lf 12416393365)) (node (lf 1564735) (lf 7969660049559096819724) (lf 1564735) (lf 1564735)) (node (lf 108807751488355205487591464) (lf 990896381961420826) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3457381)) (node (node (lf 99517413531813) (lf 113261375242286) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564335817) (lf 6789068429939049660430) (lf 14564335817) (lf 14564335817)) (node (lf 1728691) (lf 96768163708966) (lf 1728691) (lf 1728691)) (lf 837764097616855084))) (node (node (node (lf 1187973) (lf 1135043454465704056) (lf 1187973) (lf 1187973)) (node (lf 62125695672361) (lf 139651667968076) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104419007622332438) (lf 7969714097152671875092) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178761)) (node (node (lf 1812111379) (lf 1080981565829988380) (lf 1812111379) (lf 1812111379)) (node (lf 66524279119897) (lf 9298276019115222040654) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101305041) (lf 990895282181341206) (lf 15101305041) (lf 15101305041)) (lf 3440955)) (node (node (lf 33537051025421) (lf 131948912214046) (lf 33537051025421) (lf 33537051025421)) (node (lf 17047216302) (lf 7969687071156861091852) (lf 17047216302) (lf 17047216302)) (node (lf 909355) (lf 7010510433512864399392) (lf 909355) (lf 909355)) (lf 3391859)) (node (node (lf 1035923583082487942) (lf 113261777895476) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027432077) (lf 6936669404126758780942) (lf 14027432077) (lf 14027432077)) (node (lf 16980549813) (lf 108863462883376) (lf 16980549813) (lf 16980549813)) (lf 1135006071070359604))) (node (node (node (lf 10403029131) (lf 1008900880973791260) (lf 10403029131) (lf 10403029131)) (node (lf 3959857203) (lf 17046683732) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 7010609506107596963860) (lf 48934106603593) (lf 48934106603593)) (lf 3195157)) (node (node (lf 83418980840614172431630340) (lf 1144050653250650140) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178115550791936065562) (lf 972859989528608790) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15638241477) (lf 6125039693076896153626) (lf 15638241477) (lf 15638241477)) (lf 3440973)) (node (node (lf 34636696838159) (lf 1144046255204073502) (lf 34636696838159) (lf 34636696838159)) (node (lf 1026930679425286276) (lf 6494001588452941152268) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523751535) (lf 103364830920736) (lf 8523751535) (lf 8523751535)) (lf 3416479)) (node (node (lf 15637749925) (lf 927843783054671926) (lf 15637749925) (lf 15637749925)) (node (lf 44535523156041) (lf 87970459942926) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130775) (lf 990899682778054716) (lf 16712130775) (lf 16712130775)) (lf 102263507550266)))) (node (node (node (node (lf 1597579) (lf 15435874309) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 12482936890) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353737) (lf 114358739402766) (lf 132506252353737) (lf 132506252353737)) (node (lf 1121531563521802424) (lf 990906280384790596) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 927820697673220230) (lf 15301640220) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915996995733) (lf 138553901154406) (lf 103915996995733) (lf 103915996995733)) (node (lf 1117012018962432152) (lf 7010456384819777716246) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3227943)) (node (node (lf 5972893719) (lf 1080966172666970142) (lf 5972893719) (lf 5972893719)) (node (lf 68723570810909) (lf 7674485122781442850828) (lf 68723570810909) (lf 68723570810909)) (node (lf 66527500755045) (lf 96767358402586) (lf 66527500755045) (lf 66527500755045)) (lf 3227993)) (node (node (lf 2617548835) (lf 138550008840236) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 107761535320076) (lf 5973286981) (lf 5973286981)) (node (lf 958547) (lf 14765260832) (lf 958547) (lf 958547)) (lf 229383))) (node (node (node (lf 319495) (lf 136347495596039) (lf 319495) (lf 319495)) (node (lf 105015240155303) (lf 8855446063959214129210) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933972254741) (lf 7674539170375017906196) (lf 48933972254741) (lf 48933972254741)) (lf 2089087)) (node (node (lf 10805715087) (lf 1008919572671741980) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930791) (lf 9298194953222417596492) (lf 34638441930791) (lf 34638441930791)) (node (lf 17114603727) (lf 6789149499130388987926) (lf 17114603727) (lf 17114603727)) (lf 3424565)) (node (node (lf 14564139161) (lf 1026932871938015262) (lf 14564139161) (lf 14564139161)) (node (lf 34638576082975) (lf 5682272791614206427148) (lf 34638576082975) (lf 34638576082975)) (node (lf 136904835915977) (lf 107762474844186) (lf 136904835915977) (lf 136904835915977)) (lf 3457383)) (node (node (lf 8412526037914533249156) (lf 125356003328046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302231115) (lf 5682272792713718054926) (lf 5302231115) (lf 5302231115)) (node (lf 8121131109) (lf 990896382766727206) (lf 8121131109) (lf 8121131109)) (lf 11678031918))) (node (node (node (lf 1253521) (lf 112155286552604) (lf 1253521) (lf 1253521)) (node (lf 97318524526761) (lf 125358150811726) (lf 97318524526761) (lf 97318524526761)) (node (lf 16577667287) (lf 7231862348601457147924) (lf 16577667287) (lf 16577667287)) (lf 3293449)) (node (node (lf 10403094675) (lf 1026943867054456860) (lf 10403094675) (lf 10403094675)) (node (lf 11511308765289616048152) (lf 1117024657037197396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101206689) (lf 990896381692985366) (lf 15101206689) (lf 15101206689)) (lf 3350935)) (node (node (lf 33537050976269) (lf 1080981565829988382) (lf 33537050976269) (lf 33537050976269)) (node (lf 13356277955) (lf 6125039685380314759180) (lf 13356277955) (lf 13356277955)) (node (lf 1974501) (lf 7231916398394055458848) (lf 1974501) (lf 1974501)) (lf 3252619)) (node (node (lf 7046766631) (lf 126455917625396) (lf 7046766631) (lf 7046766631)) (node (lf 990906280989720716) (lf 7969687072256372719630) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523817079) (lf 1044956071641022512) (lf 8523817079) (lf 8523817079)) (lf 113258623778870))) (node (node (node (lf 80999653353768227677749252) (lf 442396) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170915) (lf 131955757547606) (lf 12148170915) (lf 12148170915)) (node (lf 53332287332425) (lf 990896381558767636) (lf 53332287332425) (lf 53332287332425)) (lf 3211543)) (node (node (lf 98966046916740) (lf 1135001672419213342) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916399648923) (lf 882806688678707256) (lf 103916399648923) (lf 103916399648923)) (node (lf 1099005867796758692) (lf 7010483408616565243930) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3440975)) (node (node (lf 18144022470681) (lf 95669054717996) (lf 18144022470681) (lf 18144022470681)) (node (lf 56630687948871) (lf 6936768482219049484300) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927759) (lf 7969849211738563002400) (lf 7449927759) (lf 7449927759)) (lf 3539325)) (node (node (lf 3154485291) (lf 14362001462) (lf 3154485291) (lf 3154485291)) (node (lf 62127843434569) (lf 91268994875406) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144050661371723990) (lf 114361826410556) (lf 1144050661371723990) (lf 1144050661371723990)) (lf 1116994971095728186))))) (node (node (node (node (node (lf 286731) (lf 13825515598) (lf 286731) (lf 286731)) (node (lf 26941055131661) (lf 16643981366) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 7010591488410552565774) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13872496543863466033208) (lf 990899682912272446) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7527046280383705464964) (lf 139646432886812) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339638579237) (lf 126458870415456) (lf 31339638579237) (lf 31339638579237)) (node (lf 103972048106303450790821912) (lf 108861583835156) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3244315)) (node (node (lf 84023517438318590189256710) (lf 12080021534) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103366643826842) (lf 936853182742134846) (lf 103366643826842) (lf 103366643826842)) (node (lf 108203214782563297027211302) (lf 990879889286758426) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391829)) (node (node (lf 53328528777233) (lf 102266124582956) (lf 53328528777233) (lf 53328528777233)) (node (lf 127008023109831) (lf 7010591487311040937996) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974385) (lf 107762877497376) (lf 1974385) (lf 1974385)) (lf 3473791))) (node (node (node (lf 1089541) (lf 16644087928) (lf 1089541) (lf 1089541)) (node (lf 11611185293) (lf 131953878499386) (lf 11611185293) (lf 11611185293)) (node (lf 8855446076609906966672) (lf 5682272796012252938260) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1040507) (lf 8560226107782356140102) (lf 1040507) (lf 1040507))) (node (node (lf 1140973581) (lf 17046683676) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025301) (lf 138555109113976) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728667) (lf 84672461881366) (lf 1728667) (lf 1728667)) (lf 3457325)) (node (node (lf 5972959257) (lf 14362001438) (lf 5972959257) (lf 5972959257)) (node (lf 139100905971885) (lf 6051198665889813790732) (lf 139100905971885) (lf 139100905971885)) (node (lf 66528037642341) (lf 7674692296060883664922) (lf 66528037642341) (lf 66528037642341)) (lf 3408225)) (node (node (lf 97867676287139) (lf 9298276000423524368428) (lf 97867676287139) (lf 97867676287139)) (node (lf 13490512069) (lf 118756651761676) (lf 13490512069) (lf 13490512069)) (node (lf 679987) (lf 990888686051000356) (lf 679987) (lf 679987)) (lf 139646432673799))) (node (node (node (lf 1630343) (lf 1117018059967332359) (lf 1630343) (lf 1630343)) (node (lf 96768768655502) (lf 13690896460) (lf 96768768655502) (lf 96768768655502)) (node (lf 12544308436063486509076) (lf 6125039689778361270292) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 14093884496544902529086)) (node (node (lf 14026940557) (lf 117653516222492) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855654) (lf 1144027563506171982) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843297) (lf 990888685111476246) (lf 1843297) (lf 1843297)) (lf 3473719)) (node (node (lf 12550627467) (lf 1035941170838618142) (lf 12550627467) (lf 12550627467)) (node (lf 69823216672799) (lf 5903651734897633214476) (lf 69823216672799) (lf 69823216672799)) (node (lf 9150666052579048063176) (lf 118757591285786) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3506539)) (node (node (lf 88858040197222780681601030) (lf 927837186387722286) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1495237412451287052) (lf 7010438366023221690382) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8389566517) (lf 101166881374256) (lf 8389566517) (lf 8389566517)) (lf 98964972666932))) (node (node (node (lf 1646761) (lf 125351036698652) (lf 1646761) (lf 1646761)) (node (lf 1080961229026328744) (lf 139651802185806) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134423) (lf 7674638249566820237332) (lf 14430134423) (lf 14430134423)) (lf 3260685)) (node (node (lf 14161207443) (lf 1144039658134208540) (lf 14161207443) (lf 14161207443)) (node (lf 136351858458776) (lf 9150666042126304673878) (lf 136351858458776) (lf 136351858458776)) (node (lf 843875) (lf 990900779739562006) (lf 843875) (lf 843875)) (lf 3260741)) (node (node (lf 34636831121435) (lf 1135030259721961502) (lf 34636831121435) (lf 34636831121435)) (node (lf 55531042054213) (lf 7674566187574735667212) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876173) (lf 7010591498306157215776) (lf 1876173) (lf 1876173)) (lf 3473785)) (node (node (lf 7046897705) (lf 9371864822732938641460) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758551566) (lf 6936696425724523053070) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8523800663) (lf 990896383974686776) (lf 8523800663) (lf 8523800663)) (lf 131950321729590)))) (node (node (node (node (lf 548899) (lf 1106004) (lf 548899) (lf 548899)) (node (lf 33538393350157) (lf 1035945568885194806) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858316945) (lf 990896381156114446) (lf 114912858316945) (lf 114912858316945)) (node (lf 136905775325369) (lf 114361960628286) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 43433863667727) (lf 1080966172666970140) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593337380) (lf 139653010145376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 136903762043081) (lf 14765162516) (lf 136903762043081) (lf 136903762043081)) (lf 3490079)) (node (node (lf 963853893275631750) (lf 112155286749214) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064504349) (lf 1802339) (lf 33539064504349) (lf 33539064504349)) (node (lf 135805189808295) (lf 7010510430214329516058) (lf 135805189808295) (lf 135805189808295)) (lf 3359063)) (node (node (lf 10625756950164750401552) (lf 113261241024556) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486466157489772093574) (lf 7010609501709550452748) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1657386792661942320) (lf 108862389141536) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1105925))) (node (node (node (lf 565253) (lf 17046741118) (lf 565253) (lf 565253)) (node (lf 26941189349415) (lf 7600977394952135344186) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839167571) (lf 82473304375316) (lf 5839167571) (lf 5839167571)) (node (lf 1711436586065756220) (lf 14765572166) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 2214731789) (lf 1008918473160097820) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 1008918473160163404) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980353229) (lf 7010483406417541988374) (lf 16980353229) (lf 16980353229)) (lf 3178801)) (node (node (lf 12416393367) (lf 16107044894) (lf 12416393367) (lf 12416393367)) (node (lf 138551150198956) (lf 7010429357724455305228) (lf 138551150198956) (lf 138551150198956)) (node (lf 66527500738601) (lf 7231979445490303877146) (lf 66527500738601) (lf 66527500738601)) (lf 3375461)) (node (node (lf 88255274378863047984037892) (lf 95663149203502) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399365) (lf 5682263785514463297550) (lf 14027399365) (lf 14027399365)) (node (lf 2007219) (lf 990896382632509476) (lf 2007219) (lf 2007219)) (lf 1089566))) (node (node (node (lf 79791760605869320014184452) (lf 1080990363332509798) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189365801) (lf 131955086458956) (lf 26941189365801) (lf 26941189365801)) (node (lf 12618104419557713788998) (lf 7010483405318030360596) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3449251)) (node (node (lf 7674638256168252850316) (lf 138546787287068) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 66524279136309) (lf 9371972923417646891086) (lf 66524279136309) (lf 66524279136309)) (node (lf 193520556769312) (lf 990893083158052886) (lf 193520556769312) (lf 193520556769312)) (lf 3309881)) (node (node (lf 33537319477275) (lf 1144027563506122782) (lf 33537319477275) (lf 33537319477275)) (node (lf 139650796044462) (lf 7010456379322219577356) (lf 139650796044462) (lf 139650796044462)) (node (lf 9150666052578913616040) (lf 990882088712699936) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457393)) (node (node (lf 783718705347707014) (lf 8264979113515059462196) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724033677) (lf 82472901722126) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980582645) (lf 990899681972748336) (lf 16980582645) (lf 16980582645)) (lf 1035926879268028468))) (node (node (node (lf 1812045835) (lf 138546786844700) (lf 1812045835) (lf 1812045835)) (node (lf 1080961228892078224) (lf 16107044948) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076770979996205891734) (lf 7231952420594004721684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244303)) (node (node (lf 46732801187861) (lf 1135039055815114780) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665770) (lf 9371981942711529554020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 13134604255219359170596) (lf 1044956069896192022) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3260743)) (node (node (lf 17044242358287) (lf 1144039658134208542) (lf 17044242358287) (lf 17044242358287)) (node (lf 97926681115941660810297348) (lf 87970325725196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1679533) (lf 7674692299359418548256) (lf 1679533) (lf 1679533)) (lf 3219847)) (node (node (lf 15637749927) (lf 1080962874132299828) (lf 15637749927) (lf 15637749927)) (node (lf 13893165199) (lf 7674566188674247294990) (lf 13893165199) (lf 13893165199)) (node (lf 7986667575) (lf 14765457464) (lf 7986667575) (lf 7986667575)) (lf 12483338298)))) (node (node (node (node (lf 1138823) (lf 15033475168) (lf 1138823) (lf 1138823)) (node (lf 11068316684945203691532) (lf 1135033558256894006) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 123709085556937) (lf 990900779202691086) (lf 123709085556937) (lf 123709085556937)) (node (lf 136904835801273) (lf 7674737355146901635140) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 96216999387275) (lf 688156) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973740197) (lf 138553766936676) (lf 101716973740197) (lf 101716973740197)) (node (lf 1117015867454570696) (lf 6493947550754970746902) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3277089)) (node (node (lf 1677910037) (lf 12482723870) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860061) (lf 6493893502061884063756) (lf 68723570860061) (lf 68723570860061)) (node (lf 135255433986214) (lf 7010555466210603302938) (lf 135255433986214) (lf 135255433986214)) (lf 3490135)) (node (node (lf 15033704592) (lf 125355869110316) (lf 15033704592) (lf 15033704592)) (node (lf 5973286983) (lf 990896381021896716) (lf 5973286983) (lf 5973286983)) (node (lf 132506789224625) (lf 990910676015448096) (lf 132506789224625) (lf 132506789224625)) (lf 102263507337244))) (node (node (node (lf 1613957) (lf 125353251864660) (lf 1613957) (lf 1613957)) (node (lf 34637904994319) (lf 8265069188806141919290) (lf 34637904994319) (lf 34637904994319)) (node (lf 48933972369477) (lf 6936669407425293664276) (lf 48933972369477) (lf 48933972369477)) (node (lf 208915598835772) (lf 127557308317776) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 5436088337) (lf 1135019264605519900) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424645268) (lf 8412724216084984234060) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2089185) (lf 7969714098252183502870) (lf 2089185) (lf 2089185)) (lf 3309873)) (node (node (lf 14563877013) (lf 927853678659469342) (lf 14563877013) (lf 14563877013)) (node (lf 34638576148527) (lf 990873291277369356) (lf 34638576148527) (lf 34638576148527)) (node (lf 108807751488355205353373736) (lf 104463939911706) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3506533)) (node (node (lf 125906229502117) (lf 11677630510) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638077641) (lf 7010429358823966933006) (lf 15638077641) (lf 15638077641)) (node (lf 135256306499762) (lf 990893084231794726) (lf 135256306499762) (lf 135256306499762)) (lf 11543085061))) (node (node (node (lf 1253509) (lf 98959536406556) (lf 1253509) (lf 1253509)) (node (lf 62125695672337) (lf 13825114190) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564384979) (lf 990879888884105236) (lf 14564384979) (lf 14564384979)) (lf 3211529)) (node (node (lf 3422724115) (lf 1117010363385823260) (lf 3422724115) (lf 3422724115)) (node (lf 11511025036863824265240) (lf 1080981565829988436) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101304993) (lf 103364159832086) (lf 15101304993) (lf 15101304993)) (lf 3473723)) (node (node (lf 18143888187405) (lf 136347495596062) (lf 18143888187405) (lf 18143888187405)) (node (lf 139650796044462) (lf 990876589812301836) (lf 139650796044462) (lf 139650796044462)) (node (lf 811051) (lf 91270202834976) (lf 811051) (lf 811051)) (lf 3424627)) (node (node (lf 1384489) (lf 12080283700) (lf 1384489) (lf 1384489)) (node (lf 14832738501) (lf 7010456380421731205134) (lf 14832738501) (lf 14832738501)) (node (lf 16443547829) (lf 114361021104176) (lf 16443547829) (lf 16443547829)) (lf 102263507337270))) (node (node (node (lf 10403045515) (lf 11677319196) (lf 10403045515) (lf 10403045515)) (node (lf 3959873587) (lf 123159664394326) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 7674692292762348781588) (lf 66526426882133) (lf 66526426882133)) (lf 3277077)) (node (node (lf 810731505810817156) (lf 1144052852273938460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124557991190806554) (lf 972862188551864346) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 134705812644005) (lf 6493974574551758274586) (lf 134705812644005) (lf 134705812644005)) (lf 3457357)) (node (node (lf 10551816850933027127318) (lf 1135043453861691422) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1026932878448541828) (lf 7010510422517748121612) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584211023) (lf 7231979448788838760480) (lf 7584211023) (lf 7584211023)) (lf 3441021)) (node (node (lf 12416589993) (lf 1008908577555300406) (lf 12416589993) (lf 12416589993)) (node (lf 53331750412365) (lf 90169483231246) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114783975) (lf 107764756545596) (lf 17114783975) (lf 17114783975)) (lf 963872583764852794)))) (node (node (node (node (lf 1335443) (lf 15436128358) (lf 1335443) (lf 1335443)) (node (lf 11879686309) (lf 117660227125306) (lf 11879686309) (lf 11879686309)) (node (lf 132506252353681) (lf 990910674807488526) (lf 132506252353681) (lf 132506252353681)) (node (lf 9187586568371679461560) (lf 8560226106682844512324) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 7600842263877932630150) (lf 15435874332) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916265447589) (lf 139653412798566) (lf 103916265447589) (lf 103916265447589)) (node (lf 9150593986187843141784) (lf 7231817313704694988822) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3260711)) (node (node (lf 2214797333) (lf 1135009369000722462) (lf 2214797333) (lf 2214797333)) (node (lf 68723570745373) (lf 990869992742436876) (lf 68723570745373) (lf 68723570745373)) (node (lf 57731273498697) (lf 7010591495007622332442) (lf 57731273498697) (lf 57731273498697)) (lf 3277145)) (node (node (lf 3422855203) (lf 139649520484396) (lf 3422855203) (lf 3422855203)) (node (lf 7047028805) (lf 990900779068473356) (lf 7047028805) (lf 7047028805)) (node (lf 958515) (lf 127554087092256) (lf 958515) (lf 958515)) (lf 5637373957))) (node (node (node (lf 581639) (lf 138547391594580) (lf 581639) (lf 581639)) (node (lf 97318524477583) (lf 9298167921729048674362) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308436063486623812) (lf 7969687075554907602964) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1720444884832141422)) (node (node (lf 11879456911) (lf 1080977167783411740) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930775) (lf 9371981929517390020684) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761487) (lf 7305658333195195957270) (lf 1761487) (lf 1761487)) (lf 3473717)) (node (node (lf 1269787) (lf 1117004865827602462) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 6124994649384040972300) (lf 69823216705583) (lf 69823216705583)) (node (lf 136904835915945) (lf 990900780007997466) (lf 136904835915945) (lf 136904835915945)) (lf 3309929)) (node (node (lf 8412526040113556504708) (lf 136351119769646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 5903633721598635327502) (lf 1679437) (lf 1679437)) (node (lf 8121131093) (lf 114360350015526) (lf 8121131093) (lf 8121131093)) (lf 98964972421172))) (node (node (node (lf 1384593) (lf 113254932398108) (lf 1384593) (lf 1384593)) (node (lf 132503030849709) (lf 126457662455886) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564384919) (lf 990882087907393556) (lf 14564384919) (lf 14564384919)) (lf 3326217)) (node (node (lf 12013707411) (lf 1080987063388209180) (lf 12013707411) (lf 12013707411)) (node (lf 136901614280873) (lf 1135039055815114836) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709890961617) (lf 104463671476246) (lf 123709890961617) (lf 123709890961617)) (lf 3547567)) (node (node (lf 10478020867438799962132) (lf 1117010363385823262) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14161584323) (lf 6493974566855176880140) (lf 14161584323) (lf 14161584323)) (node (lf 2072817) (lf 7305703374689027883040) (lf 2072817) (lf 2072817)) (lf 3375481)) (node (node (lf 3825541157) (lf 131953475846196) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 990876589946519566) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 14765391920) (lf 8121147495) (lf 8121147495)) (lf 8926167094))) (node (node (node (lf 81000833945388945089052676) (lf 112155286749212) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148170899) (lf 136353804124246) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769429) (lf 104463537258516) (lf 66526963769429) (lf 66526963769429)) (lf 3227927)) (node (node (lf 98966248267908) (lf 810743593928343582) (lf 98966248267908) (lf 98966248267908)) (node (lf 105015911276699) (lf 972878681226281016) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892455) (lf 7231844337501482516506) (lf 1892455) (lf 1892455)) (lf 3457359)) (node (node (lf 18144022470673) (lf 6862999537914772619308) (lf 18144022470673) (lf 18144022470673)) (node (lf 98530627489893313900199942) (lf 7010555458514021908492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927727) (lf 990896382364074016) (lf 7449927727) (lf 7449927727)) (lf 3359103)) (node (node (lf 3959791659) (lf 15033172022) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192783) (lf 7674638246268285353998) (lf 62128917192783) (lf 62128917192783)) (node (lf 2039929) (lf 990910677894496316) (lf 2039929) (lf 2039929)) (lf 1135009369605242938))))) (node (node (node (node (node (lf 548875) (lf 13825064967) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 16912449590) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 101164599672846) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 113643491687329514818043960) (lf 107764890763326) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 918828891447050372) (lf 12482723868) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 29140480991253) (lf 131956428636256) (lf 29140480991253) (lf 29140480991253)) (node (lf 103972048137830297584074776) (lf 990906277163565076) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3391773)) (node (node (lf 84023517546404981246148614) (lf 918833285130780702) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 104466155454618) (lf 972881979761164350) (lf 104466155454618) (lf 104466155454618)) (node (lf 135805324288199) (lf 8560009910810986151962) (lf 135805324288199) (lf 135805324288199)) (lf 3424597)) (node (node (lf 10625473221738958618640) (lf 8264979109117012951084) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7896134315035445444742) (lf 7231952416195958210572) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454063665) (lf 7674737335355692335136) (lf 62129454063665) (lf 62129454063665)) (lf 3506559))) (node (node (node (lf 106501) (lf 16912449541) (lf 106501) (lf 106501)) (node (lf 12684992653) (lf 136351925076026) (lf 12684992653) (lf 12684992653)) (node (lf 8855446076609906933904) (lf 5903633724897170210836) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1007675) (lf 114362497499206) (lf 1007675) (lf 1007675))) (node (node (lf 2214731791) (lf 927853678659469340) (lf 2214731791) (lf 2214731791)) (node (lf 103915996881045) (lf 139654620758136) (lf 103915996881045) (lf 103915996881045)) (node (lf 14765670554) (lf 6125039690877872898070) (lf 14765670554) (lf 14765670554)) (lf 3522861)) (node (node (lf 5973155865) (lf 15033171998) (lf 5973155865) (lf 5973155865)) (node (lf 103916332548268) (lf 6124985642184786214924) (lf 103916332548268) (lf 103916332548268)) (node (lf 62129454227529) (lf 7969840201240773361690) (lf 62129454227529) (lf 62129454227529)) (lf 3440993)) (node (node (lf 1351717) (lf 810743594062610478) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 14765096972) (lf 14027399367) (lf 14027399367)) (node (lf 111830139851395718072385586) (lf 96768029491236) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3624124421))) (node (node (node (lf 335889) (lf 1135032459349426276) (lf 335889) (lf 335889)) (node (lf 104465417232526) (lf 117661435084876) (lf 104465417232526) (lf 104465417232526)) (node (lf 1761367) (lf 6493974571253223391252) (lf 1761367) (lf 1761367)) (lf 17114783935)) (node (node (lf 11879587985) (lf 126450682986524) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855638) (lf 9150548944137946316878) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287299617) (lf 96767089967126) (lf 53332287299617) (lf 53332287299617)) (lf 3178809)) (node (node (lf 102264984453258) (lf 1080977167783411742) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216607263) (lf 6125012663782550487052) (lf 69823216607263) (lf 69823216607263)) (node (lf 9150666052579048063144) (lf 14765211674) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3285391)) (node (node (lf 88859811084653856798556166) (lf 8412643134799017001006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920055308) (lf 7231799294908138962958) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7852564565) (lf 103365904662576) (lf 7852564565) (lf 7852564565)) (lf 963869285229969460))) (node (node (node (lf 7379454317793767374980) (lf 126450682544156) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8855234388183685070992) (lf 14362001492) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16577650887) (lf 990888684977258516) (lf 16577650887) (lf 16577650887)) (lf 3326221)) (node (node (lf 12013756563) (lf 1135033558256893980) (lf 12013756563) (lf 12013756563)) (node (lf 1116994424494424216) (lf 9298239994716249522262) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1876069) (lf 108861718052886) (lf 1876069) (lf 1876069)) (lf 3342661)) (node (node (lf 18144022421519) (lf 1144037459110920222) (lf 18144022421519) (lf 18144022421519)) (node (lf 55531042086981) (lf 7969714092754625363980) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876141) (lf 990893083829141536) (lf 1876141) (lf 1876141)) (lf 3506553)) (node (node (lf 11342766245) (lf 8855364995867386429492) (lf 11342766245) (lf 11342766245)) (node (lf 14027448519) (lf 7010483402019495477262) (lf 14027448519) (lf 14027448519)) (node (lf 8523800631) (lf 104465953177656) (lf 8523800631) (lf 8523800631)) (lf 136348368306230)))) (node (node (node (node (lf 1138821) (lf 14362001413) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 1117010363385823286) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178595529) (lf 104463134605326) (lf 132505178595529) (lf 132505178595529)) (node (lf 136905641238745) (lf 990910678028714046) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 81604190059559036492267526) (lf 1135009369000722460) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 93091568025198314593337364) (lf 126459138850916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136903762043033) (lf 127553281785876) (lf 136903762043033) (lf 136903762043033)) (lf 3178785)) (node (node (lf 117657945956486) (lf 5637586974) (lf 117657945956486) (lf 117657945956486)) (node (lf 68723570860085) (lf 5682236762817187397644) (lf 68723570860085) (lf 68723570860085)) (node (lf 135255501365446) (lf 990883187821690906) (lf 135255501365446) (lf 135255501365446)) (lf 3408215)) (node (node (lf 10805772432) (lf 11543412780) (lf 10805772432) (lf 10805772432)) (node (lf 1646665) (lf 7969840193544191967244) (lf 1646665) (lf 1646665)) (node (lf 16175145169) (lf 7969930276531855818784) (lf 16175145169) (lf 16175145169)) (lf 98964972404764))) (node (node (node (lf 1155205) (lf 1035940073407561804) (lf 1155205) (lf 1155205)) (node (lf 26941189349391) (lf 8265060181606887161914) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761491) (lf 5903651739295679725588) (lf 1761491) (lf 1761491)) (node (lf 1711436586065756220) (lf 127556637229126) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 3288473613) (lf 1026932871938015260) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 1144026463994544204) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 138553499295948) (lf 7231844335302459260950) (lf 138553499295948) (lf 138553499295948)) (lf 3211569)) (node (node (lf 14563877015) (lf 16643981342) (lf 14563877015) (lf 14563877015)) (node (lf 1135011022429913260) (lf 7231790286609372577804) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108807456308923179341512744) (lf 7674701303260138422298) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391845)) (node (node (lf 99517413499043) (lf 102266258800686) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270277) (lf 5903624714399380570126) (lf 14564270277) (lf 14564270277)) (node (lf 2023635) (lf 14765293604) (lf 2023635) (lf 2023635)) (lf 245767))) (node (node (node (lf 1187975) (lf 1135033558861054054) (lf 1187975) (lf 1187975)) (node (lf 62125695688749) (lf 136353133035596) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104419557713788950) (lf 7231844334202947633172) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3514795)) (node (node (lf 1204243) (lf 139646433132572) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 9298194954321929224270) (lf 66524279136297) (lf 66524279136297)) (node (lf 193520556703776) (lf 101165136543766) (lf 193520556703776) (lf 193520556703776)) (lf 3359035)) (node (node (lf 15944730714125) (lf 117653516222494) (lf 15944730714125) (lf 15944730714125)) (node (lf 17047216314) (lf 7305604284502109274124) (lf 17047216314) (lf 17047216314)) (node (lf 909411) (lf 90170691190816) (lf 909411) (lf 909411)) (lf 3482023)) (node (node (lf 8486285992611741450374) (lf 9297996781644673400884) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832771277) (lf 5903651735997144842254) (lf 14832771277) (lf 14832771277)) (node (lf 16712114405) (lf 107763951239216) (lf 16712114405) (lf 16712114405)) (lf 1080962875541815348))) (node (node (node (lf 1812062219) (lf 139646432690204) (lf 1812062219) (lf 1812062219)) (node (lf 1466419) (lf 16643981396) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 990893083023835156) (lf 1777753) (lf 1777753)) (lf 3260687)) (node (node (lf 83417800140907063963435012) (lf 1144046255204073500) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124558541550665754) (lf 9298276031209849946212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13134550210374361710628) (lf 14765178902) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342663)) (node (node (lf 34636696870935) (lf 1135033558256893982) (lf 34636696870935) (lf 34636696870935)) (node (lf 918844288368394372) (lf 7231862344203410636812) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1135039062795190444) (lf 7969840204539308245024) (lf 1135039062795190444) (lf 1135039062795190444)) (lf 3375485)) (node (node (lf 11879653541) (lf 8855401024664405458996) (lf 11879653541) (lf 11879653541)) (node (lf 114363102445710) (lf 7969714093854136991758) (lf 114363102445710) (lf 114363102445710)) (node (lf 17114800375) (lf 990896384243122236) (lf 17114800375) (lf 17114800375)) (lf 918836587491065914)))) (node (node (node (node (lf 1204363) (lf 15301640197) (lf 1204363) (lf 1204363)) (node (lf 11068316686594672459788) (lf 112162668904506) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 132506252353741) (lf 108861181181966) (lf 132506252353741) (lf 132506252353741)) (node (lf 1121531563521933528) (lf 990900782826569796) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 113811198713999) (lf 14362001436) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716973740181) (lf 139653278580836) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008925627905540248) (lf 6789095455934860443670) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3195173)) (node (node (lf 2214797335) (lf 918836583665713182) (lf 2214797335) (lf 2214797335)) (node (lf 33538661785629) (lf 7010402336126691033100) (lf 33538661785629) (lf 33538661785629)) (node (lf 1908841) (lf 7674638252865355120666) (lf 1908841) (lf 1908841)) (lf 3178841)) (node (node (lf 123156108083344) (lf 131952938975276) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047028807) (lf 104463000387596) (lf 7047028807) (lf 7047028807)) (node (lf 132506722107568) (lf 118757993938976) (lf 132506722107568) (lf 132506722107568)) (lf 229381))) (node (node (node (lf 122887) (lf 125351037140999) (lf 122887) (lf 122887)) (node (lf 34637770711055) (lf 8855364999165921312826) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369429) (lf 7010456383720266088468) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980353213) (lf 14765719640) (lf 16980353213) (lf 16980353213))) (node (node (lf 5436219409) (lf 1144026463994478620) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930803) (lf 8855446073854818779212) (lf 34638441930803) (lf 34638441930803)) (node (lf 15101255887) (lf 990879889018322966) (lf 15101255887) (lf 15101255887)) (lf 3195187)) (node (node (lf 12416458905) (lf 112155823800350) (lf 12416458905) (lf 12416458905)) (node (lf 34638576148511) (lf 8559955859918876213260) (lf 34638576148511) (lf 34638576148511)) (node (lf 136904835916005) (lf 7674728324857902694426) (lf 136904835916005) (lf 136904835916005)) (lf 3359079)) (node (node (lf 6641602578041397330052) (lf 117659421818926) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638143177) (lf 990873291411587086) (lf 15638143177) (lf 15638143177)) (node (lf 2007157) (lf 101166210285606) (lf 2007157) (lf 2007157)) (lf 11543814188))) (node (node (node (lf 1384581) (lf 3624124444) (lf 1384581) (lf 1384581)) (node (lf 11215841098488869093392) (lf 117661569302606) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748119) (lf 8560009907512451268628) (lf 119311441748119) (lf 119311441748119)) (lf 3227913)) (node (node (lf 1812127763) (lf 1135024762163740700) (lf 1812127763) (lf 1812127763)) (node (lf 94300641405253634983526424) (lf 1026943867054456916) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101272273) (lf 7674701301061115166742) (lf 15101272273) (lf 15101272273)) (lf 3506491)) (node (node (lf 33537319477269) (lf 138546787287070) (lf 33537319477269) (lf 33537319477269)) (node (lf 1597507) (lf 8559982881516640485388) (lf 1597507) (lf 1597507)) (node (lf 614443) (lf 6936768493214165762080) (lf 614443) (lf 614443)) (lf 3506547)) (node (node (lf 3288670247) (lf 117659824472116) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 7231817309306648477710) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135043461982748852) (lf 990910677089189936) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 1089590))) (node (node (node (lf 1155085) (lf 12080021532) (lf 1155085) (lf 1155085)) (node (lf 92484965266054652776169490) (lf 125358687682646) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48934106603545) (lf 990895282047123476) (lf 48934106603545) (lf 48934106603545)) (lf 3293461)) (node (node (lf 83572884127876) (lf 11543085086) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559987) (lf 10738229280) (lf 105016045559987) (lf 105016045559987)) (node (lf 128108474179749) (lf 6789122479731647971354) (lf 128108474179749) (lf 128108474179749)) (lf 3490125)) (node (node (lf 10551816850382935736334) (lf 1144050653250650142) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1026932878649892996) (lf 990883186882166796) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7584210991) (lf 7305766425083811184672) (lf 7584210991) (lf 7584210991)) (lf 3473789)) (node (node (lf 15637815465) (lf 13825065014) (lf 15637815465) (lf 15637815465)) (node (lf 62127843434573) (lf 7674593210272011567118) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114783959) (lf 108864268189756) (lf 17114783959) (lf 17114783959)) (lf 1026922978548154426)))) (node (node (node (node (lf 1597587) (lf 16107044869) (lf 1597587) (lf 1597587)) (node (lf 103915728511117) (lf 123157785346106) (lf 103915728511117) (lf 103915728511117)) (node (lf 8855446076609906966728) (lf 118756785979406) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1121531562716496056) (lf 990910678431367236) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 927837190414786694) (lf 16107044892) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 103916265447573) (lf 136355548954736) (lf 103916265447573) (lf 103916265447573)) (node (lf 1117015867454455960) (lf 7674539171474529533974) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3309863)) (node (node (lf 3825410069) (lf 13690830878) (lf 3825410069) (lf 3825410069)) (node (lf 103916399665325) (lf 78074720927756) (lf 103916399665325) (lf 103916399665325)) (node (lf 57731273498665) (lf 990893083426488346) (lf 57731273498665) (lf 57731273498665)) (lf 3342681)) (node (node (lf 11208532131) (lf 9371864818334892130348) (lf 11208532131) (lf 11208532131)) (node (lf 5973352521) (lf 108861046964236) (lf 5973352521) (lf 5973352521)) (node (lf 974947) (lf 91270471270436) (lf 974947) (lf 974947)) (lf 5637373959))) (node (node (node (lf 1171591) (lf 1026938369496236039) (lf 1171591) (lf 1171591)) (node (lf 105015240155279) (lf 8855464078357723643962) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544182333624451366932) (lf 990876590349172756) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 14093884496544902529086)) (node (node (lf 14026940559) (lf 1117005965339246620) (lf 14026940559) (lf 14026940559)) (node (lf 31339772698647) (lf 9298276018015710412876) (lf 31339772698647) (lf 31339772698647)) (node (lf 2089175) (lf 990883187553255446) (lf 2089175) (lf 2089175)) (lf 3506485)) (node (node (lf 32437673631771) (lf 1135019264605519902) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823216705567) (lf 7010438364923710062604) (lf 69823216705567) (lf 69823216705567)) (node (lf 136905372803301) (lf 108861986488346) (lf 136905372803301) (lf 136905372803301)) (lf 3342697)) (node (node (lf 8412526040113757855876) (lf 138550143057966) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535388872717) (lf 6124994650483552600078) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121131061) (lf 14765309990) (lf 8121131061) (lf 8121131061)) (lf 12080021509))) (node (node (node (lf 1646737) (lf 5637390364) (lf 1646737) (lf 1646737)) (node (lf 132503030849705) (lf 131955220676686) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441649815) (lf 90169885884436) (lf 119311441649815) (lf 119311441649815)) (lf 3178765)) (node (node (lf 14161191059) (lf 1135030259721961500) (lf 14161191059) (lf 14161191059)) (node (lf 136901614280857) (lf 1135043453861691476) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709890896033) (lf 7674728322658879438870) (lf 123709890896033) (lf 123709890896033)) (lf 3178821)) (node (node (lf 10478020867438799962124) (lf 1135024762163740702) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14161600707) (lf 6936696424625011425292) (lf 14161600707) (lf 14161600707)) (node (lf 1974477) (lf 7674638256163890004000) (lf 1974477) (lf 1974477)) (lf 3408249)) (node (node (lf 7046766629) (lf 136351522422836) (lf 7046766629) (lf 7046766629)) (node (lf 44535523106831) (lf 84671925010446) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121147479) (lf 127555160834096) (lf 8121147479) (lf 8121147479)) (lf 117656670355510))) (node (node (node (lf 81000834017446539126980612) (lf 5637586972) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 138552827412566) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 990899680093700116) (lf 66526426865737) (lf 66526426865737)) (lf 3277079)) (node (node (lf 1237015) (lf 11677319198) (lf 1237015) (lf 1237015)) (node (lf 104466222637234) (lf 972878682836893752) (lf 104466222637234) (lf 104466222637234)) (node (lf 57731273252903) (lf 7305631313796454940698) (lf 57731273252903) (lf 57731273252903)) (lf 3211601)) (node (node (lf 53328528793629) (lf 98967589650476) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217821732469624815622) (lf 7674638245168773726220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735119) (lf 104464342564896) (lf 8523735119) (lf 8523735119)) (lf 3383707)) (node (node (lf 3959808043) (lf 15301640246) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192781) (lf 990888684574605326) (lf 62128917192781) (lf 62128917192781)) (node (lf 66527500640313) (lf 118759872987196) (lf 66527500640313) (lf 66527500640313)) (lf 13690830853))))) (node (node (node (node (node (lf 286739) (lf 688133) (lf 286739) (lf 286739)) (node (lf 33538393350181) (lf 17046683702) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901350691461298454544) (lf 103363622961166) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136905775456473) (lf 990900782423916606) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 918828891648401540) (lf 918836583665713180) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538930286613) (lf 136354475212896) (lf 33538930286613) (lf 33538930286613)) (node (lf 103972048137830297449857048) (lf 114359142055956) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3490077)) (node (node (lf 83573018345606) (lf 1135006070465789982) (lf 83573018345606) (lf 83573018345606)) (node (lf 1548349) (lf 120960238510160) (lf 1548349) (lf 1548349)) (node (lf 135805324288167) (lf 87971265249306) (lf 135805324288167) (lf 135805324288167)) (lf 3473749)) (node (node (lf 87046200935750735069642768) (lf 9297996777246626889772) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486430125394151096454) (lf 990893082486964236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657386792662138960) (lf 7969885240535582031904) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3539327))) (node (node (node (lf 172037) (lf 16912523388) (lf 172037) (lf 172037)) (node (lf 846773498580074636) (lf 138550948364346) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8855446076609772716176) (lf 6789077440436839301140) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2072701) (lf 990910678565584966) (lf 2072701) (lf 2072701))) (node (node (lf 3288473615) (lf 112155823800348) (lf 3288473615) (lf 3288473615)) (node (lf 134702322458773) (lf 139654889193596) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101305037) (lf 6789122477532624715798) (lf 15101305037) (lf 15101305037)) (lf 3440943)) (node (node (lf 10268893333) (lf 15301640222) (lf 10268893333) (lf 10268893333)) (node (lf 1135011022429913260) (lf 6493920523659648335884) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 62129454227497) (lf 990895282449776666) (lf 62129454227497) (lf 62129454227497)) (lf 3490145)) (node (node (lf 55528894341157) (lf 11677384750) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 127552744914956) (lf 14564270279) (lf 14564270279)) (node (lf 2023669) (lf 7231952429390097743908) (lf 2023669) (lf 2023669)) (lf 3624124423))) (node (node (node (lf 335897) (lf 1144039658604183652) (lf 335897) (lf 335897)) (node (lf 104465350049934) (lf 123158993305676) (lf 104465350049934) (lf 104465350049934)) (node (lf 48934106587159) (lf 6789122476433113088020) (lf 48934106587159) (lf 48934106587159)) (lf 17114775742)) (node (node (lf 14027071633) (lf 131948912214044) (lf 14027071633) (lf 14027071633)) (node (lf 1515577) (lf 9298122896727891165262) (lf 1515577) (lf 1515577)) (node (lf 193520556769360) (lf 6936804516513626652694) (lf 193520556769360) (lf 193520556769360)) (lf 3211577)) (node (node (lf 18143888236565) (lf 1117005965339246622) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866543) (lf 6493947545257412608012) (lf 140200551866543) (lf 140200551866543)) (node (lf 8855486620552901755048) (lf 127553684439066) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375473)) (node (node (lf 127005338443943) (lf 12080037940) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510062301381) (lf 7305586271203111387150) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852564533) (lf 990896383437815856) (lf 7852564533) (lf 7852564533)) (lf 1026919680013271092))) (node (node (node (lf 1138699) (lf 131948911771676) (lf 1138699) (lf 1138699)) (node (lf 1080961229026328720) (lf 15033172052) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14430036119) (lf 96766955749396) (lf 14430036119) (lf 14430036119)) (lf 3162383)) (node (node (lf 14161240211) (lf 1144040757645852700) (lf 14161240211) (lf 14161240211)) (node (lf 136351858360472) (lf 9298276023513268551766) (lf 136351858360472) (lf 136351858360472)) (node (lf 57731139018789) (lf 114359276273686) (lf 57731139018789) (lf 57731139018789)) (lf 3162439)) (node (node (lf 34636831121431) (lf 1117018059967332382) (lf 34636831121431) (lf 34636831121431)) (node (lf 97926090784102505085681668) (lf 990879888347234316) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2072781) (lf 101165807632416) (lf 2072781) (lf 2072781)) (lf 3539321)) (node (node (lf 11879653543) (lf 9371873829932193398836) (lf 11879653543) (lf 11879653543)) (node (lf 114912858267791) (lf 7231844330904412749838) (lf 114912858267791) (lf 114912858267791)) (node (lf 7986798679) (lf 114361557975096) (lf 7986798679) (lf 7986798679)) (lf 138547391594550)))) (node (node (node (node (lf 1204357) (lf 14362386518) (lf 1204357) (lf 1204357)) (node (lf 11068316686594672508964) (lf 1135024762163740726) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 132506252353743) (lf 7969876223440722624526) (lf 132506252353743) (lf 132506252353743)) (node (lf 136905641238713) (lf 118760007204926) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 81605370651179753903570950) (lf 13690830876) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 93091568025196665124454420) (lf 131956697071716) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136904298930377) (lf 5903651740395191353366) (lf 136904298930377) (lf 136904298930377)) (lf 3211553)) (node (node (lf 117657878806662) (lf 117653515976734) (lf 117657878806662) (lf 117657878806662)) (node (lf 33539064438813) (lf 5903597691702104670220) (lf 33539064438813) (lf 33539064438813)) (node (lf 135255501365414) (lf 91269800181786) (lf 135255501365414) (lf 135255501365414)) (lf 3424599)) (node (node (lf 123156108083344) (lf 117659287601196) (lf 123156108083344) (lf 123156108083344)) (node (lf 4899528773) (lf 990895281510252556) (lf 4899528773) (lf 4899528773)) (node (lf 16175145137) (lf 990906277968871456) (lf 16175145137) (lf 16175145137)) (lf 98965106622492))) (node (node (node (lf 1220741) (lf 1135019265209892940) (lf 1220741) (lf 1220741)) (node (lf 34637904994343) (lf 8855355991966666555450) (lf 34637904994343) (lf 34637904994343)) (node (lf 1728707) (lf 6125012668180596998164) (lf 1728707) (lf 1728707)) (node (lf 208915598884924) (lf 118761215164496) (lf 208915598884924) (lf 208915598884924))) (node (node (lf 5435957261) (lf 1035940071326973980) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 9298122895628379537484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1843415) (lf 7305631311597431685142) (lf 1843415) (lf 1843415)) (lf 3244337)) (node (node (lf 10805780629) (lf 16912449566) (lf 10805780629) (lf 10805780629)) (node (lf 138551150149804) (lf 7674512144379207122956) (lf 138551150149804) (lf 138551150149804)) (node (lf 108807751456828358694338600) (lf 7969849208440028119066) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424613)) (node (node (lf 125906229436579) (lf 112161863598126) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638012101) (lf 6493920524759159963662) (lf 15638012101) (lf 15638012101)) (node (lf 2023603) (lf 990888686185218086) (lf 2023603) (lf 2023603)) (lf 1105950))) (node (node (node (lf 1253511) (lf 1135039056419192944) (lf 1253511) (lf 1253511)) (node (lf 62125695688745) (lf 138552156323916) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511405016791359471638) (lf 7674566191972782178324) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3383707)) (node (node (lf 1543675923) (lf 1026938369496236060) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 9371981930616901648462) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305049) (lf 7010609507207108591638) (lf 15101305049) (lf 15101305049)) (lf 3391803)) (node (node (lf 33537051025429) (lf 123151745450014) (lf 33537051025429) (lf 33537051025429)) (node (lf 139650796044462) (lf 7674539165976971395084) (lf 139650796044462) (lf 139650796044462)) (node (lf 909387) (lf 6789149504627947126816) (lf 909387) (lf 909387)) (lf 3359091)) (node (node (lf 1035920284480454790) (lf 112162266251316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301325) (lf 6789095451536813932558) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712114357) (lf 990900781484392496) (lf 16712114357) (lf 16712114357)) (lf 1116991671687872519))) (node (node (node (lf 9597722763) (lf 11543085084) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 16912449620) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 101165002326036) (lf 53332287348821) (lf 53332287348821)) (lf 3326223)) (node (node (lf 83418980732527781374738436) (lf 1135043453861691420) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550600218) (lf 936826794463068174) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13134604253569890156580) (lf 127553416003606) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3375437)) (node (node (lf 34636696870927) (lf 1135039055815114782) (lf 34636696870927) (lf 34636696870927)) (node (lf 8412634141899923931268) (lf 90169349013516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584211047) (lf 990895282852429856) (lf 7584211047) (lf 7584211047)) (lf 3391869)) (node (node (lf 12416524453) (lf 12482723894) (lf 12416524453) (lf 12416524453)) (node (lf 1712209) (lf 990879888481452046) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 104466221613116) (lf 16712130791) (lf 16712130791)) (lf 927843786745823290)))) (node (node (node (node (lf 1335435) (lf 15301910628) (lf 1335435) (lf 1335435)) (node (lf 103915728511141) (lf 113262180548666) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085556881) (lf 990906276760911886) (lf 123709085556881) (lf 123709085556881)) (node (lf 1121531563521933496) (lf 8560181070686570725444) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 783705509597364358) (lf 15033171996) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103915996995749) (lf 131956831289446) (lf 103915996995749) (lf 103915996995749)) (node (lf 1117015867454570648) (lf 6936669408524805292054) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3309861)) (node (node (lf 3825410071) (lf 927843783054671902) (lf 3825410071) (lf 3825410071)) (node (lf 68723570810925) (lf 7305550241306580729868) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129454243941) (lf 990888685379911706) (lf 62129454243941) (lf 62129454243941)) (lf 3211609)) (node (node (lf 123156108083344) (lf 136350985551916) (lf 123156108083344) (lf 123156108083344)) (node (lf 5436416069) (lf 990899679556829196) (lf 5436416069) (lf 5436416069)) (node (lf 974965) (lf 1044956070567280672) (lf 974965) (lf 974965)) (lf 1089564))) (node (node (node (lf 188423) (lf 131950321729620) (lf 188423) (lf 188423)) (node (lf 91277957943850287122169894) (lf 8412724206189379584058) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327403610181) (lf 7305604288900155785236) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104597278908) (lf 15571058792) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 9731956877) (lf 113255335444508) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796951) (lf 9371972922318135263308) (lf 31339772796951) (lf 31339772796951)) (node (lf 17114603735) (lf 87970996813846) (lf 17114603735) (lf 17114603735)) (lf 3375413)) (node (node (lf 14563942553) (lf 963882476215304222) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705591) (lf 81373255860236) (lf 69823216705591) (lf 69823216705591)) (node (lf 136905372803303) (lf 990899680496353306) (lf 136905372803303) (lf 136905372803303)) (lf 3424615)) (node (node (lf 8412490009117514285188) (lf 123156980039726) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769540) (lf 81373390077966) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389599349) (lf 103365233573926) (lf 8389599349) (lf 8389599349)) (lf 837765197128482862))) (node (node (node (lf 1646725) (lf 245788) (lf 1646725) (lf 1646725)) (node (lf 11216124826914795094032) (lf 123159127523406) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384967) (lf 87970862596116) (lf 14564384967) (lf 14564384967)) (lf 3260681)) (node (node (lf 10134659219) (lf 1144031961552699420) (lf 10134659219) (lf 10134659219)) (node (lf 11511308765289750265880) (lf 1080987063388209236) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101272225) (lf 7969849206241004863510) (lf 15101272225) (lf 15101272225)) (lf 3522875)) (node (node (lf 33537319477261) (lf 139646433132574) (lf 33537319477261) (lf 33537319477261)) (node (lf 4765294659) (lf 84671790792716) (lf 4765294659) (lf 4765294659)) (node (lf 13355992208999971373098) (lf 7010555469509138186272) (lf 13355992208999971373098) (lf 13355992208999971373098)) (lf 3539315)) (node (node (lf 3825541159) (lf 123157382692916) (lf 3825541159) (lf 3825541159)) (node (lf 14832738445) (lf 7674539167076483022862) (lf 14832738445) (lf 14832738445)) (node (lf 2023543) (lf 118759067680816) (lf 2023543) (lf 2023543)) (lf 112159112134710))) (node (node (node (lf 42334217805837) (lf 98961684070428) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550840499) (lf 126458199326806) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 103364025614356) (lf 66526963769431) (lf 66526963769431)) (lf 3162391)) (node (node (lf 810731505810817156) (lf 918828887084204062) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105016045559963) (lf 936839988602601510) (lf 105016045559963) (lf 105016045559963)) (node (lf 134705543946405) (lf 6936696432321592819738) (lf 134705543946405) (lf 134705543946405)) (lf 3359055)) (node (node (lf 1318945) (lf 1144052852273938462) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 91268860657676) (lf 1630279) (lf 1630279)) (node (lf 8523735143) (lf 7674701306558673305632) (lf 8523735143) (lf 8523735143)) (lf 3506557)) (node (node (lf 15637881001) (lf 688182) (lf 15637881001) (lf 15637881001)) (node (lf 44535523155985) (lf 990883187016384526) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577781975) (lf 990906279847919676) (lf 16577781975) (lf 16577781975)) (lf 1080966174076698682)))) (node (node (node (node (lf 1597603) (lf 16107217008) (lf 1597603) (lf 1597603)) (node (lf 12685025453) (lf 125356808634426) (lf 12685025453) (lf 12685025453)) (node (lf 8265082710607389065360) (lf 14765113358) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1121530463204868280) (lf 1044956072983199812) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 927837190347636870) (lf 16643981340) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 101716973625493) (lf 138554572243056) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810643) (lf 7969687076654419230742) (lf 1810643) (lf 1810643)) (lf 3375405)) (node (node (lf 5972893717) (lf 13825064990) (lf 5972893717) (lf 5972893717)) (node (lf 139100906021045) (lf 5682263784414951669772) (lf 139100906021045) (lf 139100906021045)) (node (lf 66528037642343) (lf 101165404979226) (lf 66528037642343) (lf 66528037642343)) (lf 3318163)) (node (node (lf 12013838499) (lf 9371873825534146887724) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 990906276626694156) (lf 7047094345) (lf 7047094345)) (node (lf 974899) (lf 7010555471708161441828) (lf 974899) (lf 974899)) (lf 126452763508764))) (node (node (node (lf 1237127) (lf 1035953267547095140) (lf 1237127) (lf 1237127)) (node (lf 105015105872015) (lf 9372026955618059157562) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308436063486623764) (lf 8559982885914686996500) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1720444884832141374)) (node (node (lf 10805715085) (lf 1135020364117164060) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 963883575726997582) (lf 30239992635415) (lf 30239992635415)) (node (lf 2089167) (lf 7010555464011580047382) (lf 2089167) (lf 2089167)) (lf 3522869)) (node (node (lf 10404098780955983101962) (lf 1144026463994478622) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 34638307647519) (lf 990874390789013516) (lf 34638307647519) (lf 34638307647519)) (node (lf 136905372803273) (lf 990906277566218266) (lf 136905372803273) (lf 136905372803273)) (lf 3359083)) (node (node (lf 56628540153895) (lf 139649654702126) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495239061920104516) (lf 6789077437138304417806) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 8389566565) (lf 7231952435987167510576) (lf 8389566565) (lf 8389566565)) (lf 12080685108))) (node (node (node (lf 1384601) (lf 117653515780124) (lf 1384601) (lf 1384601)) (node (lf 132503030849681) (lf 136353267253326) (lf 132503030849681) (lf 132503030849681)) (node (lf 135804250415255) (lf 990883187419037716) (lf 135804250415255) (lf 135804250415255)) (lf 3195149)) (node (node (lf 10403111059) (lf 1035953265466703900) (lf 10403111059) (lf 10403111059)) (node (lf 101716906541208) (lf 9371972927815693402198) (lf 101716906541208) (lf 101716906541208)) (node (lf 1013430876934635680) (lf 7969876227838769135638) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3195205)) (node (node (lf 18144022454295) (lf 1144031961552699422) (lf 18144022454295) (lf 18144022454295)) (node (lf 115462010077379) (lf 7010483400919983849484) (lf 115462010077379) (lf 115462010077379)) (node (lf 1974445) (lf 990888685782564896) (lf 1974445) (lf 1974445)) (lf 3424633)) (node (node (lf 3825606697) (lf 138550545711156) (lf 3825606697) (lf 3825606697)) (node (lf 12322920481182758551622) (lf 6493974567954688507918) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8121147447) (lf 990895284463042616) (lf 8121147447) (lf 8121147447)) (lf 125353251864630))) (node (node (node (lf 774698310208405636) (lf 117653515976732) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824083) (lf 139652339056726) (lf 12550824083) (lf 12550824083)) (node (lf 66526426865689) (lf 107762072190996) (lf 66526426865689) (lf 66526426865689)) (lf 3293463)) (node (node (lf 47832447049751) (lf 918829986595848222) (lf 47832447049751) (lf 47832447049751)) (node (lf 855787295844221082) (lf 12348842040) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 108203214782563847118798918) (lf 7674566195271317061658) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244369)) (node (node (lf 53328528793617) (lf 9297969755648862617644) (lf 53328528793617) (lf 53328528793617)) (node (lf 118211393167559) (lf 990888684440387596) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523735087) (lf 7969876233336327274528) (lf 8523735087) (lf 8523735087)) (lf 3408255)) (node (node (lf 1417261) (lf 15435874358) (lf 1417261) (lf 1417261)) (node (lf 62127843418129) (lf 96766553096206) (lf 62127843418129) (lf 62127843418129)) (node (lf 13872496543863466164312) (lf 14765490236) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 13691297868))))))
set_option maxRecDepth 524288 in
private def p25463 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26a04fc03d013d38f60178e58821700fc085410f807e043a086c03f0219027601e809c812f00f404b4099807a0262041c02d0105021e016808681ef00bc07b4107807e041a07dc02f01f506d601881b4837b00c40de41b9806206e20ddc03103750dbe019836e86db00cc1b6437380660dca1b8c03306e10dd6019837496df1884724420b806638f2103c20b040e2dba7abc47719d13d5654f89bd049a26627a9cd711bf213146fe4487823e00ac2434f518aee14027a7c1a7041d3d362f885370ef53d2e1dc83f307c53d2668c81491701352e63781471a3d187e6c084e71a95187630e85a70c3d3d1e77e84de9e8b2e4c63c81531af53d0e09b81969dfb123c77e4b53828e054c5a94f41825a04ac30c4cfb8c2a185c09c82de995b2a641bc8a7c97cf2f9c656816b19f5340e6818cb502d62fba69bcc7d1a6e05345cb4f3f925e2a2476dc17d11411b9e37382408d9b138c2bd85e90d991dbe76d876e8d9b0704280462b8c4218aa327c64f0d993cf62df862c9e7717b43234f3980ee2d9a79bc5ed1d591a8e3a686a29e6b36a463b82891bc13cce01780310b9e3952798ccf3188a05345ad4f2f8bda33c61a486468c5b18843164c4399e22d640a68c429e5b14dc795c5ef0a1d3a3e62b863d96d60534683462b8c563a3c31e46fb8e9a1bea5aecb4916ba053467b4b49828e054c5a444878872121a794c62503fa0ccc1754f278bda0d32792c28b0e631cc43a686ba8d431cbc3b086a09e471aa43694e619cc21692788cf1100953c8611e83048f4303ac3d047378be2122430a46f98e6e1d8437c4f1f8e9a1cc278ec9131e370d0c4f74f198aee13fa32ac7590caa012a203c407109321240254f178e5e1d843b947698e2a19de3b486769dfb12440324751826a3bf2357c7710ea2169212bc04b0caa1d6435782569e2b061c782cf050cf5121e24380ef1e271c5c338c76b0ce1121e1cc84869e233c0432947198e321d640c5c69103153c3e06781029d0b04b4083465f9d0a197a786c4911e17106c03246c18ec21b02784c5c70ea71d843a985a49e0f1a34333c7690ccd3c163ac86909df73bec5134f038e721b4a37ec6fd1e031dac32f4eff826e3bf606280649df70cdc5024ef98cbe1dac33c4ef7890e195e02586570e35212642486549deb1c64424c7590dfd211e423884900c93bce05e80649de304e4032435d885a0d741c24eef82fa1332776c5f30c8d3bae31283370e4d3ba676686468e1f1d843874ee781920192772c6db0dad3b8e0b08d408e731d3439c4e938c4a0cdc749477b8706143231ec77b0d9a188c31e859f05d53b8672d876c9dbf03242138edd80c609aa76dc7710e451bde3be86f69d2b138c74a4b7b841a2dea76cc5e10aee18ea76bc0bb01313b561bc84fe9caf01dc72b4ed380ee0d941e14ed198f205546bd4ecf8d261b2e32b804a8d3f1c7c365464f8c9e1a7a766c5af05f93b2e2b8863a8e831d042ab4ec98c42178c31f4ec7885e0082324c6490edd3ae675c870e8c83188c3204ec582860c0a761c05d00c2063a760c57d0c811c9e2f2863e8c9b19343934e8d80963a3416c4ebf81be043a757c5710bca18ea24bc46f0899124e757863a84cf124c030849684c7099c02d82629d7b157c1974ebb8afe188c2f283410c793ae63b087809d6f188c3148eb59d323ace31185e10aee18f2281c4e30a053ac61c185f70a2518ce2e086329d5f3a643174ead868e191a39fc64f0e7e155a74bce970f013aae2f1863a9d531dd4379c74d0de53a9e1fa8ea5877201dc1e04ea38b123a863b787710e913a7e71d87469d3b15c474dc6230c793a66747877a8d4f1a9c74bc7610e6d3a561bc85029d2709cc175463b8c4618ea748c77b0efa1bba747c77d0ed91aa63a686a88213027c04e801500b2042216bc2d700963a3636486578e8a195a159c03103ca06740dc42a9855216ac1594e8b818a065a744c04103ce08e40e54e878ce23a163b5868e9d0702ac0c24e8181ba036c2d94e7f84ee0bf273ec02f0b9e03ea73dc45308b216ca6c3cd851b0e0e446c64d8587260e746c24e738a120ea47394e79833a06da739c0411ce503ce06c80f29cef077c1694e7581b204c40794e73839e007c1c4446188ca11842d94e71826a0632737cd9b0b0a3642736c5f30b6539ae110807f805a01fa34ac76b0d291b9e02086e69ccf07947334e69826a0652733c041033a073a373c1cf00220192367c7690dcd104e20980648d131b3c3b886889ccb069c18a864a8c87188c2f283430c85398e1d980648c6318c43b6864f0d9a1d3c17585530b4939863a987610da1396606b80f88de3188c19e8e591c9d192e1b285c500ee1384277872f0c961a843788e410aaa0f0a72fc05909293976215846f0895396e3be86cc9cb3391c31e44239c96131a20ec41d00ba108a72bc3f307720f0271fc4e10b8e38fa72ac2770561394e23784c69ca319ec3ac866a9c9f188c19e813d061e07ec1774e4d875a1852725ce3b0e4139262e183170c55390e311813d1c86193c3b6862d0b2e166c31f82ed1c8f1dfc722c7710d9d390e31186cd0ef60bb42cf863e9c8301dc1094e3f834e13ba171c3f3098d0b86171805f05c138f61ac83a30b9a0dc271dc77d0ef5064e25285b1060506460c88059032538e61dc837907bd151602c805f04d5150e2a180630a89) (q (ReplayFast.packedGroup 6 0x52c1e083dd02e91bae50083430bca1bac1838ad31d921dfc324862d0b8229aa764c3431d912b4e7fe8ad28dd728041a185e520720c0c13b827f021e03e481f8ca9189203fc375503f8632276a81ccffd118d27ae81c8a9f150a27ac1838a01201240f63bf903b8c9218ba4f5c4a113d52bd613f830293d73ffc0c88d711a0e188c50085e520121e043c2864d09960c0c136827704fe2bd44f580f90ea6315c21a814f118d40e624b8aa0a06f10ac21f5035817e021a819c129021940c605c809ca05f19c433c502d816e021a5f2c16b17c940ae18f8fe6a05303ac14644978966125a4f6c30504fe043a24bca851ffe28044f680ff0bd6125c53549ed897a29e2375c8d115a603ac4f6449788de1bac24b502783ba1b2a812caa11fde2972811c5b70c59408618d8632a03f10ac7f6501d88de132a80dc05904d109d613a8652a02f1b2c80b5019868e3ba280bc71b090540562e586148dfb1bf403e4a3581be042a375c4cb0dd61c82517ca3507e628ba807d00f1541404e2ec8ffaa023016407a500fa01228023bdc5f70ef540361da854aa017069c2e384eaa0130d0c39350078b961862802c36509dd400e0d982b0a0030be42d94fff82fa22727fec5c11ff53d862e98f609ff718a47fcce990c7d3fde381877e9feb17dc2d94ff38e061c327f8c5ef0a2527ae2e185c113d53fbe2be86429fdb03fc239844c9fd711cc21d4fe981fe0de42284fe784ee0c0a7f2c27705fd28fe19a8a3e9fc70c642e1862c9fc31cbc3014cd782be058c66b4fdf821e39e407082fe9fbb16dc2e08ad89fb7196c3b64ecf9d9e06127ecc0ff0bd6125e21584969faf16dc3144fd584e60bb27e9c12d02193f4635f85a49f9f07a40e84fcd8b4e191a7e5c05d03293f2609a82e68ecb19343b24fc780b2109a7e2c13d05d93f0e13b82ac9f7304a40834f4b8afa3b041f98fb91e953f062b1837085df07ec1774fbf885610ea7dec5e308de18fc72584ca9f770bdc1a64751867a1d427dcc16909993ede13b85b2909321242024fa59f4a1dfa7dac5bf0c513e862f78fa082bb1a1c0ae4fb38b8211bc7d8cfa709953ebe1ad836c9f5b3a6431d4fab88ee132a7d4ceb908993e9e3918fa58c9218a2383c3650b8a10ac21d87070e023c7c37584e908963e8e28a83770a193e8629a850c9f3f3a643164f9d833e06d27cdc62d1f331c243bb4f9786b20e127cac62907e63b543bb4f9388de1714215836508760efc37987069f2317cc29c8f910c291c4e38986b49f2317cc1d383b50a193e3e24785390c293e360af8cda9f17024c1224f89820e11aa7c3cd911b160f745f84f8583d6072a7c1ce81052a03da7c0c5c10c513dfe385875a9efb36546c58449196d3dee324870c9ef30b1c1554f7780e6025a3aec6490eb93dd60f782e69edf3dbc30a4f7381be3dc609581069edf07dc2a34f6d8b7214643004f6b83e60b7a359c6b30cb13da609880f68c0b14643024f6780e6027a7b2cd9b1b2a17f46b34f638a321daa7b0c1b305553d7e1b28e209ebb0d94237842b0b8a10ea7adc6770ca13afe0398ebe9eb301cc04c47438bce1e0c3c087390e1e1d0c22585151ea311b430e4f1989d23c3e21d87090e651d3e1f9874e9e1b02f404e4ed7818e063a76ac64d098d390e5f88167179538e60ef82d69693172c30b477d81be041a3b8c5bb08f617fa3b5c36509d11d8605d809c8ebf0d641c4475988e617fa249c621092518c631086308eaf106478647558bce3b523a8c3131c851d3e2bc8e388e9b138c7a8474b82aa2d223a2c0371e1d1d0e2718f188e6b07cc3a8472d82560b7a084c03f02111c9e311872685df189417744e989c213a2076c02701d913fe27184fe835700a40d541a9805206a21b4c02b06d10d9e015836686d700ac1b5407d804a01f203cc02500f101ee012807a820b00dc0824103806e040a080c037020103c601380f0811b00d40464091806a0242047c035011d071601c81c4838700e40e140ef804e03ba1bec03b06f90dee01d837a8c7f188c31f450189c61402342c7710d091c0e3b887028e531dc4396465b8efa196a385c77d0e691bae3be870a8dc71d14371469b8e8a1a6a331c7450cc51ac63a286b08cdb1d1433646e98e8a1baa370c7590dc11a663ac86988cf71d6433d46db8eb21ba235fc6db0d7d1a9636d86a48e271ca438947098e521c2237ac7290de91a2e394868a8d0f1ca434347418e9a1d0239ec74d0e951cbe3b0875e8d731d8435c47058ec21c12372c7610e5d1b6636c86e48e771b6439e471d8db21c72376c6d90dd91c7e38f873a8d671c7c359469d8e3e1a7234bc71f0d2d09d63b582748dbf1dac36f45a58eae169235ac7550b49196e3a785a48aaf1d0c2ab42758d6a09d2025c65b0095196632c804a8ca7194c02546518ca2012a36bc6d70db61e1c74d4ec18c463b02175c62505d50bce31282f285db189417642f18c4a0bc2314c6210c5118be310862e89d7138427544ed89c213b2277c4e109dd3a1601f8e849d7f00f476b435d80860d7273cc03f1d7d39d62be8eaa9ce7079473c4e59805e39d2724c1eb1ce503ce01780f2839701040e541cd808207320e7c041039d0e260218388870f010c1c3438580860e121c5c0430715074602081d0836f00c40db4085805a0212040c02d010103e601780f881eb00bc07a409b807a) (ReplayFast.packedGroup 6 0x16c14882dea25b00dc0af8ecea25742447425129800201ea73ece7d1d01449e1ea836c871317c42f78388a24b0a4c0dc429581ee0a5415185b2a2470a747b44e59853a3962890c4f506dd417e1d7905ea1ab079486a511f87ba023a88ec16b0462023288dc16b209143ce01390f2a233009c08f839d21e5445e03483bd00f9445605b807ea22700b405f80648dfb0e5c05483bd00d21bf4202511186b60dca887c44902054436068828901d9442e02c8061221310942ae841ea20f134c0c742d38cb21a7c1695105803e06e2881c0ef1e261202880c46301c6042a87fc1db05760b4a87ec13301e9397e02e8e5ea1f70fac7ac41898162062287cce8701dd43de1d183eb1f2d398e0648e62847708ec0e6801701352c7e036808c8e971d2c58f814b16513c7678e8a29140e0cd44984f1d9e3a0cdc19e8908a1eb287419b89fa8353044c0678100800f001c0d450f38d9619cc07746c9816e01bc04b42d98d9617f436482d8a1e301ac03c50ef82661272876c0f5055943ae1d68370a1d3049c06b80f4a1cf04bc0cb50e5825e02fc0cb50e3879e0202822c2e1208a0b9a870c13120c1419632a86530cc219c483250df9cee03d286ec3a70939436e0a380d1090d4366094818ca1a704bc07d42ed85da056c34386d4a133040c3b48480a113036407c507f81461b2a7ffc68d0cee040278cc2cb10f139de00a8080983b3ffc4954c1586ca3c62608c3e920ad2fe638f86588f1f3c0403c478d8f1a1e3c0324bf387560dba41cc13101f520d63bf8e4505d91f3e84c8ed88f93030c83f41898caa0622359c6b304a91d7e030805f0a8d195e06484248a1715c42ec8e9a841700dc1058bca89ef195c240445d8cb21a7c73b420b80763054233820a85671b8c38d420b88ba00e45fc803b182a392461082b3183a13dc03080630746042c608801b01ae073c5db820b087220e42fe82e7180913de1598c1d0076305401c8bf91c923084087845d0076305400e801b01ae0e245db820b09ee174c1b88c11087220e441a85fd09ce30141508bf289ef117401c8bf9211230142fe88390f9e10e41448c1117e613dc1b8420b807630542d385cf041617348698c1117e610e42738834856700ec60a803917f23924610845d025a0e9c085849901ae173c10586110b9a2edc6088c0505662fcc14484e70f91117601c8bf9007630543af812d08ba0e9c085801d2122142c1c4475f8ebe00ec2338c148ebf00e45fc803b182a1d7c285884283131a440c44843a122043a3afcc1d00722fe401d8c150ebe304486c8e671c922fcc27c8c2109ce20d441e84731085436672490d90256187286cc10b1c92006c30e81e9039d435e06b812702151426284850b0c2943560ce81b4a1a706e415981f10a1d3e162898f850a1943460a18300a13f16e484f50cf818a3d0a7f0cfe10f0142c61b290b0a19b179474d4fad8afa3eb2865cf9f0c751d562718754a19304a408550c78b62128c18250c58c521d742ff50c382560432385c70b0ed906b60d690a0a183128c0c9418b8caa062a85fc5230bfd42f60388300a17738ec76c50b983da0982356cf010d593dfe2ff8f7f09fd42de74d855105d542d635c872f0ea60a3421a8602a16717f421d50b189d20efc857c6f50e6539361ba83af1c9942b60f881bca1570ebc1ba465b84de196a854cf690c31429e1bc8e750f061bec1ef50a583f60baa4bccfb512f13de63c187811e3e1cbc2758601034a3de2851c0ff196d428613b8e55055604c407a49798c5e0c6c4bc856513711ca63948748a13f148c274509d826e3b5a84dc3130c5d3a7e74f863aa1333a7c2c350978c1a181c2d95095851206a2849c10b2123038c07085b2a11f01bc05b807f0ad60202337c6ed0cdd423621c80cf01e13fc62a38ff10a95422e09780f4a11304ac0f482e4a10f0dc438cc56306d90f2627883c906dd01261d9858d084d011e0a980ee808b012402380450e32120214fc29f01ed41b61d7855d20d9421637686808ccb0d9c36c8664a1070ecc1d8806300c20b9c16f85cf0c29420602c849aa0ff0f3c213501b80be406a83ec101000e070a83dc3a9071541e6031805b084941de06f8e84a0eb02fc7a150738d1603d424e85cf1d0141c61ca8654a0df115c24a506d89e20dba835c0e50b6541a606780ee89e7136c24a42a783e2006c74082a709e606e2833c1e503954196076800100f1418e2228494a0c3036407a505f89ea0dc282ec0d1029a03ba82dc3e508ce0e1282cc071010119d634b86748cd301a4047807b1e0219a2341c069012104fe06a813f020619ec341505780de02dc04c459d8b3a168482ace9b20a7391c1754ea39d4618a2828c1ef036d413e0628e68a09b13d41ba475b8cb61d6a2cfc59f05d5412e05380a51ab94126036808ea08f02cc0548bdea08b04c415850438cb21c7c299503f80b640fa820c12b05cd40fe02c82e68ebf0e8c3af50398e5e1e02812c30f10e93ff618c886e9f9717947fd4ec99c961332569ca4b07e629724f5cffb06862802375c31b0c5d05d60ba84a10956227481585610ad2292c53589db132a3994547468b826603ea24bc1371f9612520bac4a1092e27ac26984a7096212bc5508a9f113a1bac53c8a6b0b8210ac50085e314ba292c1dc8343204a03fc3c187810efe1e14379870f0c921a2c228862d02ae))) (q (q (ReplayFast.packedGroup 6 0x295a395ce5b0e5511fe2c083b90e7d10fe3b98705087d0b462dd847f05a2180a911c44b0ee511760ef845ca4430c4c316444b8bba11cc215870f0e5e112c7d18758956b2acc2918ab4a43f0c44319423b83ce08ea90ec0b901311c9e3c08726a43737f470085fd1bc1486682884a4a42f17d42d94297852e16ca90ac05d06d91b9616383650b761b9438290050ed606942fe82a901d2110a909cc8b1c6a10e47105211817e39a2907c5fb088a11cc1338de88b4b188c2d24ce99b2a33a40af8d42a41b15c47cf50b781d6315a2cec6d10b3916962a985a50ea63b942cec781216d154e2a9859ca23b15c488e520b9bfa37cc21c8c76a41301a4051807ca40f366464581531749481685a87728cb72bf432d5203981633640b28d7aa4030eac1ba4b4382b22d0a8edd195076a476a8ffc34705f9196e2ef865aa3fb0eb41ba51d188564742859c76b06ca42ca318c2730b8218c28fdc3a10e3547e62e0862123ab10ac8ea45a18aa616841754631885618c2180c305060209dc197436989ce0da2668c0ff19a147de1b28e02a3eb0d948bd51f38bde14328f8c5ab0b5e186a84fc3b90e8118c62f586308d3717fc219909e8387070c34d867ca3df177c13790b48a0315bc28f85db0a0147b606880eca3d7009c0158440a3ab138c8ea51e980b239da8f3ce8101f147961fa917aa3c710e46c946b588761c2435a51e1885a16ca3acc5bb0eb146ee2dd91ba9fd710ac7f551df86ca427a3acc5dd0eb1477603091db80be152a8ecc3f50b0d1ca62b9852306ca0fd484f87290b0d34760a38d1ca3af42246364ae588e62b928eac5e70ea51a9e11b86a70a01474e2f9850ea3a311cc21f50b58b7642d20e4c1c90345473e00c801d0289400e2e99002842301dc10851cd989605345af4d6f98ea2e3c0a98d6ea39705646b751c98ad641628e3c277063a0c0a8e2c31d1cfd3f26738805b1f912dfe6328d17029a2dfa8e1c3470609470668e8d6502922e1a6aac0c1010d2de65bc8d549a2333cc0a88b5a96f32de40a48d10a37f057c6af47198b9a14d47d084f907460d6438c51bd80ba01840c651bb8bba11cc30151b99abe31940a38d1681ef04cc07b51b7818645aa8dace730482091c0f690eca36715148d8c0c503193b1e18285b301ce050c76351af85ce0aba876c0bb04d5140e39c85029bab375463284391b95414603880848d8709dc36180d91caa414415646c384ee42840db805f03de43b2354c1c1058608dc35486c2a35b14542c451ab9ece0c0a093d0c3021a049c156424984921652822d0450555104e20b8412a353146436651a78c5a469674c9008a17b42f404246a5862e07e41268b6f1e9e1a943bc4f9f9f3e3a6a785c4191e15468e138830b1f89429613883092149468616585df0c013c4e08f8f12852b04c414a4fed8bd63fb236bc5e50dad462e02c906085670e4c15951698742462a7dfc5c11f7d452e0b5914a9e2b035478a50ff822a43fa88ec5d922d101b6036911ca14f15f485350c1893e43022cec54d0b39407e2f5901ea33709cc8cd50cd8ae24332886c11d2219447e054911ea21f046488751178152445a11dc0bb0475011e08d80468cd3028c334508d8232423284ac1db2129409618490249ffb0c5c7fe4f8f8bde3e3a7b6c5db1ed9467e1f48f0ca31b07c48c643c987660f22893c31f1cfd44960f79124a2430ebc8905115875a449a14fc131053d1d562bc87548d07028c341504b8152412a823c0b5208d1d362f0874c8e8b044c3a2406f80de44528cec12f20c1082e01a820a9f2f0e8c7cb4e73806239ca36bc3370dae3a4a8cdc1fb066e0baa8cccfa5219945fe13d917ea32f3e7c8665103823e440a8cac3b509393bc60f98ef0856704641ab844906d60acc24142a3826203ec15182a0a327030c0435191874a0f941c546db806e046432a465d87ba02a4330865d0db6199c1bd80050121463e05e83e91eb141361d7904ca31b13d40dc518b83c646260928654a30f03048b551859e02459a8c1c0c3079e4162358c6b10d25460673d82669cc707d4731517f84f20082833c19d20cd45f61f480bd083d45ee1dc83bea2f316a42d68618a2ef04bc0c6514ba23603548a5508180ba42028bac4a5085a1302444c311111113be3ba8f1f09dd45ce05c8f58a203440451a84a4a2e304bc07a906101ba12928b7c019003a10bc0a284a4a2db02fc8b5c07100fd45a62db90caa0d3044c834506b88ce042a38dc6cb0e361212073c0e720d5459e03480a300f5002e00581aaa2cb017c02d818ca2c700ac1cb86caa2c30e9c032511f80da447a896c149004a02cc08a912ca2bf182c3088e80a0b70e9482d515d874a0f9c1c2515b87d6415a789c0ef1e26120a8acc13505bd455e2618190a2ab134c0c851538d961a4c0c350e38186438a8a8c3e9017a02628a7c4d7032145361d3813708ae135c24a4f11829a01ac0578f112279452e7288100a29304e41735147829a44ea8a2c3af06e13ffe7ff8184a28702fc0404e8781da3a1c0c2514186b20e8c1b643cb8796107a89fc3ad092944f605783bd00f544ee035807aa2730e441bd4f15822a057c78a8102832b04dc05c8194a26f0e9c1c2513580de02dc040513381b243f2838c03b20e1004e006801300c939f673e80f485433a0407a429385420a4c2d9513180b2017424e512f80b2) (ReplayFast.packedGroup 6 0xd9457f4c178eea1bcc57f4b0580b2107a35ac5190d692bfe1f9917a95e701642104ac983560ba44518931069a0cd4257828303221d6e0be8d7c8dcb09cc19a8fc48d8315bc2c346b58eba1dc2275c2731e51111e54a86b514a10bae270875b0aa50b0e54a8523154107160fe82ea83573bac360877f1c8a06ac2dd86e483570b0c0d585d1088e12a416181c50c6d111e56482c303561744360877f1c8a1e0439781c50bbe0a0c31b847b0c0612ac57984eb244a2624223899295e715841614ac98d821dfc72286e5912648944c641ab8d821dfc72286e510de06ac4be46e5a04a466a360c569058513ae44c86e5111d06ae3c0872f0d820cdc2ef8273059606aa161c2c309d60c4c162c77f0c923e0444942c38efe391419b8273114248944cc8a6f0aca2a4c893855f153d06ae8d082c5058607640d5436f86b20dba4f2c3fd0b1520d62b885868d6315f484f46ad8d5a0952166c5df0bfe180c2fe84cb098e02cc1cf82cc8d3b1ac40c244478e5e1a72145c119213106ae3c0872f0c061dfc72286b90616468c41a828b0b4a0a340d584470cfe1d123c3c6250afe07f43a046d18ba218da34ec47b0dca180a166c2cf059a3b3a34bcd7b02ae2e4a2cec3f31c11154e2dc90be8853407c75c8fee835706640d541c5838a10a41838a6f09d7177c2db8ab2838b0cdc31c85fb05d213ac14082cb05c20d346f241ab8d3a1a5c0e28f6d035513ae18384eb0852154c191898c8aa710a44e944eba3363b943c38eea885310a418385bb15e60cdc13984eb0aa62a7c89385651525154e214855f09d515362578a7c89d70ba419544298852156c2dd8307066e177c13985a50b3a10ac39784b1050611ec2ff85150a9a0c8c2a986d703f613ac43745538ae215dc57f8a788a9b15a458244298ab60c1c2ef854d064610a4141847b0ace1b442b8857d14b910a62dd83370bbe09cc25485a5085210ac60b857d0dae07ec257898e8a9b156c18383370bbe1534141847b0aa627944ed89d10f0a0fec76a44eb84e61b5c2758ac8982f262c0fd8e46959307ec47a46d1866e1b5c74d81fb0f0a262c4c4864d05c5153625785bb066e177c13986250a9a3a4c2d085511d361e0435c875308562b222a6c5bb066e177c13986250da23b9435c87870a9a2b2644a8ac913a92c16174832495ff1dec54b49e58a163a6c2be89e48dab07ec36a4af38bbe2aca2a6c42b0ea6153474d4af18afa3a6a564c5bb04e648c2559c3370c5a47bc7cf46d58ae21b5a0aec15d0da91cfe0a88b6a8d6b13841b286b48e4f0d0c393465b8116305a179c9fb05070bcc32d8283068e26dc4928af10bf6225c0c8873f05ee0c7c25f89d705c2295c165808b1ace301468f814920ae2e2239fc5fb0322225c39f826714e62bcc239870d1bfa3654381815523a11cfe25e82839516188c57882f30bbe196c19885fb05060c1c18f89d705c20b2c1378aff241e42d4539878109761cfc74d42839516196c198828314e61c9c492428395e215845408a8b0bbe196c19885bb0ab62a1456491270f060a0c1368f1f13ae477c2e8856715652bce582892495e32bc45458af315112c1680f8a7295e7249425e8a73160a407a578ca890bbe196c19885bb0c521dcc3b6870f1c763a6c2be8a57124a407c25d8a7285e7225c91b9235143a09cc32d8331124a12f409e8af10da20bcc2b492268d371cbc2dd84e10d352bc649282730c4a177c2dd85fb04ce29cc215847301fe1d4c5788e7915e548de91a8a1d0cb60cc45448897062618c425e8a72a46b0d3432d52338626225a8f7c76d0aa2396c7494ab58b7647ba34dc69b0ea52ace55a8ab295933a6c25d8ac8a4630b2c075830b05192ad62728ab51ef148be070810e8e4f407c3878726a32f15c48cb52298d720a2a8e8c5bb23a1428613b82b101b242827edc4e11fb63ed28f7c2cb04de0c648144ac98ae215f45644ff5885a3fd22a9c2cb066e09cc2ec86250b3a154c8f75225861e466a723c33704e6129409d8e470c7d449e912850a9f4707ec36b4eed8772161c7d183de8a07140c3884ee98c523a6473a4c69862618c2389c3b3083d1ade2b891988d3716ec291869a8cb727ec63492310bf648a43898897224e275c07589fb04de0b2c17085bb1dd23bb425e83071506099c539828d09c610ac239865b0d6d31a62fd92290e26225c89389d701d627ec16582e1245e31a419090d3211203e407d8d631a36005402c814900fe2e0a918ca8b06862492917c5fb0e26225c4fd8e7f13ae0b8416580eb18d209fe84480f904fe0bfa916c62503f6427a7b1c5bb1ec5391e72382f28e2727ec50e8713151609cc9148eeb245a2a149128561150148b62ad92288e271c4c50e522b83821402389c4bd0c4a17ec133871314e548a64928a8913f648a454585bb1f4a4022914c4bd14e62a24492842b13f63fb4582c70d0c9216ec314471393f6249413984730856177c2dd83351fda2c1438951438bb23b2a755c5711d551a86126900b0d423d3a82ac13d1a491cc60389142849303ac13881a720161cc4147421180ee0d9478f86f30d461dac1e282110a2a0fbc1244c89828e322241ac33b0afe07f482a44eb827a0cf441a8e9a8507148c2ec85bb0f061e049128f1f0e5e13ac1418600a44f07ec4c852258a4613842ec86230b761e0c3c08f1f0e5e1a6c3a9473f8afa)) (q (ReplayFast.packedGroup 6 0x2b8e3248fb495b3173c44f48e98b9e280c2e788e915b20d0c4964ad991d22a4c2da85cf0d6e2a72508c5710c8123a647485cf14be12fc50848e98b9e24b42e78ea9142212cc57488e902fa173c56c8a93142212cc574852d1f6a1ddc326901d097a2b8a754ca930b9e3aa41fd8a6d113e3e043b78eee9d5328442e784b3150d3a1e1fd8e539f021dbc7294a938b9e17445514a9181921082546cea923c928462e78aa493fb1dac78b862c937303442e9c11b1d0d14b62e785d30a5a2a4241ec5e5156514b629685d314d114b654989fd0bb214b47c0876d1c763b2a296ca930a5a3e02418c1e308f6131c1cf82d28a5b16d44fe85d915262844179847b0ee61cbc301877103c61c1452c87770c9a1db471d89b90ba613ec2d3899b0c76131c22581210afa02cc1cf852d0e76012c41884bb107928465498a110b6a18a2508c5d313721dcc2d384af089629d24feca110ba62a524dcca110ba62a542e989b9151a3f341a089fc9f9b2a4c2da8eb694b3009c01584429423284422342d38996131c09080b305a52846508847b1526132c39186491f0128462e9892702fa22623aec75d1f0126e62e989b9200a29642e98fcd142140162e98a59200a0d1c54a4a5994b20cc454985d30b6a3adc5464a59952616ac52c901f05fa0c1c2ec85b51f5a18b280fc5d3200b401450f4a59a03e174c52c501fa03e12c4179501fa03e40942da8a930bb6174c50885771f4a18ea508c215142140962e98a8ca03f11ec2e9901f0eee193444c84cb02fa249a80fc5d31372174c54985b50c5a401418385ab23fe287a802c28313f91c2e2ed851f21891406280870b0c512a4e2e985d115253e7e030805f0a8e18727c9c53d0b29081610283c29caf0fcc1dc8f9297f32fe42984e47a28639061fe8422972f10746c84ac982d2307a4cdc5c108f63ec23b3c0730289186e2f8861a8ec7095c0ef81e10c011cce1fd8fa7098d1c262ec863a8d7f09bc2e486ae8d7b3a647c046998cf61a6483e46bb80d20232302c21d230d085e10b90d48bbf0eec8a045bb821a041c2f890908587375c63384391b99085610a8aa714e2177c56489e104de228c2dd855b0ad21584161899b16122a522efc6bb1dd628a413b830314e208545538eeb14521aec35e84a9151611ec2e8856714a209dc2ef90a1034a391c2dd83651d721ccc78f87090ec610ec221842b01d229fc1568ff5058e181454d46bd94e2228c2e8856714a215840c98569152a4144361899b06ca007c03b8373172d1aee1838a711dd628a410a8aa7063e27842dd88a3159209bc81486bd0e121aec37980eb0642266c35f8a5123a229fc25d8a631cae390235fc30714e23bac5148215154e0c7c4f085bb11462b2413790290d7e1d9c2558f9f094a10b48dd8a7e9f3f085455384ab14e23bac514831f13c2228c56480eb0bf60b848eb4f79a0a20c0a584c31516113c961a88e7e842b08544514f03a4521dca10ac21513363c0c2db86290ee61cbc7bc8a7f14e23c943ac4f798b6e18a453887730e5e08544cd8f030bbe3c943b88e40842b08542b18f030b6e0c6c316877314e21cbc2ef82c30eb21dc453f8e41895e2a2a10ac62714a20854720899b00ee12b47bc4e41842a2a2c78185b70c521dcc39785df14e23c943b842159e062a842db8a510c521dcc35c87751e3e3bac5148a71156a477c4f08a9504ee08542b2899a842b29442db86290eea3c7c53891df152a174c3b9872f0e0a1a8c379831b1d4e298c10a8759096a29fa10acea714c601dc28a851f15361dec53f91bb23a20b1c07482af034a085472085850aaa0f02781c5b71f3e1574528855f13360c6c31687751e3e1bcc7818559152a1dac5384f039f8a01dc80284e71e060f0a802c64b14e13f162ac8a949f3f3e7c2ae8a509f3f2a2c7eb87750eee1bcc326855f1336395c531893102fa12ec7d58a7e9ef32e94828806f206a351460f8d9902c224c2792c56505853c0e1dc84b114c53bae0d5828314e10da61cd83689dab054c8e5465d87221972036c0a700d92bc62f18af09d731714802476b8b8a1daa0cfc19f224916e62dc8f789617016c2a54b09a016069c7924af389d63c0c9154ac985962782286c3b1083d0bae2f9850c85d30184579428385060bac2158ac90b76225491083130eda396c372892285073ae4141847b0bf62b2413382eb08560ba471a8a7d0ad212ac4c78a45112a01dc5d191931c5e12fc1f98a5485d7177c13982eb159217ec75c828304ce11ec5848b0a9d7312cc1744b0b8b7618943a987730c510bae1758ac90bf62c2c141826708f62c22585c4e11d7211cc58484cf16153ae653e856114e90bae76a82eb0c4a177c13985bb0d5e1c347f68eeb0ac2249a175c2e90c4a09cc2dd85df1d721abc1758ed51dd61c347f68f298ab624aa775c6250bbe09cc2dd86af0e1a3fb44974ed584e616ec31285df05d23ae45648a7d0ac229d4175855b14f13ae623d844789660bca174cac903560ba42158a7e85d33ae41748ac90b7606ac2ef82730c4a29fc2398559088d3ae62ae82e8960300ec01b844e85d306ac31282730bbe16ec5508ac914fe11cc21582eb152a0ba44518eb9154e0c4c91087730ea62c042b2832a9d7318942dd8aa114fe11cc21582eb1c8f158454a4ac9897a2b2235ac6b51f69379602a8031005e014c17382a895ff) (ReplayFast.packedGroup 6 0x466e06a828aa313136484c5177872646228b0c3110c5911062158440a24f160c2a34e519ca21d12892c1291469436626a909ca17f018407a50a7879e12b2852c1330762126a850c12f220d426e1e79192a13304bc76b507d818e43627bbc23d1eed414e09a91b0a073116c0865037866e26b234ec12101621a7412a4ea18b123a843165029817245da812c2f70651407e0f581cea03b018403182dea0070eec1b944ef8b7e13bc7da4fed88921c6a7f5c2e700c612727d8c29d10713eae10a8aa495c328a45708aa693fb17144fe4fa794520ccc503472ba0161cac8524f9982fa24c27bfc05500a209827b0c17d11452b3e1da8ff08adf15bc2b98ace9e47017402d8546808f00040234ef3a2623b861d884248d4307e43504edb8156046c0a981849d2b0ec47794dfb9a9a2dac1048d609be3366471a84c51c6130066008ba48f1b0c5c18d878c998f1d3c37c87548a7f14fc2a08064980336640a98149191641846a2470b8b6e1c2a5c5c3b9214d1c262be8708970714dc8f94b0183d2072a57ac26f059642d2405c56b095906b610285b3085e06b401048099012202c03246898abe021a021c04322c116760ba859c85df05d46cc415d861e01dc0ae82ee82e71a240b942ef861e0bba574cdf118ea10e46fd42378af608da315c57f0c552b3618d862c8c630cdc3184a5982a62e2a488c6f5122127be2f18e9a89d3179c27445a58856178c2d2483190621db24b6cf811e2e3ae2315c62b12da166c829496d9d36165c3154943866e4332488c4e10c4a07ec2ab4237866613ac0e08f23046d1ad60f881b68bb72e0c0a48d628ba3334c0b28c068a9b30040b28cc68a5b3ab413144e98af23a52226c5c901d60a3a225c0f921122bd2223c31d238e09dc80190e11ec10ade1028031005e0aba108c20500aa00c40178053235d0816223820515d213a410885d10b4e12cc25f82f3056e14b44a4844b0e4a1132296d2231f010ade1028ae9042212cc17984e90a5a16d414082b709d20814574821109660bcc2e8852d097e176c56685190d6a22fa226c2d3117d111e1028ae909d2084429685b50502113415b8446889b081457484e908e614b42e885b50b4e27bc226854d12da112c488454d89d2081457485b50a5a11cc4f785d10b4e1534488c7251222174479f454d885611143878fed0a9924461028ae905e613a423984ca889b12cc10842d382fa407215bc42b0bba11cc3108f811fb61dd43b987771e3e1c14387872f0c9a0d8c52c8b01089a1d648dd852b056e0b4a274c4e9097a0842274c2050422244457484b305e613a44914529980a33340b28d6689d30814574847b1f021ddc32684cb02fa22521b1c3630a5213a22edc9490bb6250a749cee11e7927be2ee83790af227ba574c5d114de08442598211097a08142da88931242299c532817d08ee3ec22a8c5730aa113260be84c88ecb3a4c3b546b582fa1d643b2901c8bb7176c35a42f1827a0bc2474c8e90ed52b8618988a2842308441028215842a281a56cc17d1f5526a61a189a895730d0c502484986762122509c473141f0d947c08f991f7d27be28c8f7e9223174453e490da3be23a678b8f8090930d044f748319c763aea2a8c52323b1083e10980ad041d1536509844b141d0b3623d82f2842315441028211059a0bcc29685d10a9a20c454f8523109115362a688318aa217444979009140915362a8820504220b34179852d0ba216d43c187811e3e1c14418854d11d2243428c8848921b157455c48e986ca3d8c7f58ae08a9b081410882cd05e6154422285d10a9920c62d38205059a1e0427d821105e615442e8883090931e0439787590a9920c62a6844b15311546296855115d23b622a8c2050bb216d47fd852d0aa21dcc7da45518a5a2ba42a845cf868a0d0442a4551859a08142ec85a70c7615f42a8844b0b9e40243d3c9230ee312ec48f45cf93f212ec4fa455192520d0c4ff42cf81b20512166c5d114de0b3c490421184220b3416785d114dd0b3e10285d90b6a3fec1a189f6859b084410285d9050216d423d82cd059e3e044cd8fa70ee605f4382872f14b21dc4301879910610b3e296820508f60b3c16684c30ba2280479f901e859f17648a190390aa50b3610885d1040a11ec804877f0c923e043c2864d1db6132a108c5cf040a14b42e885b512121764489892f12421ea43d68f8108f6266c7fd8fa7098e1dd43b9876d066202cc3978e3b238a1dc42a98603059a18ec60e88f50a5214ac16785510afa084442447a59f0224822e7c2050356174448882050356173c7c0909b10b9173e10282810b6a1ddc32687730e5e176448687a50f4e11ec3b888310c0508162e7892d040a2b640be84c311d2174480fc1911b32157425650058bc6234a749d0af15fd2a4e2379036840b173c8028aa515260812559c31115652a4e2ae88e8840b173c54385cf14da14b454982050eea3ed2526c4d3094908162e78a4d11d2173c102855f132d0816258852d15260d9478f8eb909c2188474986f30772081435845558aaa0812108c31b0421167e320863f0aa2167a802c5cf200a12fc52f5005897a23a42e78a6d09662a1c2968a7b0aba395c5264e938b9e297a391c7030e4510ee215846f0875140e28184509cc3188c1398e611d253f361ff83c5015a162a754c365151b2a347c04ae98efe)))) (q (q (ReplayFast.packedGroup 6 0xb401886a30f6a09343138c330fd61f541a58fa316f6367a313c561102e008c028805504d200c431387be8d4715a4301459f9046167c3c1873d06c6180c2b0845d0afe207c40b85230b1209343fd459f8b3e117234dc031006646b427c462b840a3952313c1a71b490d8e1b1855b104d180e1b188268c0303ac62945ff8a2a3a8a2eac5c10d6d169607591d089c70cec27145978c52165c76545a387fa38c22cfcebb0fa9154e1a087d489c707f43154363a12a0d8c3ea447d841e1ed21b1c02306c61ee222ec0230f7110ce2ae87fe86c71af475d42e584de3c2215bcfa51d950ad62b883432331083e1b2820e84a7396c71d833d0b3d09263c1873d1069063e2e2824880470adc0118253056a30542af9095031e1f5440f87eb104e1af44a142b78ad20ad60118253212a063c3da87d5056e0ad441382d10fd63ccc18391a70f550b462f28ab2856b1ed4129802318661fac15a830f0f2d0ad601182530faa30cc3f58273031e0cdc84a82b70f6a3e8c2d285710afa203c15a881f1e9a200a15bc5c50b82205c2b08826856b063c2bb8561212a20fc2b3882d0f3e00b4019836500ee2e62146c5ef0a6e33ea129d0950046063c0298051006200cc02a80570f7e1724129828d102e15842ac85cd09f214d4413826b10363adc19886e6851b20ec3da42538f7e159440b82530ad61ffa129d095005e00cc1b2879701d631fa107cb6f1e2e38fa0d5c5ef0a6e1852011c18f0f42208c2db8851051a008c3ed81ab0fe248943e18b6f062e069c165826f1e05008e14687a110a2063c41185b70bb208a401182b50f120adc3e9831103f6487c3ba87731e3e1a8c3978363041e0b443eb855d0fc615c429185530c023a8c092825285a33c7c2708623142623a47b186b10fba14543f0877b0fb1083e1b1872f03f617643118271034e3d3c168869b041e1d8a15bc2b5051a21443d08823244a1eec5b781a70eea25b478f87d72016148c2ae87e2856b21443d0805300a2015402b82b50f1a0ad491287a110a20c6c411818f03561e4a15ac18f0c461e8441185d9051a13840d585b71e7a1dcc3b68e3b08660ad43a9842b056e48943f984bb0e121fba15bc7a11046063c2ec828d09c2188c42882e50f7d0ad641182c7051a1e840c78f3d0ee61c143ba8f1f0c46176442884e105ca16dc2d1826d056a0adc8cb87cd0aba42cc3e0443390460a343d0818f1e7a1dcc39786230bb2214427082e509ca16dc3138f6d0c0646ec219875304da10d415b85d50f963fd43e2443580a60154173443380a600bc0198055086a10cc1738c6a85cb2dbc18b82cb04de4812146c851031e1e8441185b70bb2188c029803300aa1d343b9872f08ba0b9423e88330fbe1f1c1658317051a180a23ec45d0e9a1db471d818f104611f42ac85630bfe1efc3a687730e5e063c3d088230b6e176427187d10c05138e3d08851062e0154029845d05ca1d343ba86f30ee6138c0c788230b6e1764311803308e60a343f087dd0fc61f5c3bd87d91d4e1e42146c6b9059609bc85a828d08722be22ffd143106d11f63a687730e5e1e8441185b7031e176428a86010fa21efc22ec74d0ee61cbc3ba873d0f4221440c788230b6e1764018803300aa015c1408205244a243427c85590ac614542a486010bfe0b1c23682b70b5e16c422e87f10fee1fb423985710b0e1fcc1fa8f890fdd1176092802303561f6c3c487e308fa15c42c4825384a61172486c8330fbe0a0c3fa474d8f42208c2db874c89c71e8441185b71f4a1e8441185b709c61d3631683071bca1e8441185b710a218b4029805100aa015c3c644e3831e1e8441188510bb2188c3b9874d09c6205a3a6c7730e5e1dd439c818f0f42208c75985b70bb218043a682b90fa9138e27180310066145428f84f90ab208143f188370f9a0c5c57a48518f6a157c40f90950f42208c2b58565102e24343ff47a1904e1e842b387fe9077069c0298051005e00c402a805710121e5c0758c5c8fcf179473047a18f42158440b8823212a0d9402a805305ce01443f387d505061fec0ff826b10760b2c3df92250fd520ee01680310066369c5c282091b7d1fee2b487b48fcf157c3da90950fce48943fd47e786ca015402982e70f7e00c401981a71b4e1f4616587d48f4320ec42887e7244a418c02a805305ca1f4401787a118dd3f5e3848e991fad489613b82109f13014c00783831f11392e1718e4b0e11478e28f883e9e1313847844c4998a22d940a68d0097cb33e45f28caa831f20ac029805100aa015c404879700a60144259818f005e00b40198057097a125440787ab102611bc0be8d7f1b2631442508c491a01365e6c091e318a531260a6843916c9187e30f8d9698670c7c7994b29965231240a48c328ff71fac14187d48fcf1f9c14187faa12b014c028805500ae2022831c7e70fa20b2c4284c15863a3cca3aec5c518291d663ae875887470d5c02586ed20c60dea005c4e700160da21b7c3a306dd41fe012803520fd19d684a86752219488e4df89ad867a26b2910c68b241f08141504fff82be04547ff4f059e0a06128f7c4d31cd1477e1ab837a8387070c08040479e0219c4023807aa07304b481c51d987221b2a8ebc3950d953dde05d8f76a277052489d51cb828e034487948c5918623141bc88b6a35f0e742018ef50901468601d83930315) (q (ReplayFast.packedGroup 6 0xf12028c12b00a100360068e948a7f003429f41ad801a06b2021c00d0085104e00684128f57003476347a1801a3c2a3cfc00d22fd1e5e0068e628f2700347a34791801a3bf23c6c00d1dfd1cd600687348eaf00343ab4021801a0082032c00d00c918ae8ce862b05ee06443b1c4b3069918ae3b180c501721e241a8834d0abe18ac21982428f1312cc0c84763840a1e243b1878d0bda185c30a84d71cd11e363c4834d1ce2189a3c4c2051ce20bdc0c8818d09223c9c30c4763801a08143b1853f05ba04dc15687798b5e18623b1c04f03191d360e086ae87470e3c1d147498d6a1872396d0671b6d1bfe5c882091b511abe2748e9715e107460e88fcf03d618722e3c4e10b8e09bc35746f98b5a16a442146cd801a0ec477346c39c8605c40b48cb6880b046422483dd235d01f603480a30cc219ac37f807d0122093420245538076154a02ac12100a9011e05580468d7703547ff400b83ba002a358c03b22ed16662df8598806700ec01946a5868a26b2351c129220d14062db850081db044c076469b871e477a33ac0a30d75189e1028fc28c0708147db42ab840a0aaa158c20505610ab610282ac8b7304c4099861c8b3f08142dc459b840a1b0a2ccc6211fb5049e10281268b13188484f45818c461ac210bc2a5042d06260ef818881db033c076457f8432461a2a9c0b323b115264978913062223d2047c08f06360c644be44ff906218a2275c175144511fe6768c1f02ca366223ecced02d6307a22ec1611791110e0af8cec887b0d9470c43f78b4e16a423543e38b823e9476c408987720fdc04483e2886b157c219c5591ce50f86099837ba1de0dec2f8849486f704cc8394199833219d2157c205055d0d8e1b182cd150e11bc4ad4363929e253423b8952869704ac083810d08d24242019c3950065023e7fe8874800b19b4374808f000a0dea199c357071e0daa175c02501461942146c05d00b61522132c4ff0df20f7a11bce0718160f74704422f815644ea116c397073e385a115c027004a2c82108c133244107f62b9873d0df60fd477641c5846608c46dc409b97fa2fdc1178c0a80af31dc0a98b9080ab05240b08e8280a70e641b340518e5a410410285ba806700a481340318232040a017c3fd07ea28ca016c4430b3210f2011c00d00ca3bc40fa861680230534886400f857606a2006c00d0136008c3dc87eb001e004421a400f8faa11f4007802f00620aa41838e9309d50046006857e801f003404d8205004601440168011006200cc02a800f0f6e1fd42b184f90aca15640e587d30fda1ec413287f7049a014c3fc85350f26288403b81c116e1014e0068023001e1edc019809b0fea15943d880310ab21fdc1268575040a13e428a847d0b6e3a8a007c00f0aca205a007c7b508fa0c440e2847d06221174011801100aa072c0fe874900a6015c19984eb1dca1de431685b7001e210202bc7df0ab21f8a029c09b040a0d2c029805100aa015c2c18575049a162434d8515108e21048e9836283fb11f4722864909d618b42db87e4838b026c0068205006200cc40b84f90ab214d40fe881e801f00c4019809b040a13e428a855908fa166c2db81c5153a1b4c29a87390fc61b34425400d869620ac1158053001e041c04d8051040a00bc0188e55031a0034011809704ee084402a801103960c7401687b90f6a1e5c3ea87ab049a207c7968433103601dc0e08b1116b2059459d422b8136008c102802f0062395418e8f7f00a601440068097031a08ac25c87b90f2e1eac401808b17be00bc0168b1302a62eba115c09b00a2014c102802f006239540c68023063a3dfc3dc87970faa1eac409833f02fa355c17b859e839b2ce40b28b0c813708dc011801100aa0a342a9809b039a1454115884f105e158c42285170c4e2132115c09b0ffe15ac3da80230f721efc2b186030d4a205a0e6c28d103e117404d87bf046e15d441387ff0b8615ac3da8317049a3a8204dc6a310061174301847d0f7e18842e1862907ea16041dc805100ae0a3435183bb0842154c00680230136004402a87750eda1bec39e858b0b0e145411683e115de0ddc23f82eb045607345fa422d87ea008c0088055045a08c423f81cb15ed1cbe2e186288d470d2c25f882a8c07207c146c28d0f7d11f611b8826851b08dc4138559102e10cc2af805300a2015402b847d101108de011805100aa156c2b482650f721ed440f824d046e00b4018820d9b8a2e041068da4846f08dc18f855300460a34351856100aa015c30146a38ab6207c11b855306461a8c18f830703fb008c3dc87b5049a07f2373c153028e2d1a351c02300220154313c1cb23a5143e2b48324846f143c2a98023046e0a362f98cf0846f156c14641fd80461ee440d87eb0faa07f411b428d8a1e0a3418380230c4e208c3dc881b0fd62bcc3ea46278fee2a743f18283106d0d8e1b191e28a1f0c8414685610a1e208c40b881b0f2e1efc3ea87b50b7a146413782cb1611143e02a80230022072c14685530ac2015c2f9850f0ab6152a146c3070aa6158402a85cb0bda15a43138cfb051a145401187b9102e1efc3da86a1103d189e2e585530bda158402a805719f6180e2ad85468b3f00bc0168f308aff154c0118f2e8aa70d2c41543638a461464425434b88ba154c22e83630c06167c40f802300a20154134857f0c72) (ReplayFast.packedGroup 6 0xaf416a4b19963238cc1ca8e2496330e7c1c88e2c961f2ffc3348b8095ef2bdc05580b316f92bde5ad80af1ab91bfe57b8bdf01462d6a054c6ff01522c62499c3fd07f624ca054c0af01522c3a58ccb6301462faa37fc0ab0166029458c42838dfe0a0a591cd0717e205ac65b4b21983205946734b13824204546134b11836e0aba05bc03d016e0192586d04b208e2fea584c913066e24c257cc1ed03e60aba57bc0ab014a2c4a57ac92d0a46249a579ca21142e1d5450d4aef876a126a3e1c7c3131126ee12689ba812b02540654ab3984e311c0b28bb0952735044dc8d9094b3333468f816b180928e66a08d9102be339a278c4f10ad9253608d894c945f2eac6168165184528b61fa8a569457029c5f54a0b97ae059464e49af902a399c15849ad823606124d4c035178d269605380ad161d0416067810492fb33bc0b28c20929b047c0898cb2921b04540918c28920300ec8eb48ff932209344db42d987420b6247dc23f0691236e06184269173119c08748ab8f8a26fa443c037004e194433b8495088a1d1237cc745205e41a2363c3971e2119961cb83570cc919be1ee911f0cde1a6a0a8cb6502a23402362cdb503aa370a041c3d1010502360c28f070119040623186f8800f076c15d90ff0d8a1b1c33b8695000e04023dac5e30f690d06443890b068223fa443c34513511d2e42781570e9517de2fb846a90f72f8c67b816b195121460a781511641213e5ae8b28909b20948e6484b993233e40b28bd2909321240b7816302da2eea424cbe502c2057c5e140038462000a412c149028e2cda004c90313ae05f443a4001890e10e400080090cc914260ea81df197110162b4826a826b064426981910ace130c2f685cb0ab6158431b85691e7612dc26c84d7104a186430a813503ee06348d89035014202e48978f230b66444416f831f053a0d241218509108e38c49098ced183e38d42028e2a908f38c45d283bd1c4120365ff83dd1ba11bfe5db83dd190508360ed81df1b49081e10682070dfd0a0e6378bb7188230ac6308117101909e643c85af0b620a4c14185690ac209e2141c89f050620ca422c891113a225c44a88931d0e2282141c283112521061d58426907f178c43f483b9066215c41bc33510f120ce13b888490633d6c0804297840a0a5a006c03d001920be06a839d23360b343b4482d96c208246a4482b80e60912414c02720c90f2e06183ab0795209e27a821b1ce5209684890c8904704dc24a48219d563fdc549481f88de108c755481d88de390475543838d160e0a378c5e30de1206e21585eb1fd1206661a8cf902a62d2a40bcd7b18f2051c69848158342073a409c87b116a0cdc44340fd81fa340c0af816517b520462628d40900309c4400480f81760192406c2bd229520266378c5718822cdc6308c2b02921c02403cd671bd213146f3480389ea42b20aec13d02fa0572400c26f13e5010602081eb00c911367e8844c8fff37cc9008df8831304840c447e98d1642a21c1d1e7107203ec2f78f9e86ff17c41c1837f1edd1bd637a8b5f1ad2056462546f58fd2055437a47fd87fa0fcc45d46b591b622ac1fa88b884f316bc13c86b516911fee2f78546805f00bc5178a38805f00bc51683fb14551fe668c8d410b0a351a3fbcc190cea2e823fac7f5134a0d1448047f586820d0c47d47f3805600a40128b6c82e703fc0b942c78a2a0b1a3f8c06300be12523f7c57d1d362bc475985e51415139e273839b20851fb62f18ffa8fd70ff476447e994b231c23f2c279036d1f8e21692168fc3339c8198d908fbf027c04e801700b6072a3eec1df03151f6e102831f0c6d1f66266876f0c5d1f5e02c82de8deb312c0ab8b2a877f1bd41df47d586ca3c3c75c47d380c23f1a3e8c1f103ee0aba360c3fd0d811f367d28eaa8f97009405686ca8f8f02e487d4769823212143b480308f8b212481b89a68ccb44f41de86648f87292c12689ae838717342d9400383aa1a64335808d0002000c0e147c1826644fa3dfc1ed05551ef62f785350f67173430b47b18766109a3a7c5071ccd1c0615e86ba8def15942b184ef810a021c00a901089db0094014802b004e316c59183d518b104ae81e8eaa805b192c40c802d101a13b4412855b0ace204440e87fd0256158440a44ed805200ac25e88291db213bc3bf88150c921eca016c811005a205437b87fd025620743d8855b104904ae27690af02551bde3d88567104900b640887bd104a00b44148559103a1bdc2b387fc8def04ac37786f70e9e1efa016c02d100d04ae012802b025500b623787010056009c01647bd9022009c3e088291db21e0438287bc8f83179c25f880106f2201c2e0842b1cba3fcc8f547bf897e20023dec8070b822a4a3d9c62f0f2a0c64189831b0f7a1fa422387b28f7717b430c47b996822e8c2248b9c8f1701c40a2464b9042192c40c87b90f2a0c1c18c831306361e2c40387bd0fd21ecc2e08277238a471c7628331028206b42f68eb710511ee632588070b8200ac01384af101a3e6c2204701a1761c02325c8251042192c2b487b28c97201c2b385cb00521ff425485610c6e2054183864b0f291ede3aa8e971ce91ed607f8fa90c8503de74080f688a31c3c215845123f10b1e163861c88a30afc228474d86821d323d8c029005613ba276c0290056145c276412b87fa))) (q (q (ReplayFast.packedGroup 6 0x41241178b1c84d309a42c188519cbe12fc77046c98b0a3082144c14702aa34a2134c26704d23f4c79b8e5f1e860a24364908f1526159c25f856b10a20cac1eb8c9a8d930a242b3826904ce3cdc72f8f430bda0a242c18211097e15ac61f42698512159c5bd86c905120f5c14484bf04ce17b43f885831cbe09a41088f431fa62a4c42891b90ad62eaa5bdc2890ace099c2f68211051212fc5bd8c73093e397c04e8f431fa60d24549860310a231bc3a54c73894a0f6421783ad1f812dee79d8266838b31743fc81c5028e31ca363cd8316d635846838b7b0d8d31be2b5832e959f0f3442749a58162269231ec809159e18f2586c14d029e2e42567c809028e28b60a98b56945733bc662858519cd125e5868a2a880b374c6dd8de719ce3064053811700050b7e5168a46852b185c7408294851312cc24b82890b06099c3f88e5f0bda109c16f84ad097e15842b484051fa6021c32382110e96215c5498c930132027411f8019226e2b3a16fc4bf05be1ad42c18e5f084e168c24b8c9e85bf099c2f68211097e160c72f8427092e0b7c63746378b9618da24bc4d7092d32be60c8d4102d6339a656c3f5117d32865fe8cc302d6345a23ec47d1a89327e7e98a38847b08f43b04c9b9b3237fc0a58d448b4721642d18860992731743fc815f14722ca42c28cee991f07bc7ce4c8d9866341c65b816d1af932165c08ba70b0a2e82619cc331a66059c6514c3382c63e325f1c86317c621a42918e32981b30346334289851212cc1334c0d991a16146434a4982c23032395c9cf14922854395898885130a242f682108f1f04545d2878f183d2fae102829d0c2d2f9e0ef8ece978b38c46ed85851c6d154e5f3855302c2057c5e24b49843a3552596c16118312a4e59180bb17ba059465142898512133c26a84d709722a4c7e98442952738c411a8c32851312fc14444278762109a284cb2d02be14246158b410d8e3382505c5b30c2e0a4467d4289851218d4256484597d602ec50547df883a31aa144c2891cbe1fc42c1821f04d50b7e7e98c848513125c4228fd3094a16c421791370bda32142b085690b0610743f882df076a184c7f88e73055e0c9475687df051203f45d542899aba0a2400442df8ad2397c0438af70bda1fc45a481c502720b7c1408a391526321a422c4971fa6160c20e8c8518de2112642c22d0d6a213c82b80fc99072f745ab878f194502ee0b0815f1795008e05d80228887110c6cc4c7f998646fc68b47018e0236425f5ccb117d605ac67f4c79865e180c1954c7398ce1614646470199ce35046dd87011bcd2ca65948d188887110c6a24c6f9a7e32140a38d8e98d7364464381471a812cce48e83fd124911766308d6081fb2ccc07e845d1a05213e4278d98846b322c6cc81471a8907163fc8c5d028e321a04dc1c5013608d46e34c6386020caa630cc67028e34625cfcc85173e053469f4c5d9cde358262dccb502e22fba62ccd77196205b467f4b1180362c4262ac11718091b9e5d586e6988f0f6400c8fc0987f0cac3a58844987b09dc7bc4c03808208fc0654b559cce20541574b35806e338a593cb3516aa30fa373cc030dce05245934b5582a62d52619c85b07ea21625a7c14702a62d3a3f2c2ad0fca0aa2618cd8f1bee055c5cf4c2985ee0caa613c86f049a21ca11ac2351b5d308e89a8848982b088c1544c05857a000a5e1c1530d6926a601b89a896a7061c5e19152968700ec01b8cae966703f4650402d805a3b3a428c85b10ba217c4308e8710d5213e5a98c3d02922cca0ccc14d03311d2e3a5884f10a22d0c6164c038dce30c25fdc913062624ba419c83317eb244c0be8a1c966b051c0a48b3497cb227c78c8874838b071404d4be390b20ff44304bd79252145c4934bd586160c645134bd383c62d9e0908e8c96b331cc0a38d2296272d645898c5296b335bc0ab815516652c4e76a8b668ffb2c4c5ac46b58b061ad43fe83fb11492da662a8b69029a34125e6c3a707152d8e0a68b628027032c00949bb867a3c6a4d8c9bb132d15be2b8856e931726c4126898a978f046c7674bc387360e547094bbd995a2982144cc631b820a246d04bb18236472a596c027005600945964af795ee2ec25ddce23071e386a4d4c03b13512d665ac8c25022e311a5dccbb902c6057c65f4bb99a26059c6494af781622bda5d8caf7016a02b45b14baf85f616ca5d5c8fd049a23d25d4c3fb07fa2902160c2bb058236ca5cec2bb0582353a425c2bb0d752126425884896f7077c0ea8d4e926705b467b4693806e2dea2a9cbd502ca326a116c9331249061e05981870d221a4c32a855304591a0e01580b30d0500e601b8038961b02c4586484997ca21245e68171191d2e6615c8ca4945728ac5864b1382362c4a5c2c2f50b6528ae05a8a2a8f1f01a40b28e83011a1a3c126878e96fb02842138af68d070e5c0c542eb85d6199c3414039807600e465d4b7b807200d45de4b61806e2d825b8cc0302ce2efa5b7c03517912db66ae8d1502be33025b2cbff1a3205ac6624b299ac2057c66246c38d8630346be816519b50ebe1d7836f1fe128be5948a2e96c300d45dd42d983c60b625aecc9f02ce34ba5acc11d0236044c6534b398ce6198c8a34b2b8166374a407c03d101d2ca6594816102be2ea2594cc2502d62eb2425c849109605a40b38bb885ab) (ReplayFast.packedGroup 6 0x8ba016caf700fa07ac1dd8613088a00b431e8194805b111403e83bb15ee0fe430987fd03d6115c01c853b03a612342fd83b5045600b438043f998ae2dac6838cc1196d065e3498a9315ee2d8c00183f9032d0e8e69a815f19b9093e0f884ed03d6074c1da83d300722ca43fe85090d0634f469c83fb074500b64928401005907360a381cc802708bc038822f00e6004a117c0e7028a0be48f041958ffa2bdc430885b07f636446438ba1032a339a115caf70c7a010404a856b0dcd065e549822a80fb160c0cb807d168508ae37f8b0f045e19a20cbc45b032e41d402a807d049e065c898905908b2084423685df038a08ac2b08be2849f116c02a819720ea177c22c846d0422093a2efc4a11219093e255822b894212ec0e28cbe832f0154642807d22623d0c57b84a1199906566578eda80fb08ac86c8055045617c4246807d095a10b42e5819700b6282a03ec45b045601f483a8c8480fb08ac22b8b19145601540ca85f117d630342228b5300fa374c4068dd117fe00142508b64800b1d14002867c80fb2d4c1158457163217c45f58c0d1456044c01b81950776009c22285df0d9238cc71683dd00fa195412782510cba4822364cb5300aa17c45f58c0d0226009c2c281e11c4a41c4330914709421fe22efc6c9183108ae22d822a874700ec1d1422b8456109e2508054845701542f88beb091a122c2c184450f66317465b822b07cf2ff4591422b8b0631743e4822b16b633cc62287450cf219f4780866d0dd2109c05086ff16fa3b841e383db07ce356434d8d5a884f451c1dd8427083a02f41ed911b17bd08ae6838b6b015a08ac5b58c571b361d1408981e10cf219f444389011e020e6c6c591470bbe360a3d9c5f117d6160c59587b31796057c0b28bfd17b92f2e2c18ca302c22ff45e547b380aa17c45f5858309162cac3e487b2995f1a3434786771e0244a40814b2b838a303465780b1165532be5158445121a32ba670c11503092fae5f5868a8f671ecc42b4ccd98ba111448687f9029228ac08a80d51e0a040a660c7451df2451a65fc85d10d6218442d87338b821cca658c5630a8530ce874920697fb0fa4658405588b601522d1ca8705e6299a221cbfd07b1015602a8c33088604cc8ca8bc4888730cc02a8cbf032244c4718844320b2481c25d86b4888708d422185a2997f0154619842d08b232fc63cc56b18f132fe2c1856123b62f12619c055175f160c5a1c4bb1de5253e7088ced02e2307a486c45b1925236e54382f3129d1e3e03982ce808f054c02346a5817e2eba082c1130209114e08d890c852f16b41084269826639f2132c57904c9015602a8613178a015430886130be2160c21684bb20f2282a02ac5f1042209a402a85f108a6129414b860d1789166e6198b42852f16cc073859a84d312ec134856700aa0f642f8856b18f20cbc2d88297055d01563528055040a0cbc2c184bb08ab15ac20e40558916160c02a83d111b501562c184bb083a17c42468ed70d4a160c6588cbf0776015480084550f1d32fe2b5832a8d4b160c2b38cba8673488c3528339145132ee25d841c990304e47f5478f8dfe3664903878e87f30fe47674b9b864601ba59ac03b166910fe31785c1087d197e6408b9b1a75015637f8d451b32322c60f8deb174a451c32f8054973705345cd4cb985be38c2658c0bd1dc132be3a28c9f8cee1a344d64c739ac22fc4053800298df0aec15c8cbc845f320c117818496871ff462b8d671b2232dc6be8b431b16009c0ef80b505760e4416b466997e219a45b54c47876a181c24c4b39815e2ce25fec5610ace47f25d4c0a501622ff2434c56900dd0aa6435886d223a21a213cc2a904f20ab216fcba905bd30fe8c38b1298433a7c2c54bdb911e0ff444b41bd8fca06f258dcbb5163605345ed4bc39b322e940a48d44975f39dc8454b63995e1012110c32b065208841574405975e10123c7c78f1bb52d4e05680af1ba5015e02b8d70945b28b409c82ac945b0ab47ba82b0904b3a3c3d9c825145a3102287c50f06510d6e47b830f12290a5e14b835b0f6526960ed81d71b3907360a981cc8f6743ac82f87b28dff269437f480982ae055459b478f8f1e33b2363c3f511211a0e3fe88090d8e142468f8d3903be1a0a5a7cd45191605345d24b2f965e30e45a78cfe965f2d4c5a78149165d2d4e5b18c4e84d3160c20e819116a506ee0dd913304d12eee187831313312ebe6738dbb057a379a2e8c5d11ae125f64be8d9a837712cc0dd48518c8a2eba0ddc267096606ea13ec139092906ee2c1885104d206ec72f916b037609a472f91c8837717b40dd860d04d20ed407384a30942425c79d82fb04fa311c0a2427d84d206ec1da8823097e12845a940039ac22fc45bd8cb70006354a135c27d004106ee72f826b04d206ec2b5916a8b3701c417c814484d709a45dd81bb832217b41348bc30c8e1fc461085670942397c3f882690b060f642b58563075a0dc41358495003e473c62e81390b3606ec79f8009011e3cd2610c2f70ad6159c2518327040a282a5e1c19104d241dc72f8bc3097e12847ac8b130b461ad45904bc39e7609a42518bc30b9608148124bc38fe217b45054b21964236425ddce5f20b12d4e6cc8ba51c622f0c6454187830e454c5a98bba96f7359c65b82bd1aa509a62598268845f1a3434786671e02)) (q (ReplayFast.packedGroup 6 0x33b42248e2a837315940dc45139b32055c5d245099b320554645443b90e6173c21d44ed8bc6179443f448d81761232124c2491421030e061905889cf0174585448d940228fc4b842d9824a0b62245c5c10b7e170c4f4443b90da0cfc441440b863625ea176c5b7202509ce5408a6706ca291a024c2ed009209cc0c98569112e159c8288b1321d229cc5238991112e24944fd807701fe2cfa139c2ed009215842ad8a73143a2a2c5428a8114ce10ac2f1827303323a72139c5c509c218943c0875304e627ea176c2ed14fe24c4451817d14e211bc6c942ed85da064c024840b124622540be85690ace41444c78f391489102e02482ed0326156c2b4856720a2102c58986d10895102e449888f103a22721f3ccb51b1211246c941418282299423d8a7a878b11ec72542ed80920bb42b083e714f2286c4918a7514fe15c419e8a6514221e0c78f86f30e7a15a42b3898f148a0d941fe89e51d7208241e243e785da01242b085690ace0f9c2378a19148624844498a71131a0cf40ae43e78816178c1f387850c9a364c2638c1d17b605f4599892a88172a845388a9514a20ff42e2836508761c8c26343e79d9618fc05dc0bb14450bb62ad8048828311dc2378a6c809301240a082ed14e62a2c5448a85112e3aac3bf86491fc6275c6ff8a8905de111c7da8a8085db050450e8a89112e0c4c6ff4141809237c4176819309820f946ff83ef028215ac205916b1b322e940ab83e6828337c48c787d31c6a38ac51a814085db37fc6cc82ed02fa2fea176ce351b3213141f3414188fe33b4224892280930124176855f05de064c0a0892514e627ec0878cd0884f0c644eb44098afa170486542ed80920bb45458a1d124a0cf41a68dec809337fc6f88427032613042af8409081a104482880491b3238d45d28157112a11dc44f4049888604f4024861c827b0b7409e4443811e22844cc831513bd109e2af8dff06230c445dd89830636289a188c88510de0c4445044058a7e1852200c06116090fe60ee84e687cf224c4508e5311290df62378a0e86a707843654337a0363daa177ca8913220c6c44b42ed943a48cc54442e3817a4422141c39507363852136cc95179e059467a426984d2059c0b28c0a84d333640b48bc884a70ec48be424f876a0ec42ca422b8bb216f480482cb1fc107364fa82cb13a102ee19b8a0080fb12f403e855b045611b405d8a670be210b4301892114de224c4e9817d039a132a115c07d0ab608ac1838a8b151224942e084bb14ae18b43b6822f9c763fbc4fd422b845610b403e85f1060e11b4117824f0976094c13485c10c661ddc32684cb02fa223c7ca889084d3180c4ef84ad0322084479f86011141094e13486330eea1db43bb86fb1c76094c3268a171e962852134ca2714c2293c1f984c704a61c82127c42d0be231e2117c30708da24bc31987770c9a157448e84bb05c6247a115c07d060e2a9c2e0822f14a212ec115422f8aba01f2115ca6307e618b43ba86f323ea3f1210ec33d144d02ee05d807c839b1dbc7f1413d85b6019205dc55f065501f62f8800d0176172c03e856723c204f417a84bb14021074542892b149629741a1859c827b17c405d85cb23c209b42b3807d001a0c1c5358a23113a2a144958a4b067a307409e815d05da2654075832313b502ee2f8800d00fa10b410881910176180c0e68ad712a2307417741cd8322227454289db183a42da05dc30714d62a7c5118a010b8220f205bcc1d1b3101f60068aa08047408479e8992802740d45d2400d8976073405d807d001a004c10e84431971004e05d84590422073422d807d001a160c2228545016e098c24582290b96433c01185671692481c35a8b210025073631a80ba833343d45454023807a008a0cbcb85065102ee006842d043e00342c1832f065602dc2f88602816f15148988edd093901f62c1800d076212ec32b4013990e1fdc7288ce6801b0644213807d076a00348779195025a02dc05d80131472065c1fe85a2832f28e40cb8a8705e62aaa0cbc3fb0976290205dc5830ac6476a009c4bb002502de0068bae80ab1f147d388aa80830d5c1c7837c805b360c3378d8a801b0154250807d0c1a12342dd800d0be2160c1348cbb0976004c16f8a38802708b46358856801b0154250845b00aa17c403e82690c261ff42c183b500261f24246802d001a1bfc02083e7165228bc05d81cd190501062c1801300fa0ed42468563005a151c02080550f9217c4134846d09562b3c65f40419d62102c020402d8026160c25d9078802701f4306848d0be20ed4016801308b6158c03e8583076a00b42a385f10c1a09a4309848d0bf606645948a9308ae02dc2cd8ff5097a065c289419983320f5c02a4195832a0a0a0ccc0550be209a423684ab088a0eec57b83f909763cfc49289210e66247a0cbc2f518060d4a016c45b00fa17c4306802d0332423c5498196833301c41174197805a17c403e82690c261ff40f5908f092e000c20284570506215c6308195828e328c68f8bdd180a343a016c055005a06542508a92832b00b402a85f100fa1834134819515ee07ac0f88613091a28e422b819718ae359c5b58d071aa635346fd8198832f07ac31e824e805b01542f8807d04d2184c0f884ed03d6074c1dd802d09422bdc3fe863d032d00b62f8807d0c1a09a4016819580e6) (ReplayFast.packedGroup 6 0x43a41a7c34f191a24ac498891311fa24bc19d84e28257107425d83e921d22a4c4918931125604ac497400789420c840c89207054a0c743c78e5903fe0a04619834d0d86001a24bcf650bfa125a003cdeb1b5a33b46cc8e11022a001a3d8c0551c210c861908b2310162b5c2b487b0864322243d88321101627a43d8863503222c8c11a47b183222cc4591880b211e0a2471e8a9305c22c146f08d1f0296359a362c7b10d891ad635a816902c62f725a0ca9300052c8e250880b168222245918191064245ac8db913116652d062508b3116452cfe2af855d20a10f461e880c296770644361892b125e24b449885d9056d2cce6f885a2801b41dc840800d0d8624aa598c80b14bf0894197496192c22a1a4d0cc2b02ca2eda15dcbab12550ae64d082bb05722cec64881491949268652f82bd16e635440a48d0a91b726845bc480b8322236c4058ac4965706445e1480b9016064446d8b278c6a2f0a405c19111b60cbc4058bc2960b240c49682cb1211297e6558b3d029232622edc5db1a35259631a8ebc90c328d456988611a1e05245bb426d84da25945f0816b194d25960b0815f177d236e25088da92c7144c6ff48db8322236a175c1db05d525864b08963223a259246dd089240d222646d8a5f064a222456bc19113d20a2252fc8db064a297a499cad7160a24cc6544a6d94da358a391c7231a8529b615e8d5094bf06444448ac491b7297c07c8431002a03ec02c868b1c7a29b44448b270102423c2528567079e261c0c88f531526236a593c88914da06445624b258ea60c3a52fca6d11120644144400594be3df4002488991120c942508b23832242242844889a11206444448b0f89421422444c225111129b62b48328911312840c89206851322241448a6d18ad27261b189c89617325c0b28bd0960b059c0b18c9695af35a4667815f1a412b562468e108a87141c2a14ad397ba052458e4acf81b21e2a565c00d0375279e5d38d9b0292351a0a8c9e702a2055c0a58b50958b1cfc4bf40059b0e315c5f88cb71f0e00146c54ac383b22402560d08902b11cfe560873f1a0d2b060a5815716ad2afe6b38d1f02922e224efcaa313be0b2c5024aab9a96359a404d18302b10a26144814f1a0d056602b880916d6056462b4a978e0205243914a6d82963102534cc8b1a8a053c6ff4153969a30dc0a98cfc902320446244a5f898a32246a1402d9a0e00b45f84a5d964e2da2104cdab1b8e08245c94a4199da36f46f58ddb10c2307a51acca302922d023fecd43092f05245d14003892e1ff422e800318d51ece7688dec85830b046378cca88a7114c3d943138626310a4d8c9b115391f5e5c787d71a4d25362b4856720a11ece4a687b302323092408c8111662052461d481182a6051c5a8431386262c940a48c2e8627054c0a38b44861f204451a430b861e0c2c189459b8246166a4f3cd6d13ce3492242c3930732384a201c39d08063bd42424a3f9ad234840a38c708bab298c52e8a610baa294a51acb591ad528ae5cc8ca693cf05245c6482f898a20ba408c8110296055461c481199fe053c62747538ea620420e6c1cd14bd12161ce84848faf053463a421380b61f5a0d3c1a70425273676c8a968fd71fac755444d84e211320f7c46f03dd1c2e23b870a881717642db82b686270c4c20549c99a8632246ca443f885610fa4c3cbd513920c4c4ef430f86160c3c4e6430b862a0c2c18c8986933f2b2c4f38aa9133e39945614a0d93a629b416589f6941709344d949e993d201fc02c80fa93d3005407c49e59aca347463649d198da35940a98b86934334440a58157168d260e2f1898285cb17ac17245c38b862772226c5c9062a11324ccc02314d1261612689b4889b13840d3844c930717642f28a0c92ff35c45c881491a5114ee10289828a732e946ff815919150c3e185830f12fd0e061c0853923e5071e0e3853b1e55260e09e86189223244476949798d7a39d2274c7091d32408a227c5cd0c290afe21583790bce1dd43b987390e1e47e43aa84e9057e14547a8844e8fcf13842e287e689c70c4c74e84e30efe19244bc497ba03a1872486c5c5216123fe2f781fc84cb0de413248dd8a1e18da2dfc5c10b7e2b52461c55d010d22ae09990dc911331dc6b881471a51065647f8a8480070654001484d9e92358240cc84d103114262848dfe910f185c16d8a0a8ff31fe462e8149190900d601a82ea90c3029c62a483d840a0ab42d7861690230b7c542480d87ae089404347f7957e11ec56247b388a6253462847b183ae077c6d8475385be2b4a399c205108505be0b78c4a83df2b0423b8abe836b07bc0da469380c20164212466f8d2631620b7cbad02de30b20b6c66f1a0235e40b68cb28e472044683470196d613145d0459f8b3e35e42cf8d0102de2fb2373c33d1429164e06485930f611b2630786090b651ad66838bf102de35f2349c69302c6057c66a46939a5a059c64e468382c2057c5e0466f99ae2d722cfc59f1a5e0584604459f82c605a45ec45238a46167a32bc6570cde0c6c18989848cdf26841878a3a8cd309a462d92028cbb187430c85cd2155195e46e888910e119562b886f08c7b0dd41b980632209180666f8165181d177e23788d28b7b16f446445cf87420e54713459b8232166a2dec477118516761e891928b37049465345479c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fda000c0010a2a130c25084b30962005c08381b3051a0aa41cb864110c60d346998d7d1c0a31ec70782ed21b50aa62508fe703661edc3c7885b1cea217a146c10703660c1c1548397051a1902154c1b3093e0e1c15487b70c06175c31d828d8efe40ec431410791e223cc46b87591199005e24f84a1051220945a48017044a0caa00bc825226a005c3018277238e1f44043808500b20a3400a81070a0a141c1738b40802f209489a82e115561f3c5498b048003005c000472390ae0d0c43c419792920fd449e40018942130c25984af0962065c3a585fb0a2a1f5439185fb107e2b841a689bb172a383c7058e05000231ea276c4ed0c7520fe2508fe711461ede0d9878f0c8621e23c7c77f0c92218c3bcc6290e5e170443b472398ee37f46b88d2921b637ca0d9c5710afa22ea0cbc197036515be2d5877883670c1c2508515104a1e3c10286190b5e175c2f782af057e0cac1a681b30e461d7c08642bf870e15bc15f863b0f6e20cc44942bf91e6230446b88e711060afc466478f89422094183851506520cbc1c38565104a1e3c198830511521c8a3c7c78f107e15c44318a108f1f1e3c52848a98b5616bc452cf4121250afe15f862e8f1f1e3c4794197893e128430786090d921c041488197065e1594391c825191a1c8a41fc48b241a465c41f4865925e0c6448140178966128425784b1002e44d43fb87d58a2a1f5429a8864802f12cc89a8b49044a2034042856d00b6005c29a84a1039e090c444c35118c5219614487228f1f1e3c466486390c622ca3b0c93f0ec2255a391c72310b1218e465883311d51ede45288a90f6e22ba430c343134d20ce3c1877f0e7a19242c38f8119591fe63c1877f0de61924317896f10d6252475388f88fef1f3c54947d585121ad23e7c10d23d2043a3c7c5c111d2238c3f688ce8ec325ac4fe89768e472174431886b10ce3aa442d47018c1e0d2a35ac85f10ca216c3db886c8d3b0cc435a447b828e26e216ac47b1c8d049e9178126822f045c16a425389aa094a34ac4d517f906b613b81ac88a317ac228460584ee20ca046c0a501190fe601483f88a07179c28145f783be1a722e2cc3f19350b560eb82d48b3b17143ea400b8016194a2bbc321112d125e190887484b71d8411e825b18c511862bb87ce80fb122403e443f894e437a1cbc9bb10ad00061cb8000870f05d443343638ea630c20f8c1f105550bae7da899880171a5436f800a85b3438430c400d801a2cfc001855d0ab612b464d42b9843242e2085c24f093500360018ac50942258c001c1910005001600d80f480070c8400180051736003459340058006159c0024007925a0b344904005800a12f4006800705720214043801500b2042c5498087210213bc4e442b9864200341028825053243a48c08a9306c617f2001c007000601bc15c400385b20ae41eb8007001a000c8748a9318c6001c00280030c8a08442ce87f885b3000c8748321053a00140068007065609dc8e182b9010a2d24043801700b6072c18287f70c8a127c30142b986420014006800706562f0c24f86030c8a318a001c005097a0014006800706560c8413b91c3040a000c16c82b90696043408782af00b20054735882485b301bc41242b99526157413182bb08b9000e00680070006043402c80871049000e002800d000e0cac1908277040a08d4412849f00de426c0428b49010e12fc7368a930032017402d903f070e2d54001422d991a00b615c8908800b001400680070ace18d416c4005845a18141eb8007001a08b41908205065609dc21f8e7b08c2181423185a3000a0a74152849f0bee318c1a8802d1e4215741e687231962125a016c20b0bfa166c55f835104520f343808a9717e235347c38d8505d500162308445104a01bc84d83d5152631ac00280b30059118e23484630c0510fe1908007065609dc0068307040a1e3c07490e9230221841b18d951e7e248421f892290c3168c0a08ce88f1f08b4006882507ae1816256822d800e00341838235178608b416cc861046908b62ae8888801b181425e800d21d20c8430282d9063e12843c7856709760d342ad841d0d8638c41168ad485b3128416c47f99be22492302c00d226612842d181411c690b6600690e92266001c61482d90aba168c302918f1be10b66003800d20c201648b5913306420a6414e85a31be20b643e946ff9c16131470746058d862cec49685b7125d0b6619082050502463c27185910b1a082c37f82d8801b12843fc8007240e01bc302905122d646dc6ed855d001a37c412281948ff3001c6148567094648649034497957e1fe44f3849715392226874806f22ea167454989611be222ac1f6486189de2f0a405c3e908391ff651c839d19d10b665d28deb1c6a0b6471b47f788fe2902002cc6b08c239ec002470b803215642ae906d17e61652242c39d090917f63fe8d9489c739ec85242d9804a0b62191c86118e507be0f787f6800f0894003412ba10237c2003c19109c6001c1908323040a04ac14c849f242e16cc73690d70c8a157c2508c8d125624b4497892512521c2c491412b8256138e003855f097e15ac20e87531c6104ae2508824800f087c0c883210646157c0038b2b063a0c1c4128299025620948748321040a127c2d985d709c615941a68c8d048224ac2a187f8825720942b5812a89c7) (q (ReplayFast.packedGroup 6 0xbae57883b90bfa1e0a0c7c1ab125e2a9c53e8a6f140a2ef454c8a6108561d0c7f740238002157c25084b100460d6c2ac830b065a18c428a833d05d6241447b8915126a063c49c433d894218c429b85150c42156419e834f0dce1caa1a7cab115762adc4ce89e314622ab421585e708990cf625086310a6e14542ac848b096218b43ba876d0e7238ec72d834f0d120cf457946899d6628848d189d88ceb0d344dd86b48c6318742ca88390c610d3e4cf834f14e118c66aa874a86b71564344855f0cea0d6c48a890b126a24fc31889368ceb08140d5834d06560c4433a86e70d691a262af86888d6b24cc8748a3e8d131564344831105d51a261a6832b062224cc87487cf0e95008e25884a10046157c15f434f93fa2b7c3aa8aea857f12841978303057e15bc3a582130d11008e2ac8205238e06ac7f3834f123a471c183820503560c0419880230ceb2aa45588abb14122adc556881b1ef63cf21a7c3070ab20d3c175c921123e0bac49388f5077218fe3ba85fd8de63b4a1a7c3070ab20c04198834f0047008c1758e990fdd008e5298a5b1d6a008a246c20521d216ec861810f00be2c421a7ca7114fe2a6c5038a63004610ac1bc857901fe1dcc2288502866f04c47c186c886530a3456242bf86063f9c06d8f690add071613191c7066d041e7dd86c2805b18bc194876d1c763b2c75585e5121d0006083834f005a041c00082bf153a03a455084bd153e07143b9870514d6474453c42bfa1d203a425084af096217f40ba848d15b60afc674448d8c722a747ee848c8bfb2a744b7895112b217f47c04001820e00b4000856c8bfb1db471d87730e0a474473a89408adb43a425084b3095e12c42fe85a5127e25d44af894b0ada255a2fed0e90bfa18fa11ec845047a19ba31fc5a512e625544ae819708e638ba2fec57121d216943db863b0efe192431786291f6a1cfc2db86f712cd16961538c928a8724ac8d281c59f0229aa083c001005a041c0e290e9094212cc30e8fb11fce2b841a689331261041e000802d038a43a42578639094212c430e8fb11fce0d346468107125d07162dc80fa805b00b40e2834f913a12cc25884af069e150c47888d7116a2334460856d88e60fd4717454390ee15c43918e9b0efe192445488ef119623543938880891b17642468ffa838b00b40e28a9d094212cc25784b1002e0a244b8896f128a0c1c27441c580020712282cd55107d071625081c4890b1704449443f8ef21db471d8ec1112100b6000802c865318bc3b68e3b1d5640244fc4107820e1dfc32487a4820f247c73a8922805b12cc25784b1005a041c1c3886711da23ac463888b11a2170419e87ec820f00b4250861d065208141a58107069f2174435886d10aa170439186b6865300b4250861d21860ca4083c2a7020d0ca642d885310be21ac4368e751d321cba153ca93047a3232083d0c3192500b6250861d005a08141a582a7069a07142468107031107160e2832385122d2441242a7840a471c7f3829b09f215b2083cc23103100b6250828914be2092000c001005a041a116ca0b131904464c2898e820f145425984af0222041c3ac887710c5044611684b1095e12cc24f84a1054e044215fcae51539044628a8111040a2b1414c85b30bae43a4195856509ce47742a180f5043e00541a7809904850a9e277856509ce477421f4111a1d203ec07c8059002a020404c8a9302221cfc3ea87b70b4a3b2a116c4b1095e12cc24f851500721e3c1c38603020e175c431422389de2b12088ca930fed00e624f84a121d2145401c860304ee471c2778ac5053a0c147d5873f0bae0cc431f877f0c9218bc2fc8507022228e40ba8a050a0a2dec07f8a3482231fe449e4039a1d203ec07c8059002a036c0408099060a1cfc54983310b4a1f5450887f6805b00040e890e9095e145425984b10ade00b401c82050c32175c2f784a102221ad40fac34d191904462508303060e0afa01cc4a121d2145407d80f900b2005404c8a9310b6217c42c885d10ce21b42be88331ce900b62508039022207442b7802d158a13bc11182aa83a31824151402d894212cc01c8111040a0a7430c85ef053a43a41a6832b191a15943af8f2301ea10fc00d8abf203e00b2088c0fb01f2016400a8081022106264ac8a0112de2544634891882230ca45624039896212cc24f84a1095e17ec26181110c06471c2f7860909de192c83d91c7050217ec8748abf158a17f409282a5090a00e40fa90ed0a8a098c10580a9152603d4114801b203e2694328871b0cce1ee47be867515a500e62fe8485157e04942fd8af7041a07441808189047e00e4746418995ee17f455f812504162a4c0c441d1957e0d440e8822c822303ec07c806100b2007400a8385013203ec02c80f9002a020406d8111107212842fd90e906060cbc10f8abf152602a44d4884d03120a9c3a7832283131fcc55f85fd109a0834242871b03123df20f5c1eb16a90006257800090c715c4258863b0efe218c32488a98c5217042db88c88f1f12c4083887703661e3c31d4759953a23ac463875911a121de2ec9004907f02147c580868b4b1e043bf87050c9218bc483895d12e616944aa47f792ea25dc4af875912ad1f5654e895912de1d644a847b78bb2178c4ad4505955e0fd456342a9927e0fd44a5428da38e30f200bc825226a) (ReplayFast.packedGroup 6 0xb0e6ed82c3099e375a161c2c31bb611b404242c389a6376a106c30d1109070e42b80d79bb6035c0bb84a11651035e0bb80d721d2376c250845c81af035c0bfcd1902c712846ed40e1816602ac0528dd3170230445ff40d7a07203842338dd108d2111406b816102c62ffc6e48f71041a0f0c0b08bff1bae0e4c01d80e91bb6070c0bf84c505862ec20e1cdd70726376c06880e90236440c0e182c38586038c6e9420d9b86074c362820d033a073c11f8f84838702cc01391a081c70fa426883ab05c5038608780d7a072375c08d8177003a005406680d701be117468c816102c62ffc6e483f501c20fa41f58dd31ba2131401d80e3218604346338dd700c2016404b823f0d8a446484382c281c7375c1ce83db01ae319c066801d088a11a425a910321220bcc1618a870806173480140e181be34640b08bff02ee035c22e8c6701c603840668015003a40e46eb809900ba016405e8dd3098a0e74086844508d2440c6ed82c3010a0dc40e185a287eb0284059809907d2374a08dc115023633141e1d0e918cd0e1e84d855f0f910d6e8d88594862718ac10942b98bd20c4a000c00109bd030606082b8869f2c241a1833514510cf68f98e66862715ec0e086a685970b2c403430b8c3218742da85fe860303fc7ab42f19d021fa2172c1c30b9a13e42b291f10526323a15fc5f123c10aa604284de84e31764291850a84b709c40fd82f0843b16dc86241f583d209020dfc91f11fa242449489230e9a24c20d9c4cf0109065e1029044831f250c484418986961862042c4a90109054e4048288823f10ac17240bb91a623244bc88bc815317c4102861905224782044c0bd1eb1011e0238716810b1344000402d867e281a000c4a7000100662518850802f0cd46344001896612bc000801700320224451887706c212c4042855f072e0cac188802d1bfa23544778473119502160d980850c75022600080170032228c8a0836109620e5c0548b8301762354465886b117e022447240bba2820d841cb80a91706225444d889111260de43578eb30f02114443c40a983661904042c7830efe1bcc32480851f0222cc45f91e511d5021645388c723ca22da00cc4af0032021400b84b10152235447788cb117e21ac21584730afa06fa054c4b110ee0d3c4494085802e228a00cc017095e0064258811f0109022657887810e1e206c4404085893e128446b88cd11e621b44608559011100660008017003100b62428ffa803312bc1b084a109620e1c042802d1166235400c88be805b1c8c01683071fce10fa042c387119a23cc45a8a8d1181006600c8eaa807343b436140178966005a011d1350679006674891e4802f005c00c80230abe12bc2588bfb069a24c401c80851df6065c705403981760622011c4a10032005c000855f238e00e425784b110ca31ac0118085032e25ba042c02d06b5008e15489708033128400080190656008c0fa874a80470cac11140198942005c0c780230b06128400b8001098617ec8a082bf095e12c45c182771fce192c2ac837321560dd42468019003e18742ca838d0602096c44480851f623a2405489a904522cbc4088a5d08a60c4c0ec91fb080e012c328873b0cce14c41bc8153163e2c5c0a48be88047128400b802317f60cac14484ef12fd008e25080170002008c0c7c4af0962063c4984023843a00e47f38fb109e2187200bc0230002005c250830b0abe0cac0ac80851aaa1c2a185d0e90abe0c44195830a843b20940fac085010e006490a40178046000425784a103ea471c01c801683eb12840fa855906e60064042882483eb15641b98375003a42fa01cc0f901f600740fa40238046000401c8361095e12c454f8a4f154e29f45308571043a479474889ee8047000401c836102ea12c45278aa714c215c48f286ef1c76008a0fac06106d900e601c81f5095e128400b41f5894243a40fa4039807200021adc543140100e625784a1096205d41ad8017007215b21adc175094212bc1ad801706c203a45218a51148a17042208ff71d550d6e0ba84b1094212bc00b85fb21d216941538a9314722ca43fe8ce9191a42ac0e88535226a0ffc1fa859b0662192c55f88050baa38e2194c343219905a60b48cc8800312cc257800106510d3e7c08fad11210ca6451811f823e22820dfc7b51101047e44985c10e46047c7e5887e823f1c8c2e087ec8113238c45a87a31106022447385ef0356180c2d589650605022607f85eb06ca13841dc86210b8210ac2bc83791036140c388870d037e3c7c37986fb0b121c0c2e38eb90ed60f0c04484411f7e155428d811f10510c8e44f88851dd621e2175c6431101000625780008047190c50240018002008c17542ed91ea0c6c49742eb894212c417589310abe063e1768307031e1522176c7b705da24bc274891e85db25cc4a3840912a50bae175855f06560c4433a8aa514e229fc514847320a90bae2af855906020cc47d582eb060e3f9c22142eb93060bac1768a6114fa29bc2148a0485d70c8c4d18abd15ce2b4456e82eb15d90c8e7fc862e831f0ca42214023895e0004011818f0abe0c8a19ec7cf10910c8e25884a10ab20c8c19583110cea2a9a191c95512ee252449e896911f2246c1dc857d12210c2e1a68932831f00042af800100460afc258849f0942081413b8fe7031e3ec436483230b29))) (q (q (ReplayFast.packedGroup 6 0xbc448857303fa1dd43c18f8105d5099613288a286f32244132802f0d8e228c1bc840111a90de6363889104ca228c1dc857306f21e0c3bf86fb0e7a19241ef88351f020ddc28a91f31189101e301834c880339d45c5878311fe2392100c5f10ae6100437d873d07be20d41bb8515040110063ba87830b2d099601783bb04ca0ffc256434b91b2159443842658d8e0eec2c184b3083a38c2017c02f113e22442b088990e52224a104c891005e08241dd85830966107444b8acb04a306446f84209913e228c38487830e7a15442b088988403186c0c5c42d069611aa017c8910d8e0eec2c185690ac221bc44c84e1005e228c0c5841d04a2099431a8df90402082443c42658316225c1dd8583083a158444c88910d8e224c3b2843d0a2a145c1b791f3113509462c0878303573abc43c418b87fe062c2b086c711320eec449836503560dd470c41ab80ba018c8de84008317158444c85690b9622441dc86c709aa062c1d98f8f0e6e185444d88950bae09920c5c4d509b222644498365077648048c9858305d22a4421080a1017a12bc44a88930986215c880855320c2129c22984711baa21bc3cc8795184e0944121818b1ce620b2017c4b30ac222642b4886f11220ee42b986c70776160c20e8897080a18d4203802f184e002a017d019005e18940fd81ab1125101e09a85cb0a8a215c2dd84a10479099628b8264880b04d431b8acb1be1100628180850a150ebe2188020835b3b140d643798ae213b21aec40b07fa15c439087470eda131c266858b0b0e3e041d081230162078480b432789ba0212149c31f02ea18da0e3c3fb08c1054629b901f048500be25f802e813314ec0308404805f05442f683271442071c25e802f0b9a1ef429a8fa11f2233ec7cb835d052613e2017c4b30322244c0a884b3097a0c9c51085ed0c8e00bc7968537170608e411f859522160e940868385239e2a4a017c3bb005e10741bc83af021e043473c801500b2350404c8b2c875f071c1dd8b211472415c11f84a1108e0ebc7954379805e2e5a193c55702a2179c1938379040a172c2e684b3139628ec5338a37100210ac2cc4379888a13ec2f68843080610041bc8ce50966249407f89f2880312cc519432782a217b42ce8327142e0814261844507760fcc22b84290c2e1854200908309290c9e2ce83bb02a2130c28f844509f6101c50b83f306f2166c2af9191064e37d22cec3bb02a2130c2f6802f083a10a41028a170b37111427d8cc706f21454712838b179a25ea214c44509f6210c20184288a3f11142f684fb0b96210c201855b005e1074214cce71c4a0de42cd41518852289c0a8851f03220034442451f87fe16720a8c59d0952167451285570776147c44285a5094215842b481508a3f0644442859d144a155c22283bb0b460c8423b8561040a147c25f849f144200bc20e82671cda18146c64151888a477427380870952000c0c685a315de11dc0a845a583222fd46cd451f8a32147c51e459d944a155c2b08885143e0eec50c842b08e61d742ce8515096645bc0d2819117ea0dcc30f4429944a16942598557097e10a451945a58aae16942598a1c8b4b16dc23b8f948b37245c07f89f08aaf12f450d44578a2a14dc6638a20885316dc23b8f95142d0efe2d184290b79053e67c814f189508de073878a8413179424541ab89c20d941df85568213306481881091ece28e2021cb830bde14dc10281ab0c2e115c3f88e5f05ba010a072cb931c1208dc1048c0b0dfa380a01ec03d01c9114601e84508a7700f429d4405807a101209ec03d0279012601e80488adb00f4366453f807a14fa0d6c03d0359104e01e84128aab00f43d54543807a1e82298c03d0f3d148e01e91128a3700f43cb450b807a1e4a281c03d0f2113c601e878c89d300f439a44d1807a1d5a010c03d0041019601e8064896b12d45ce8a6c896b28ac65544a78c0235fa246c6450b65054e8608602809f054c284404d909e2c4c17b8668807b00f4027804d031900fe10882ac807b123425087af007a00fc23f448d807a00fc54987ae891715c461044859d562732211c4230c7510961ed842488bf305c7c0445d8bda401a135c5ed20290396072826b02891146102879f0b65113628b890c887f26c40dc4429859a177a204c5c923a908364c3820d1141101e1068987111908364c3820d130e21d2201cbcd20f618521ffc4d303650fe61ea86a48787048405887dc87531bfc6be43899afa292469943698172439a165c7530cdd0b0e43a88790596227a0e1c003064506e6131800a815301f405441b59f7240cc2fa909082ff44ac22f8fd282c7156c542411b897a06ea070c1b90369035e1d384cf20dd01fe2618357005600ec0ee804b0dda1b641b483fd07e60fe489c85fb088a099a014d08f1589002e00583c31ac1002e0bf80d71bae046c0bb82c3027603840e1814b109a3184847868b1b8a43f410582a51f620f8400a8da51b8601741c683ad076a020403f802903b637346ee83bb03fe002a06bc1c302ee376c06b84a11099035e6ed846d01ae0b0c0b18d1918c2052c8748dc5198a000c1ff8dd3105e11246e8846d080600741c48fb10c390e261d48389101a016473e4403a02220321ffd0e3070e00541d991230c390fd6338868f13590b8e1f482e287870b0c0c8437183c62402186c0df1f71) (ReplayFast.packedGroup 6 0x11c8a08c070ca60eec8c24011815634a4035802500a237846fe8125011a00d401d8393008a1ac436586590cc219cc38f90f100f607fc1dd80c921d231dc905801123da37fc6d4828109a6413431e90d5059a38042728db709fa14ba064c0511bc237f40928393004a00ec02286cb0ce602ac694905d21d231da022c0ab1a5201ac04680511bc200d409481df03c643a40238dc51c02011428d8df881570c3401a408d806a43a463b8d2914d22c34038c0bf0d45014601a805100b639c2022cdf32416199201ac045218603240228e79008a435c6b880ab098640e47a98dfd1bfe01c40468d2902c2301c608820317221e6401a40c9811a215a055d039011a0292023cde103b6038a022cd7101460234222845b08ce11a46fe8df5024600ec1c990e918ee009c05580df172203246ff80470242011427b41218242482a071c3611b51011e63b8dfd07260eec02383d32415011e0918047090103266fe8393007635c409184c31ea637fc01a82030192301c1dd83c722ce37cc90586610dc20b5a01acd711bfa37fc7a98de118ee048c005803503be1f2c071918f0ce6482c82e8d288193378463b80271bfa164c0648e012436078c32c90170e3e482c900884109ca160c29940df815637848748c77004e116c6fe84671bea0e4c01d8d71024611a422280a3011a037c2618f53182237fc60383cf230634a4068816117ce37142c98e01243645a4789866b241641241ed83ca81bf31dc6fe8393088a37fc06f920b07aa048632e80850b45037e88180d1094234a2055c45b011a35c40558f531ee634a442b81611ee2301c00a91508157023422d80a582f637fa051c0b3015602946fc8b911822301a046d0e9161e0a2203cd0e9051101d61ce82eb20b637e201acc071ae23784005808d02c2174469480751b6e08c406f8e851bfa0094603820b03be35c409080b10efa22e403080591bea0e4c15b8257006a130c7a98583084901d606f8e851bfa35c4005806900ea00940ef80b10efa22e46fa86b1056e19842618f5322ce01e41dd81ff040e10cc3e9408d80d201d4005812101620614046868f045208c47808db700f2419c10340838ac212b2038c399072637cc6fa83c706de0f942ac841c8097035401b815f016620c2020c119089237cc7008395004a00dc0418dc500e20ccc15986dd0db21b3c020869b09f613f429083db1b6e028c0254071806e38046f984490232020c6e2846d072a00941bb81d70d9e1c54241921b0a56194405580711ae1075e0418dc5072a0094020869b09f613f428c851d07b636dc80b80a38476028c6034083872a009405681e10ca6194480b86df0d9e0ccc28c804080e311b427483b7209e13746ff400f81d2378409082811e6a03ac0eb8def001e19dc3468ce11d06028405980b1172237e46e2821900e2020a0ebc22902420d9c6db82bd03ae1a643488ce1016202946e28f77180d0d9e11490d5047207fc1b34379833a43548338e8903fe08a41b3c5f700150d866f081d703be078c6db8dc5104e38021aec03b041643dc6fa4359815e028c6fc834b85c6301a1a1cd7102be215a194c27b05550bae1c983991bea0d646f942e59672417216bc357071e0d9a15bc03b07260f0a0f6c1ed09e10a9626b882284d3134c44b4217a21e421410b426589ba426210bc4490081079e1ac83c882f7021444b4179876213ca0b7c1e709e1055e8c68803003e15ac8904145829206440ab814516be2b3c84491c5231645aa0a2c925029243a40ab816f02ca27ec07f8a730be2051425186032111051606c8acf028a01cc58a416f924a2cf484784a104d1055e0a490e90322055c01b8925112e12846be816f004a19a48c78e09226639646f1817b0bf638341ce908905020a945b381db1b5505be03a86971bd9055e2508cd8829306440a4414f8226009c01b83931fd905260a485a3112e055c8748819102e052c8478a3f029e043402c880c82af225c4928cf902f205ec2fd88491932423c5a58819004a055c6908fb10bb6085c0b7838d05c60f84337839d02d9085e0ef81db03ae2ee468482171a1505be01b82d716ce03fc140871b0d1605b20a4c9250322225c0b7881921d205246be42038b220f34405414982be052459e416f83222494847816f112e205c0a783d7004505be87490e51091053e49284bd0402225c0c885a304062494424845b0b3e11a440b814f02de062453384ad08720f546b9414f924a225c0a7814702c22eca0a7c897124a064440b85a30406212422d859f08d230d40a781898b9606220a7ca67095a10e41ea8d2a8297053c0a581551869080e0c88897103212f4492820195160d0c4fd41fd884e2a220e3cc27113900be01788a1112209940e382c50bb215cc31d41c7913e00bc42b837904ca071c465879b0f3a07f4194887c83fb111471d835d095e299a0e3c02f114222440178265038e07f42e6837909120ee4363820083fb22847548898838f07f44488265005e0ee436381c70406238422688e48407170475488df0bc20ada0e3c3bb005e12b42c1841d04ca188c42b8891077215cc36384e5038e3e0458387750eda1ddc37986fb0e7a1d0471d864d0782162c1018f4b0695071e01781fd112209941bc85f10ae61b1c44b88e5038e178476c851508461e0c23686f3085a45ec1b082e483fb09941bc85f110ae)) (q (ReplayFast.packedGroup 6 0x31dc8ad87c7007500d600f804f231e13641d28034808f012c0088047180e334c00f806b02d634a48aa806280d7007c0258047124a0ffc53480638a72015e398856b22d9011e00f80110ba214240d98924808b012c0078dfd0022334c00f8c77019e044c02b804700c6074c035848105161c5c33880f1050201148ac85d0808b007c022908f017247bc29c406b808e012c02b800f1bfa0044669801f18ee033c6ff806b0ed20ffc166406b802201ac02285d080d7007c63b8dff09a64844250803a80c7015c0078dfd0022334c00f8c770226009c01b8062808f015c0078dfd0022334c00f8c770226009c01b804700c713dc38d806b0599011e6f0800f1bfa0044669801f18ee044c0238df32416120438a87170cee19c408282c92119015e0078dfd073a0e641d083931bf237cc70081e71be9012e6ff8269014a003e025800e80a345546ff4045803e00ce8478056801f0044669800f032235c40af8050801f003c6fc801119a6007c63b804500ba0184031838d075a0e9c1da8df51bfe00cc3a2844504ce01b4761800f003e35c403d8e011bea37cc6fc801119a6007c63b8113004e00dc0388db7067a36a40ee807f030d01c6013803703b22f1a019ce011bf20044669801f18ee044c01386790cfa19c40368901158600cc1b881e11b6e36a46f08dc5033a413c038807b89420a22038c0ed05020382036c0b3220e35c2022c00f1bf20044669801f18ee033c0898027006e011409b8823093a11142fd81030cfe19f434f80711bc201b408b8db702de002c05a81df0d960e448a68df480e30044669801f18ee044c013803709d2184c0058e01016a0e7c1a9406d85020044669801f18ee044c01380371bc23cd40f6800b016a077c3659163073e37cc0ab8e00808b0114028c08d1a5101166b8801f18ee051c0078df90166004466980cf022601142228c9f020501166b8801f18ee051c0078df901660044669827d0d7600446698d71003e31dc0a38df9016637844258def057a36dc23d828106f23cd2007c3b1001e00d4694801119a643641a140359a52007c63b803514d1003e86c800f088a0044669801f18ee033c0898045020619dc3468d7100a23b6c5c84051a30637fa022c011231e1742007c01f008a43640074045a13a013a007cd710146463c00885d10762334c00f8c77019e044c13e8ce121f237840088cd3003e31dc06785d319c23cd4007868d0cee06a415e872c80630fd4077401f808a007c8c48df8803f0144022801119a601c469480ab0142031405c80bf0016301c5c8816b004a02bc6fe8119073a03041ed83dd1bea3e5c6f9801f0cf219f4780866d20fe445c1258b1e803f01440388d290156028402280c5001602e460380bf172200940578dfd073a03041ed805d07ba37d41c2801f0022334c0b5805b01aa00c403d8b1f00da08a40e58db680f7011405580bf172201440388d290142031400580b9180e00940578dfd073a03041ed83dd1bea3e5c6f983bd00ba0e141aa801119a605ac33586e100a601ec237892481830044669816b01aa446c335867b0db6443c0f081d51bea38047248db6815f0114055805d00a20a92055cdff21420112038d19d00890146022919d008a01ec0288df508ca0114097920f01f501460088cd31a5203540388df300a237f41cc8445008a04bc1bb83f7015610dc1668dff01820a840188769042e175c2f885f50cfa1ba434d8579015e24ec2b38973219625d2057c04507e609946fc40ab80e237cc1ab801119a603540288dfd073204642228045018200c414582170cf219f434086df0dd21c74029836b0d36120c1dd851907b60fcc7008df9018e1c4a038c04500e2135c0228071075a04bc1bd4071808a01ec05580711722011453391891bfa37e41ce80ae815701c45c880250022334c6fe8119088a01140978037233a34a406a80ab098611e405780c7075601941ac81d30ca219dc018816b069502be261801119a601148ce8d2901aa00946fe8119088a04bc01b8df9015e422c00e801501ba434c22885f1018200c433e86cb03a60b9c02340c1808a0044669816b21ce02e460340ab808a4674694801119a602ac0b58c0700f60da402240ab808a249403dc4d31bfd01c602283f91bfd0116022806b87fe37fa022c08d1a5201c40228dfd1ae200446698dff112e3d4c03d8b9100d6111422483bf1bea46441f283a50bde0e141518619003a081407c406b82be0454035813e80e301c4046c4a11bfd01c60228d29158a37fc042807100f7429c03ac569213501c66b88dff010a0044669815f1ea62492022cd710022334c01b8133008a03ec07a9133042237fc140801d002a2b1422c8c47099e035c88a90e304ce380458c8df30bf6457c051802b17a63782022c0450097133c6ff4045912e37fc6b880a3026600446698115006e44cc06b8d291bea057c02884950f82099c0bc838d076a37cc6fc8e01005601fc6d480451bc2078c5f3884b009644b46e28def057a2e4406082391b6d014622c8210808b457c14f403b961a34a201ac3871619004681c8035002200ec5c880af20fa37e2008c011172200ee01a80711bfd00460288de11bfa0494055808d1a5200d409480111bea119c03a906b21ae00740668c7720b637e401d82e5077a37cc1ae804721e500ee0128de11bfa0494905835d21ee) (ReplayFast.packedGroup 6 0xffc29c40a9a36200448de9165031a148c8a780a9065e18748aa855f015a18642f785651e4502b619780c70172169c2b580ad048a40945a740ad8cba0d44708884706822942054c5cb0c3218742f7855b0ac23c8a053c4b122e5026e017888e805707cc12f802b09a2142a042c3ff001901ae05682330d5a482202dd213108e290a01ac01f0c3a12bc81985370a7a45e4269855b0aba016c035803722e212940f5862b22e6090c01a809b135501ae52190ab09a60214057806a810b0834287800e80d73af40c9405b803e187429e855d2156134c8b892128097249c497892113fa247201ec34f121100de00f858f0c39007e25883ff005602cc2ae84af098600dc02d841b018a02fc05c85950e0214dc00f88150d92128c5a780a8803f03147c985950c1e1824726853720f6145405c80bf0ab6160c1218085003e012c25183130d920d7c79d819f007a157c072814306221f1419c876080972e7c025865f1a6e0f744e189c106ca271200fc701017202fc06280a10bf6026c1898b7f00d6007c68640858e0202e406280a10bf6215c439809b062632840358cbd17ee05ac686406b83aa08c460d8c13176a053c5e440379ce200ae154858d00561644154402b8552021405984af006e463c8618033005615742fd84c308a6322c0538d93196a033c2438d810ab201aa053ce350aba17ec2618d4501a2436c0538ceb1bb2387c05891411e2a112471440a78742029c6618c7f1b961da48a084491b9d029e0f080b1016a388201bc0b3010a00ac0538036805715742fd80270056192c63e91411705029e25790c2806f021471b8085006e07840ee81d91b4610d46d74037810a00dc22982a90aba12bc2fd84c30b06029c5d480b5016e464427d8bf907420e6c70e4037806e2dba05bc0851752114c2fd84c3166a0a0c71a92131ded02d62c1914100d62cd427285cf2085029e2298d9316c2357c5f783a1014e1c6c77b83e72282365a059c0b30552106c20c813d107102ce098883903a20b6c2a1835a815f1cc442340aba18e180a054c47d10ad02966bc8cab089235d2051c0130ace290a009c569077601c400981770146004c0bb9207002605dc0528bc2811b017c030808c814b01c484440a3a0a227a411a40999cca299a046c7fb0b71020e038868b09bd011e0fd80470c9e069a009cd99002601dc1dd8561237a0dd404c40138776004c6cc4071811a020c038855b0da20c7c2b385690ac2292c5478995144612cc2578aa114f224ac72786f114d61b4c2a785fc811b020c03886d1063e159c2b484b3095e02344c48a15148a294432a891c811b1b4418f85670ac245bc1b98569011a02664c98f5f13190236368831f00e2020c25785670ac245bc1b984b3060e0d340468a71152a281c1b2834f1c0502362b8808d014a026450f80a3122502964918a75014726ec8fb409983f610ac37889270fce2422046ca1914ca1bc449040838ace223c03f86d1041215a4183831f10de22140fd8083114615c436b8878810712e4038407f8ab62272038c07f00e2156c0c880b680ff058c038c08300fe01c4368831f040a06441a68acb0f7609ac148829d0d92128c11a408380fe156c2b38897011a04d404c8083080902662ad80b6811b156c44e86d1063e0c1c2b488a310de21e436a888480ff1b4418f81c30da2000c2ad86d10ace064444b808300fe37c2041c4bf083901fe0c88897159602da03dc263038e002a038c5690ab601c42a2807b1d161b442b38b49180101c603886d1063e1ec403d86d1063e159c2b4850503222f0c903882b059d01ee04185690ace1b4418f82050ab601c444b819100fe01ec191856104c63b7c5a491b51c22204c41d884722221f042d9860b055d020e2b485670da20c7c2ad8071112e064403f85610016071c28282450d2a384440991fd108d01fe6f88edf101609143d8407b8da20c7c03880a9064501c62ad86d10ace191c2f685f5032201c40018e79112e215c25f86c3083a04ac7ac40718ab6159c368819100e2191c2f685f50006215c44b8c8d021a3f4c3e98df080e31b4418f8f1d1c2101b60cc814880d742ac900859480430d7c0104067885e0d7a031c2050131014e0888a7880a3052c51f404b80662c6a023c30904b5011626d83268083089460a403b8fca14f441e4035858200d2019d08f006500d66dc82c119b20af46f14033969e40a45e140318be201f430c401f96ea053462f401184260632007c00f00a2028c6b8400f801e00cc2618041006a00cc261801119a6007c63b80cf022600ec0228d710ba2013c0184045a2ae00ca01dc3ef001e37f400f8c77241610e46ff83c701061ffa01ac0330986003c01a8df5007601060c88f528077003c6fe801119a6130c00f83e920ae0b8c5c883ab0766482c02040358066130c007801f18ee004466983eb006a00ec0228d711ea6463c05e83a5083e37fc69483c702be482c37c40458066130c8ad87c7172234a402283a505c501166fc8dff008a0f4c8a04045801e0044669801f18ee044c6f9920b077a0b9201dc03507d6130c0078dfd0022334c00f8c77019e044c222846f21ee37cc07786730cc61b8c01d8df91ea6456c90e8b9100ce44f201dc0bd074a457420f83550776014a01ac00f006a00ec7a94033801e37f400f801119a6012c02284491bea011c019803b803e)))) (q (q (q (ReplayFast.packedGroup 6 0xae05b8277060639fc032802b01120aa405880bd89422cca058c5f106a2097c0314089805609dc1028e7a805709dc15680a9011202c41ff914900560d42058c277055a022409c8f7700ca081426090c107da16cc30590dc8113019415480b880cb02c405b82771d8a156c0328089081e106c20a84d907fe02044b18891113e228c44a88a10b6e3ba2044c0b1016e022413b8303017312840c88048816f054c3228e7e816719a400340b184ee08143f1859104ee0c0c73f806506a2463c12180b5032e06742ac855f036d019603282dd0c4e16342dc40658112019416d85410c39019613b8205057e150c13b82050166019420680b0816709dc1028411016343042d985ed0981022613b820501120ab4058860b0b66128c18140b184ee28b4044c277040a04cc05980b10112150c27140af83ee07c2044c277026602cc05883b1011202dc057408981123c9205bc4b70939022613b80b5026602cc05883b104860c0c044840f093902d60f481e5055502ce054856c8163084413b860b055610d42f68e7f06a215741298242815f135424d40a983e61efa050c5fb1f910246195800e80d70e5c451402980522a4a034c53f0b29012e34e8388804b43a411a4007924201ac49780071252009425f804a804b00f401b8025123a248448f80690ab2249c72b84bd124501a6003892900d624bc490804b87c624c2003c03d006e01ac4978025123a24842ac892706ca001c22f891e800f001c01e80250ab2249c29b8037124201ac497891d0ef60df4491403d806e01ac4978025123a24847c087750de600f423789230096249c57f87708097012c0038921006e00f423789230be211b42e685350c29012e0038921006e00f423789230be211b4035892f12563e043ba873d004a247449486c10a2a113c5eb403d924201ac497803712563e043bb864d004a24741fe84c6800f00dc261892100d624bc2e08025123a001c01e8f95123d00f625f806b125e24b449085c1126202447eb87a6806f01ac49789210b82249401b8069012202a201bc925015e249402584af124601a449885e3007a249c0128921123a00dc2f785370e0e11b400f4037924a12bc03483db006e06fa034c4b31249012e012891d124200f4493806b125e24ac0258ea9123d012e01b88fd125615d4012891d124200f44938365124a01ac49785c10f5a1ea425c89311f0213fc474896d0eea1dcc3b685150a4a149c5eb86f30e7a1c1471d877b1f9a248c21585e3141e11042cc8e9d08ea066c0698285067609d201bc025123a248401e892700d624bc31080371206083c47a855f1256012c48f8f8111d21dcc28a8bd70ef6242408f8922806f009448e8921007a249c035892f0b8200dc48f83b90096157c47a88570c7e2b32025c025123a248401e892700d624bc754892a806f081401e8927124a2484035892f0b82009448e84b9126201a413b8037125623a44b68bd7034a17bc0e489090d6e0cc42aa4037924a103c2af88f50096097412f8503006d012e01e802500d624bc2ca85150162012a034c925097224c448980690abe24c4035892f124224ac7c0876d1c76063a034c913124201ac49785c1014100f6492892100d624bc2e08069122600f448f84b912621594050c8f505a2242201ec5650ab224ac2b98025123a244c035892f1242170447a854903f645843ba876d0b12396c2d084b3007901a60508925040a09dc03480a9124201ac49785c109660242034c2bf0966248c490806b125e170403440a1924a01ac48180a110ae2194484826f00d624bc7f187730d72248407585c10c420a3c0d2871912521024054c4af12450286490806b125e170431487730d7224b44818857156a2422035c06b124a0094050891c80d7130c0c88025123a248442b87ad0f5201ac05489310166156c49582d507fa15c449685f1085a12ec30184071212247c20e89130bca0d3c75783b91aee122c211824916061e0c0c0818303c211e491687870d6502ce0548931004a24744908923103a3ca2054c4bd1242248c23784c3004a247425f891f0ab60fcc495841d037638ba035c4c30322215c012891d0642172c03585ed23ce004c25084bf123e156c1f987de80d7215c26183210b96248448180eb126202a449185f123ce01aa054c90301d617244108f2880d7130c012891d0976247c2ad83f3083a321a012c56700d624bc49085c10152247c25d89230aba0092054c56b00d6215c498857d125e0bb4059849280d702a44928921097e247c2b3892f097a248c743806a8167179448440b18636215a054c0a9096624c2054c567015102be258891e81531574497863912421704257802512450286254801310ad0246498892f0bc601a44968473124e284c10e891d15ea01ae2ae892a80d31564012401f803e1872012c931125e1f344954011a36206440c680a9002200941ff80c70ace158400984e7178a292a012c55b002303ec0c691bd22ca148c00891b103220094013c3ff1bd50096057800b0172082c06380a10322009c05883ff00d200940ef8539065e40940ff8e110466095403586ab0cce02440ef8c8b1c6204741f886b281630ffc60f40278016082c5d08b1d166e047401381df03220ffc26b853917460cbc812839d03fe2e5411986b2815f0644056c3ff169d02a63c480fb237a459429181910152) (ReplayFast.packedGroup 6 0x12844a6805f0ab610741b1406180ba0cc47f28f1d002201742b381910662017c00684bd024e0044002841d0596001a02fc567000a01fa02ec01100ba0c84023405d800a01742b380470022156c20e8191164a172c19891e704fe17b478e405d8022011c0c8894d1581011e0098874805b00b405b402380262782002c0470c6a0012004cc8d000d001602384a1001240ac00280470976008c25f84ab0022099c874819100aa215c1df834d02d901562b48222801300140098011092d001601190e90022064425f80130b960014004908901f603e48f3883900be006c06d85ef0606073c1a684b5138d001602384a10ad2156c023802321d200440c884bf095613bc02e82a302620b6c2f780f52056006c1a681cf000a212412388570576098c46d40058022011c25f902b0046156c1a6806d095613bc00284bb0322202c562805480bb00142ad85cb0046017407a8561011a186202ec00500360ca42b08748800b008c00890fd0266457c19485690ac212ec3f88004807316bc30582ac804700e4008819102b2008c02384ab002212ec72f8569010d00e60118013002221d413c8c81002621d410282790022215c01181910ab60b6c305817f0ad2018403d803900b9018625f8047093e101a02ec023008e004c43a827902720b6c2b4805d002206442558505048202544d7838100f9017602384bb02f1008e25f80230ab6017425d8011112e0fbc44a88a31126207c44e405d80460044023819100ea0562011c4bb00220644011886902b2008c0088047032212fc0098875112e0156093885709420fac7f3834d00d622540b6866f098a0292028c4a102b20a341904023808e00440118191097e004c02e835100c20154250805110ea049c0514061897e00441a8804703223f7c0518047002212847f2832080bb00440238191097e12ac0098569094201741a6902b092d008e0088047032212fc25580130b96008c2b484a100ba0d347f3830310ea16bc30c81590426021a02ec50502b221d442b81271091008e2e58011008e064425f84ab06a2032c011805d00c216ec04180550876434404080988107020c05140cb8ab615a413140a390ae12844244023897e0d4402384ab0026008c02a843b013242f48e287f513c10266008819102b1008e0088047032212ac011807d0107014482c86f480fb004c43a813d04f1008e0088047032212ac06584a100a2008c42b4047897e011a03bcfd910f1011e00984bb000e01c4008887513ae27844ea855b13b63aac3c2864d05a6274a009c0cf0022004c0694031845a29aa009c5610ab615a406a828100262a3c0038031008e05d419240478ace020a018c0070ad218dc2b3899514960c5403b804709d5004e00880d50ad2159c0098a81132202645234013802615a4008828101aa06442e58383006203ac4c68315001d00c6003817d18ad004e14085cb0706034400880d50322001c009817d18ae03ac0518567097612843a987de80270a0406a85cb070603440088a6701d6172c018807d0be200440c880070ace062c7268a4704e60dfc0098c4d0ea610740c484a10745034600880d50322001c068856701c22a2c54a8a5114e229fc7ae83fd08de1c1439284c881c3001c070817d18ae03ac53287eb148503860088a81148e299c73280dd8ad2264206ac56701aa01fe04d807e81ab00442b38893111e034445188970976225440e807e81a30354067828100220344060c0110b9604d42b385ed097e03048f380dd000e12f4452855b0ea6107406fc4a1165e21a442240dd897e159c00888971122223c04d8893113a12f42ac88951cae226206ac0110ace12fc25e80d5112e224444a888f0136224c72b889d0ab2226206ac28101aa172c2f684bd114a3cdc2b485670022064400391e701ae028c2ad801301d6098c3e18c6481af17b425f85670b96127c25085b30ab600443a9841d0cde0bd418740d58022033c069c28101a30c8444f40cf802203440678896817b02f46538be102e2358a068c0d101aa034406980cf0bf6004425e8267112622542ee842b05020b845f2887915fa2bec35f870d1fb103562fd84bd0281034e067885681a308542fd828100220c84003801111260b341158878819f17ec1408011064103360178a428107004c52540118ab6159c2b480cd095201c400880cf01a203ec04184b105d1034625480a301d612a4003920700de021c8288a2f00b212bc88040cf8ace033a008c5610ace12a403891bd21a60dd400880cf8962026c44e401180e2028c0088137242503362b384a900e221d400989ce815302a40cb40c9805e22c2063c55f205902461888090818b15942734005836e00140de405380a6002a060c07111b902f65b8816502d102e610282910b6500b61a2802c816f21844df40898e960f3c18740658ede2b6200cc41d1b190006000801904ee019418182a901790006000824f003209dc0328595040a022415687d1229102260998e7b09310066032800104ee165400c86070c2600fa00cc019005709dc10282be8033019473f827706060aa410280190171000613b83030056022405b855b00ca0814899800121c21eec05c40b784ee08142f885b306060a5c16c40899fce00ac8998277060601940448df10552225c13b80a912c615fc0cb40b184ee081417f849f0919022613b84a10605)) (q (ReplayFast.packedGroup 6 0x196a00dc01500360074011822900c200dc131899100be03744eb405f83f2006c4fd806b1e760cc4114826f062e3714565805f1506023c28a85350d422a02047c61d16023caa02fc2b9058e036a01ec061007a128c301403d804608a401e84bf1ecd00f60c88007007a3dcc250847e807b3cec17b844b007a12f473c403d9e76064417b800f000e14a407b8287161e21d2011c05f097e00f401184b3006e12f40dd8229000e023c250819108aa37c2047c037064206ec0478191006e2a4c153809d1e1a0314649408f85c2043481986930585017e01184b30aed00f6011822900be038a018c98b1d0e00c2011c037011e018430184b3097a06ec114810101de008c01e8007001609340ca83011301023e03080de80bf023c02f4035806a0aa2058c1f303e9012e307804a812302c40c9407f81760242025c609066d00f6025852c806f29ac01e811314f200dc511807f113a1d4425e8aa0806f044c53c807f0b8200dc10282770c521db43f18e3b201d00de01b8c1d0986064444e89db01d605d40854113806e307401b846f09961c943878fd91401035e41c908901ae0c1201bc11314f2045c01b8aa100fe17042f189ea822f12cc5424115a0ae0342089c4af1509042e62990891c7a00ca082c3ff240d040e0308eac81fb09dc15540f79342315a045c08b021103c63a5805c81af16ac2d780f70add034643d8683161501de04d860300a9017e02a800e80bb017c44a405380a6299c03b805d0b82081413b80d1032203c430185d700c208047fd8a8a80bb01ac029c0d700ee014c102827701a20644183805d01e3000c2d6849f114a00ca02ec60300c229c453f8a0700ba18ca06bc05300ee081413b80d10322020403085b31086127c019405380ee05f4102827701a203c402940d1857e000a029c0d101ae014a078c17d04ee471c10280f10dd61db471d90091db203f44fc8fb313ed03f61028ff513fd03c64c6899b1f66265c15f898e80ef0c1c03b808d112621e4073c5c1234d01de0468307112e18bc44988a30ee612f438780771129017e073805f1146023444e802b1d5615943bf8ae31131017e02f84b3112d017e046885710f2017c44940e78abe00aa06fc205238e0c7407380de81df160c21f40659b322b2470840618966012e02585ed0c8a03c4766404b809603bc2f6806108ee280a030c04b00c221e403280f983223652032c17d1211018603085f50376012c2af8a0080c3012c4c085ed01de01844848a0310f20194375404b81f21914250804a81f317b42fa80f90006099c1df8e3481f31914766404b81de17b42d785a723860bfc001885710e603fc25f833f01ea336c0da804a80c303bc2f685f501f20644051806108ee36540dd807e81f317b40c8800d011903d67b3830481e3000c44b40ef81de17d42598a7281df17d42f685af01de26d48ff84c301e903be07785f501e217b453d85b70be629dc4fc8229004603e4183862d0eea1ce48d4855914e903e62fa80f101de263c007831b112903c607785f50bda29ec2f98a7713f203e44da80f10abe29e207cc4c30bda17d42d791ff01eb000c44a40f183821402077c5f5010503b602a80c1001d01a6034810a81cb08d45348b4f044a40d2071c0a503710386034853f1ed6187206fc277035903761d7845081b715ec2f486a881af3ef40414005800a07f206ac0050419034e00289de81a3001455c40cf800a0bba065c0050cad03060028442816f001411040a9800a30a2052c0051ea9028e0028f3e813700141954099800a281204ac0051379024600288ee811b00144504089800a289a043c00514c1020e0028a7c81030014553407f800a2a7a03ec005065901ee00284ac80eb084c80e841e80e3326c11b8b1280db0014188406b800a2a22030c0051545017e7c0805d9ef63f6202ac005065d00ce01980fc80a700145374051806611f2023c0a9044d00ae00280908047098c029401982fa001a009c08919350046148856e800b0014008802b000e159c00c804700aa156c3a9841d0026008c0c88f6100b9004e2ad80550ace001c00280510022064400980050ace156c20e8753008e0064015805d9aee130421685f1080d004e2b380050022156c3a98055000e004c01589db14221e143268eef013501562ad80050022159c3a980dd002200140038567008e2a2c44b8a57148e3a9411786ee808f006425e85cb0bda229409a85670022001c0098005008e275c03888970ab61d4c20e805d1509011e2ad85670032001c01580550ad2011c44e8a4b132a0a4c0ae8a22808f00440028567083a1d4c00c8047097a172c2f688a5026a001c04d805d8376117415180de80ab00142b38019008e12f42e585ed114a04d4003801305e2030406b8874808f004c008855b00e2107420289da803300442d181910ace001c002804704ce050403f817d001a1d4c00c40478022168c2b38005097a011c02a88a2808f12f400885a30322001c015817d0006011c1a68d7c80ab224444f8893078a223a028c17d01363072023c01106421f6c2b3805109420152015c0471e3a0cc479d80110056000c0238857106e2212023c02b00220c7c02e8003008d01761988f3b0662431c2e580110056001426085f120020014008863522e900ae19880050022017402f8f3b098200ac78e405f8ace0014008819100c2) (ReplayFast.packedGroup 6 0x16a42d6801b0376013c2d1861500b60174533801521ca01842b580cb15d101861f7804b0022127c21785a90b5a006c0dd804f0b46185402d90e50b62017400a905f0562038a02ec01b002a15ac04d404f8036004424f81bb07de0942008c01b0376012c00a83ef01c6081402785ed0c2a16cc13d80110942473c3c5805b87b2158c8a24011809e006c00a80e30bda1ccc10285b3037600440c88029804200a4003404f8036008400381bb097e168c1fd817d03de03e2025c4bf05be006a01fce7913d9008604680211126170401f88788043228c00d808d0096017400a80208097023425e802191460b140d5401f80ce018403384d509b20ffc0278063003e16e430e80f305b6104c0618962803f135402784d900ce018c00f83b300b60bec03480af01b212bc25884a31d8a012c30180fd0bde0e2c89381af09ea0082034c4d900ce112c031405b8ec6019a00fc08f003d013e26c804f09b20ffc007851300b6030a033c007231e136403390e90d85019e1e884d90209018e027806185ee1d8a02fd13309bd016e1ff841712c6011e567800b22d5010e84b84de8003003c00080c0805f001c25784b109b2135c2698035008645cc8ce91250e62011c02d8f970a8e253c52282f70a7200ba023d1bd09b2135c26980430e62467402d916f06d9010e8de8047006a134c26b84b122e2484c07280cc806b00dc26980430962135c26c8035001645c48de903500b6011e7d78a4c808700dc26984af00ba45c407240378962135c26c803509a612bc2598043006e1cc48ce8539004e228c31380a100fd00de25884af09a644948b98007006e253a021c4d322de010c8de836c80871cc48ce84d709b2134c02d403b95f21f440184037811602a2012c0250065006e2598191006e006c25084a3097a00ec071805d040a00343dd85ed0172438403840378036128c0308603011603b200dc0070086006c01b84bf097a00ec081805f0b46031c031804720662962031d031233e201a02fc037007645e42b780430206018425f819100d246ac0458076808700dc01d80e10322038c00682050f7500de0438007097e00dc00d82131cd2040c04e8068806f12f401b903f1cd2003402e4037832217b401d84bd097e3cec1a4805f040a01ac72680430806019c03182a300d200dc47d809301e20374298829b0345017e86180750426022c73480df0262017a034c007152604042528049810e01ea023c00d000e12f402e801b004d00ee04384bd04ce12fc72f850d008e0124018803b09463d6484b82430342031201dc4bd1cbe099c25f850d009201a4099809504fa3cec023903901160d1c7a187f100be026c01d405f800e035403e811501e1012605284bd04ce12fc72f8f43000e3cec0238347011640e402f85ed009209f4308901d052a221c15384a10b8a017202fc4a3054d012630b820501c5011e25e8e5f04ce12fc04e850d000e3d0c79d804700d200c4096860d00923cbc4288a928093128c5494047897a397c3f8808b04c1009e071800b01d9008e1548b328017008c00580270321008e00582e1003a008c19083ff095e011c02f80491ac9017e003826d211e4702024c3ff2112001c4e889e5211e02f455982f702aa1532023ce3d1cf22792011c0230016009e170801d004d008e00582e1003a06446b380a3004621e401f88a3002a022a01fc7231f950016002889680170c74005803f20a646c40978626807f002c8b28191237a111c1ff84d90116017c5e2400b801612848e3400b863a000400a8e7f04ee0d4400582590436065a005c31d1cfe000400a8351066209dc22391c701de002c847823f01d6011c06481b107d602448a485110bf200fa005d1c701de39e418e8001001639fc00a8351000e09dc2238243016a0124048897d0b0a2c8426a826680930c7400080151cfe0cc413b8447238e012415483d109620322077c31d000e09dc8e382051cf6118c23f80eba11e463c4b182a91be2225a064c56b12c600bc06488ad04e222d2073d077020d038e28780d5001d038625e805c81a7366467681671c21007600e84b3018f0c845f2401d818e28345828fab13ba034c501801d01cd031e50680c71f56073406986bd0e11031e50680d309620bcc582899b02fa2f9201bc0c7006d00562c1801481bf038401b406980d200da01ac035006d00060008036810b021401b401f803e00da01dc03b006d036e2c191b280c7018c01b40c582a200da021c043006d02ee2c18484814b163c01b400d801a00da04fc8c3006d025612780368123160c806408f8b1a00da045c55f006d021e2ae803680d7156401b405f8b06152a01ec40f006d00c62ca8036804716dc2e1401d86322f9200ac103002a21cc01180190046005400e89b31f6612f44da4023896600544db401d812a00562598023002a00f401b85750452018425e84bf023600c402f856b003a021c00581c50615017e11481b8806308a401b805f014a00c4088405f800e08a401b856b083a0b7c02f808b13e9017e01b82df083a001c114801d14aa03fc3f08ee30211007601b82df083a001c114808a802b08a401b8925002a065425e84bf0ad6295c16f841d0115006e0298090802b08a40dc8015007a00dc4928191097a043c25f856b083a0b7c11e8b6c802b00dc4928229002a006c25f856b013e295c20e82df00f6))) (q (q (ReplayFast.packedGroup 5 0x26c0298003001e02b2001c0030026001400c8055040a027c02c85bb0022021c0d98008802300440094003802a006400780ad0006004a00ac015001e08d200ac0050109004e00a8fe7001e005c3a5819100da004a00bc005002e016a00ac00f002a0a2400cc005002f02fc04f4015801e1d2c060819100270ffc3eb40118072001a007c00f07fe003c0028048801f003c0028086801f003c8748007032200ca007d0e900130014003803500650016002800907fe001c00784b300220aa40098509240e423c0734013800a002400882a92266003a008c011233a003a008c00f00ae0014008802b0ad600ba008c00507fe14e4008821f01b5004600283ff001e14e417b8e11002a004400382450059004600280a7001f00141ff8007004a12bc81980508013001426c8007000a011400f8024800b064400280090006128402d4009801e00244b1400f800a000c00780050a12462c023400f993600260018005800a001c0048191004900160048007000a00e42b5807a80130014004800f0c7206447dd84a1000e481c8478064801f004425e800e802306445458f99009d003e0078081001e028c00380150276001418380890132020c19a81730dc9003e0078013000a0c1c003817d00221f62009c00f000a0c1c317876d1cb604ec5038a7f0026005c01f800703223e648514017860e18bc3b68a071cb628a478e8fd4802704ec183833105ee3f54514400f951600544fd8925143a29cc00b8a668013001400482f7001e471406b400f800a3964899800922f201dc2f785f121d20bdc0748307001e24940c884a101a5003e00a800f0c5e0204041813b01761dfc34280a302b5003e09d87770d0e00640ad4009800a038c14c8205001e17b425185b2800b002400280130262438403080fa8027001400480130012003e0c8804a800b002402090e9001e06440258029000a013e2508d98800b001c051817d019e001454589fb088e16fc15a404b800e3c741a6875b02890106004801501c608142f682110f75004e2f682a2801306445878c9b00f6326c004801280730154029809a801300840c884a10012000c02e400980961284008800900c20d32004c4a100c2064402784a10056010401c90e9001100e630585af004200e405b88248083081424f84a1004208442d9882505120a440204061800e014c7f3405d80b60082027c4a103220084027805b80f200a2027c011000e12840c883ef0096014c78e834d07520522025c56b01d9004625e83ef009612fc00d80150376001c00885a90b5a128c24f842f009e168c30a805d00b6415c03088a50ad6032c068406187de012c008849f085e) (ReplayFast.packedGroup 3 0x2c0028277040a002400682bf000639e4069800680171284001400987fe000c004801f00bd002600180050012002c04384af000e39e4007804d01164142007c003000a423c58982f90116007c02a82a90076123c24884a3101e010c018400b8012000c002800b001e004481f916b162602a40098f5900e6025c01e80b12292008a008c0090022000c005800f0c4e02a400984af0006007c13b8005096202ac75f80f50bf200c428382408027001c0268463007d0046004800b001e189c00180a900de45ac02c80070efa19a2007c2e1003a01540608dde80130d3478e87b31e8a089404d4003800a022c003801300aa)) (q (ReplayFast.packedGroup 2 0xc0438036800300041a680010006001c06c876721d2128405940078002000c00284a1000e3c743d9808b0135001e1a68001800a022c0028003000e0bdc0004007801600240138003001a001c83b8f730ade0bf40048005001d001e0028007001f022c02a4007800e2c4c8478668801b002484480028013) (ReplayFast.packedGroup 0 0x84002800300360002001c191000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25463 : (runProg 6 (evenMask 217) (s25463,get4 s25463 0) p25463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h91 h96 h106 h109 h111 h118 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u118 (R u117 Z2737 117) 118)
  have u113 := (R u118 (R u117 Z2738 117) 118)
  have u125 := (R u118 (R u117 Z2739 117) 118)
  have u101 := (R u118 (R u117 Z2740 117) 118)
  have u85 := (R u118 (R u117 Z2741 117) 118)
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25463 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4425 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1078,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1078,Z1078⟩,⟨Z2047,Z6982,Z2047,Z2047⟩,⟨(R Z3074 u64 64),(R (R Z7768 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4811 u78 78) u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1288,(R (R Z5632 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2264,(R Z7154 u46 46),Z2264,Z2264⟩,Z3430⟩,⟨⟨Z514,(R (R Z4937 u79 79) u91 91),Z514,Z514⟩,⟨(R (R Z1497 u85 85) u125 125),(R (R Z6565 u64 64) u128 128),(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,⟨Z2635,Z7302,Z2635,Z2635⟩,Z3707⟩,⟨⟨Z771,(R (R (R Z5089 u32 32) u91 91) u96 96),Z771,Z771⟩,⟨Z1797,(R (R Z6828 u64 64) u128 128),Z1797,Z1797⟩,⟨(R u53 Z2822 53),(R Z7464 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4457 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1119,(R (R Z5516 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2079,(R (R Z7036 u64 64) u128 128),Z2079,Z2079⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z334,(R (R (R Z4836 u32 32) u78 78) u96 96),Z334,Z334⟩,⟨Z1329,(R (R Z5649 u32 32) u96 96),Z1329,Z1329⟩,⟨(R u111 (R u109 Z2325 109) 111),(R Z7184 u46 46),(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,Z3530⟩,⟨⟨(R u4 Z563 4),(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1535,Z6733,Z1535,Z1535⟩,⟨Z2675,Z7353,Z2675,Z2675⟩,Z3758⟩,⟨⟨(R u65 Z851 65),Z5176,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1838 4),(R (R Z6873 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2927 57),Z7506,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4682,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1177 u85 85) u119 119),(R (R Z5587 u32 32) u96 96),(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,⟨(R Z2161 u46 46),(R (R Z7067 u64 64) u128 128),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u68 Z372 68),(R Z4858 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1358,(R Z5714 u106 106),Z1358,Z1358⟩,⟨(R u111 (R Z2452 u79 79) 111),Z7232,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3575⟩,⟨⟨(R u109 Z644 109),(R (R Z5002 u79 79) u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1571,(R (R Z6763 u64 64) u128 128),Z1571,Z1571⟩,⟨Z2710,(R (R Z7387 u64 64) u128 128),Z2710,Z2710⟩,Z3806⟩,⟨⟨Z935,Z5247,Z935,Z935⟩,⟨(R (R Z1948 u46 46) u54 54),Z6907,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2952 57),Z7637,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4266⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4744 u78 78) u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1229 u96 96),(R (R Z5606 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 Z2226 111),(R (R Z7106 u64 64) u128 128),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3375⟩,⟨⟨(R u65 Z427 65),(R Z4892 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1442 u91 91) u96 96),Z5809,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7271 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3635⟩,⟨⟨Z707,(R Z5038 u79 79),Z707,Z707⟩,⟨Z1712,Z6785,Z1712,Z1712⟩,⟨(R u118 (R u117 Z2784 117) 118),(R (R Z7433 u64 64) u128 128),(R u118 (R u117 Z2784 117) 118),(R u118 (R u117 Z2784 117) 118)⟩,Z3861⟩,⟨⟨(R u4 Z989 4),(R (R Z5351 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2000,Z6935,Z2000,Z2000⟩,⟨(R u57 Z3010 57),(R (R Z7696 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4350 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,(R Z5453 u91 91),Z1088,Z1088⟩,⟨Z2059,Z7004,Z2059,Z2059⟩,⟨Z3087,(R Z7783 u46 46),Z3087,Z3087⟩⟩,⟨⟨Z290,(R Z4819 u78 78),Z290,Z290⟩,⟨Z1302,(R (R Z5636 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2274,(R (R Z7166 u64 64) u128 128),Z2274,Z2274⟩,Z3462⟩,⟨⟨(R Z541 u79 79),(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1505,(R (R Z6685 u64 64) u128 128),Z1505,Z1505⟩,⟨Z2649,Z7311,Z2649,Z2649⟩,Z3713⟩,⟨⟨(R Z783 u32 32),(R (R Z5115 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1815,(R (R Z6838 u64 64) u128 128),Z1815,Z1815⟩,⟨(R (R Z2881 u54 54) u64 64),(R Z7470 u46 46),(R (R Z2881 u54 54) u64 64),(R (R Z2881 u54 54) u64 64)⟩,(R Z3915 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4465 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1129,(R (R Z5520 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2083,Z7048,Z2083,Z2083⟩,⟨(R (R (R Z3179 u46 46) u54 54) u64 64),(R Z7828 u46 46),(R (R (R Z3179 u46 46) u54 54) u64 64),(R (R (R Z3179 u46 46) u54 54) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4840 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1335,Z5662,Z1335,Z1335⟩,⟨(R u109 Z2377 109),Z7192,(R u109 Z2377 109),(R u109 Z2377 109)⟩,Z3540⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6738,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2680,(R (R Z7361 u64 64) u128 128),Z2680,Z2680⟩,Z3763⟩,⟨⟨Z885,(R Z5210 u91 91),Z885,Z885⟩,⟨(R u68 Z1854 68),Z6884,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 Z2933 121),(R (R Z7530 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R (R Z4069 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4692,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1182,(R (R Z5592 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2198,Z7072,Z2198,Z2198⟩,Z3331⟩,⟨⟨(R u68 Z379 68),(R (R Z4865 u78 78) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1396,Z5734,Z1396,Z1396⟩,⟨(R (R Z2476 u46 46) u47 47),Z7239,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,Z3585⟩,⟨⟨Z654,(R Z5010 u79 79),Z654,Z654⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z6769,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2717,Z7403,Z2717,Z2717⟩,Z3827⟩,⟨⟨Z956,(R (R Z5327 u32 32) u96 96),Z956,Z956⟩,⟨(R u118 Z1962 118),(R Z6913 u46 46),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u57 Z2956 57),(R (R Z7659 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4291⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4748 u78 78) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1233 u96 96),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u111 Z2234 111),Z7119,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3384⟩,⟨⟨Z440,(R Z4898 u78 78),Z440,Z440⟩,⟨Z1447,Z5847,Z1447,Z1447⟩,⟨(R Z2581 u54 54),(R (R Z7286 u64 64) u128 128),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3645⟩,⟨⟨Z713,(R Z5045 u79 79),Z713,Z713⟩,⟨Z1735,Z6791,Z1735,Z1735⟩,⟨(R u118 (R u117 Z2788 117) 118),Z7444,(R u118 (R u117 Z2788 117) 118),(R u118 (R u117 Z2788 117) 118)⟩,Z3866⟩,⟨⟨(R u68 Z1004 68),(R Z5376 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u111 Z2012 111),Z6939,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z3014 57),(R (R Z7726 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R (R Z4369 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4441 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1100 u54 54),(R Z5498 u91 91),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2066,(R (R Z7015 u64 64) u128 128),Z2066,Z2066⟩,⟨Z3094,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z304,(R (R (R Z4827 u32 32) u78 78) u96 96),Z304,Z304⟩,⟨Z1315,(R (R Z5640 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2287,Z7175,Z2287,Z2287⟩,Z3471⟩,⟨⟨Z546,(R (R Z4964 u79 79) u91 91),Z546,Z546⟩,⟨Z1509,Z6718,Z1509,Z1509⟩,⟨(R (R Z2662 u113 113) u119 119),Z7333,(R (R Z2662 u113 113) u119 119),(R (R Z2662 u113 113) u119 119)⟩,Z3721⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z5120 u32 32) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1825 4),(R (R Z6847 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u118 Z2901 118),(R (R Z7478 u64 64) u128 128),(R u118 Z2901 118),(R u118 Z2901 118)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4531,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1135,Z5531,Z1135,Z1135⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7056,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R Z3183 u46 46) u54 54),(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4846 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1339,Z5679,Z1339,Z1339⟩,⟨(R u111 (R u109 Z2429 109) 111),Z7196,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,Z3548⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1553,Z6743,Z1553,Z1553⟩,⟨Z2691,(R Z7366 u46 46),Z2691,Z2691⟩,Z3780⟩,⟨⟨Z901,(R (R Z5236 u32 32) u96 96),Z901,Z901⟩,⟨(R u68 Z1862 68),Z6890,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u121 Z2944 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4134⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4722,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1195,(R (R Z5597 u32 32) u96 96),Z1195,Z1195⟩,⟨(R Z2215 u47 47),Z7077,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3351⟩,⟨⟨(R u1 Z392 1),(R Z4872 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1410,Z5750,Z1410,Z1410⟩,⟨(R u111 Z2482 111),(R Z7253 u46 46),(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3593⟩,⟨⟨Z660,(R (R Z5017 u79 79) u106 106),Z660,Z660⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z6774,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2729 53),Z7414,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3835⟩,⟨⟨(R Z968 u91 91),(R (R Z5341 u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u118 Z1966 118),Z6922,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u121 Z2979 121),(R (R Z7672 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4761 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,Z7128,Z2244,Z2244⟩,Z3413⟩,⟨⟨Z464,(R Z4902 u78 78),Z464,Z464⟩,⟨Z1472,Z6213,Z1472,Z1472⟩,⟨(R u118 Z2598 118),Z7294,(R u118 Z2598 118),(R u118 Z2598 118)⟩,Z3674⟩,⟨⟨Z722,(R Z5053 u79 79),Z722,Z722⟩,⟨(R Z1762 u106 106),Z6806,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2808 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3875⟩,⟨⟨(R u68 Z1012 68),(R Z5420 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2031,(R (R Z6945 u64 64) u128 128),Z2031,Z2031⟩,⟨(R u121 Z3028 121),(R Z7744 u46 46),(R u121 Z3028 121),(R u121 Z3028 121)⟩,(R Z4382 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4449 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1114,Z1114⟩,⟨Z2073,(R (R Z7026 u64 64) u128 128),Z2073,Z2073⟩,⟨(R Z3101 u128 128),(R Z7804 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z329 u79 79),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1320,(R (R Z5645 u32 32) u96 96),Z1320,Z1320⟩,⟨(R Z2292 u106 106),Z7179,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3501⟩,⟨⟨(R u4 Z555 4),(R Z4975 u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1519,Z6725,Z1519,Z1519⟩,⟨Z2668,(R (R Z7342 u64 64) u128 128),Z2668,Z2668⟩,Z3727⟩,⟨⟨(R u1 Z814 1),(R (R Z5125 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),(R (R Z6862 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2917 57),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R (R Z3999 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4579 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1160,Z5568,Z1160,Z1160⟩,⟨Z2151,Z7062,Z2151,Z2151⟩,Z3211⟩,⟨⟨(R u68 Z365 68),(R Z4852 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1346,Z5700,Z1346,Z1346⟩,⟨(R u111 Z2435 111),Z7216,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3566⟩,⟨⟨(R u68 Z592 68),(R Z4996 u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1567,Z6748,Z1567,Z1567⟩,⟨Z2700,(R (R Z7376 u64 64) u128 128),Z2700,Z2700⟩,Z3789⟩,⟨⟨Z914,(R (R Z5241 u32 32) u96 96),Z914,Z914⟩,⟨(R u53 Z1874 53),Z6901,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2948 57),(R Z7601 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4739 u78 78) u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1209,(R (R Z5602 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u111 Z2221 111),Z7087,(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3357⟩,⟨⟨(R u65 Z418 65),(R Z4883 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1420 u32 32),(R Z5783 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u111 Z2489 111),(R Z7261 u46 46),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3613⟩,⟨⟨Z669,(R Z5025 u79 79),Z669,Z669⟩,⟨(R u65 Z1689 65),Z6780,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u118 (R u117 Z2780 117) 118),Z7426,(R u118 (R u117 Z2780 117) 118),(R u118 (R u117 Z2780 117) 118)⟩,Z3854⟩,⟨⟨(R u4 Z980 4),(R (R Z5347 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1972 u101 101),Z6927,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u57 Z3000 57),(R Z7683 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R Z4326 u91 91)⟩⟩,⟨⟨⟨Z249,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z249,Z249⟩,⟨(R u121 Z1270 121),(R (R Z5621 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2253,(R Z7141 u46 46),Z2253,Z2253⟩,Z3424⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4919 u79 79),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1479,Z6501,Z1479,Z1479⟩,⟨(R Z2610 u113 113),Z7298,(R Z2610 u113 113),(R Z2610 u113 113)⟩,Z3683⟩,⟨⟨Z759,(R (R Z5060 u32 32) u96 96),Z759,Z759⟩,⟨Z1782,Z6819,Z1782,Z1782⟩,⟨(R u53 Z2818 53),Z7456,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3879⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2036,(R (R Z6970 u64 64) u128 128),Z2036,Z2036⟩,⟨(R Z3050 u91 91),(R (R Z7758 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩,Z4410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4426 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1079,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1079,Z1079⟩,⟨Z2052,Z6983,Z2052,Z2052⟩,⟨(R Z3075 u64 64),(R Z7772 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z277,(R (R Z4812 u78 78) u91 91),Z277,Z277⟩,⟨Z1290,(R (R Z5633 u32 32) u96 96),Z1290,Z1290⟩,⟨Z2266,(R (R Z7157 u64 64) u128 128),Z2266,Z2266⟩,Z3445⟩,⟨⟨Z515,(R (R (R Z4939 u32 32) u79 79) u96 96),Z515,Z515⟩,⟨(R (R Z1498 u85 85) u125 125),Z6577,(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,⟨Z2639,(R Z7303 u46 46),Z2639,Z2639⟩,Z3708⟩,⟨⟨Z773,(R (R Z5102 u32 32) u96 96),Z773,Z773⟩,⟨Z1808,Z6830,Z1808,Z1808⟩,⟨Z2859,(R (R Z7467 u64 64) u128 128),Z2859,Z2859⟩,Z3884⟩⟩,⟨⟨⟨Z35,(R (R Z4458 u32 32) u96 96),Z35,Z35⟩,⟨(R u118 Z1121 118),(R (R Z5517 u32 32) u96 96),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2080,Z7037,Z2080,Z2080⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7821,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1330,(R (R Z5650 u32 32) u96 96),Z1330,Z1330⟩,⟨(R u111 (R u109 Z2334 109) 111),(R (R Z7187 u64 64) u128 128),(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,Z3531⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1544,Z6734,Z1544,Z1544⟩,⟨Z2677,Z7356,Z2677,Z2677⟩,Z3759⟩,⟨⟨(R (R Z859 u85 85) u113 113),Z5190,(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,⟨(R u68 Z1848 68),(R (R Z6877 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2928 57),(R Z7508 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4047 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4683,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1178 u85 85) u119 119),(R (R (R Z5588 u32 32) u96 96) u106 106),(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨(R Z2162 u46 46),Z7069,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z373 68),(R (R Z4859 u78 78) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1363,(R Z5716 u106 106),Z1363,Z1363⟩,⟨Z2454,(R Z7234 u46 46),Z2454,Z2454⟩,Z3577⟩,⟨⟨(R u109 Z645 109),(R Z5007 u79 79),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1572,Z6764,Z1572,Z1572⟩,⟨Z2713,(R (R Z7391 u64 64) u128 128),Z2713,Z2713⟩,Z3808⟩,⟨⟨Z938,(R Z5258 u106 106),Z938,Z938⟩,⟨(R (R Z1949 u46 46) u54 54),Z6908,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2953 57),(R (R Z7642 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4745 u78 78) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1230 u96 96),(R (R Z5607 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 Z2228 111),Z7112,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3376⟩,⟨⟨(R u65 Z428 65),(R Z4893 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u91 91) u96 96),Z5811,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7274 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3637⟩,⟨⟨Z708,(R Z5040 u79 79),Z708,Z708⟩,⟨Z1726,Z6787,Z1726,Z1726⟩,⟨(R u118 (R u117 Z2785 117) 118),Z7435,(R u118 (R u117 Z2785 117) 118),(R u118 (R u117 Z2785 117) 118)⟩,Z3862⟩,⟨⟨(R u4 Z990 4),Z5362,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2001 u47 47),Z6936,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z3011 57),(R Z7701 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4354 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1090,(R Z5476 u91 91),Z1090,Z1090⟩,⟨Z2060,(R Z7005 u46 46),Z2060,Z2060⟩,⟨Z3088,(R (R Z7786 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z301,(R Z4822 u78 78),Z301,Z301⟩,⟨Z1310,(R (R Z5637 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2276,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2276,Z2276⟩,Z3465⟩,⟨⟨(R Z543 u91 91),(R (R Z4954 u79 79) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1506,(R (R (R Z6697 u46 46) u64 64) u128 128),Z1506,Z1506⟩,⟨Z2659,Z7323,Z2659,Z2659⟩,Z3716⟩,⟨⟨(R Z784 u32 32),(R (R Z5116 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1816,Z6839,Z1816,Z1816⟩,⟨(R (R Z2883 u54 54) u64 64),(R (R Z7473 u64 64) u128 128),(R (R Z2883 u54 54) u64 64),(R (R Z2883 u54 54) u64 64)⟩,(R (R Z3922 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4466 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1130,Z5521,Z1130,Z1130⟩,⟨(R u57 Z2086 57),(R (R Z7052 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3180 u54 54) u64 64),(R (R (R Z7829 u46 46) u64 64) u128 128),(R (R Z3180 u54 54) u64 64),(R (R Z3180 u54 54) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4842 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1336,(R Z5665 u106 106),Z1336,Z1336⟩,⟨(R u109 Z2382 109),Z7193,(R u109 Z2382 109),(R u109 Z2382 109)⟩,Z3545⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6739,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2681,Z7362,Z2681,Z2681⟩,Z3775⟩,⟨⟨Z887,(R (R Z5212 u91 91) u106 106),Z887,Z887⟩,⟨(R u68 Z1857 68),Z6885,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u121 Z2934 121),(R Z7535 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R (R Z4070 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4694,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1183,(R (R Z5594 u32 32) u96 96),Z1183,Z1183⟩,⟨(R Z2210 u47 47),Z7073,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3333⟩,⟨⟨Z384,(R (R Z4866 u78 78) u106 106),Z384,Z384⟩,⟨Z1398,Z5742,Z1398,Z1398⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z7244 u46 46),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3586⟩,⟨⟨Z655,(R Z5011 u79 79),Z655,Z655⟩,⟨(R (R Z1601 u91 91) u96 96),Z6770,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2718,(R Z7407 u46 46),Z2718,Z2718⟩,Z3829⟩,⟨⟨(R Z964 u91 91),Z5333,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1963,(R (R Z6916 u64 64) u128 128),Z1963,Z1963⟩,⟨(R u121 Z2973 121),(R Z7663 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4294⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4749 u78 78) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1234 u96 96),(R (R (R Z5613 u32 32) u96 96) u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2239,Z7120,Z2239,Z2239⟩,Z3385⟩,⟨⟨Z459,(R Z4899 u78 78),Z459,Z459⟩,⟨Z1469,Z5856,Z1469,Z1469⟩,⟨(R Z2582 u54 54),(R Z7288 u46 46),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3647⟩,⟨⟨Z716,(R Z5046 u79 79),Z716,Z716⟩,⟨Z1736,(R (R Z6792 u64 64) u128 128),Z1736,Z1736⟩,⟨(R u118 (R u117 Z2789 117) 118),Z7447,(R u118 (R u117 Z2789 117) 118),(R u118 (R u117 Z2789 117) 118)⟩,Z3868⟩,⟨⟨(R u68 Z1006 68),(R Z5378 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u111 Z2021 111),Z6940,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z3015 57),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R (R Z4370 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4442 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1101 u54 54),(R Z5501 u91 91),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2067,(R Z7018 u46 46),Z2067,Z2067⟩,⟨Z3098,Z7797,Z3098,Z3098⟩⟩,⟨⟨Z310,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z310,Z310⟩,⟨Z1316,(R (R Z5641 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2289 u106 106),Z7176,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3472⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1510,Z6719,Z1510,Z1510⟩,⟨(R (R Z2665 u113 113) u119 119),Z7334,(R (R Z2665 u113 113) u119 119),(R (R Z2665 u113 113) u119 119)⟩,Z3722⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z5121 u32 32) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1827 4),(R Z6852 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2904,(R Z7479 u46 46),Z2904,Z2904⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4566 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1137,Z5535,Z1137,Z1137⟩,⟨Z2138,Z7058,Z2138,Z2138⟩,⟨(R (R (R Z3184 u46 46) u54 54) u64 64),(R (R Z7842 u64 64) u128 128),(R (R (R Z3184 u46 46) u54 54) u64 64),(R (R (R Z3184 u46 46) u54 54) u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4847 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1340,Z5687,Z1340,Z1340⟩,⟨(R u111 (R u109 Z2430 109) 111),Z7197,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,Z3550⟩,⟨⟨(R u68 Z587 68),(R Z4991 u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1564,(R Z6744 u46 46),Z1564,Z1564⟩,⟨Z2692,(R (R Z7369 u64 64) u128 128),Z2692,Z2692⟩,Z3782⟩,⟨⟨Z908,(R (R (R Z5237 u32 32) u96 96) u106 106),Z908,Z908⟩,⟨(R u68 Z1863 68),Z6892,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u125 125),(R Z7584 u46 46),(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R u121 (R Z2945 u113 113) 121) u125 125)⟩,(R (R Z4137 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4735 u78 78) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1198,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1198,Z1198⟩,⟨(R u111 Z2216 111),(R Z7078 u46 46),(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3352⟩,⟨⟨(R u1 Z395 1),(R Z4873 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1415 u32 32),(R Z5757 u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 Z2484 111),(R (R Z7256 u64 64) u128 128),(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3594⟩,⟨⟨Z663,(R (R Z5018 u79 79) u106 106),Z663,Z663⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z6775 u46 46),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u53 Z2732 53),(R (R Z7422 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3837⟩,⟨⟨Z970,(R (R (R Z5342 u32 32) u96 96) u106 106),Z970,Z970⟩,⟨(R u118 Z1967 118),Z6923,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u121 Z2981 121),(R (R Z7677 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1248 57),(R (R Z5618 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z7131,Z2245,Z2245⟩,Z3417⟩,⟨⟨(R Z487 u78 78),(R Z4903 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1473,Z6273,Z1473,Z1473⟩,⟨Z2601,Z7295,Z2601,Z2601⟩,Z3675⟩,⟨⟨(R Z728 u47 47),(R Z5054 u79 79),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R Z1763 u106 106),Z6809,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2809 53),Z7453,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3876⟩,⟨⟨(R u68 Z1013 68),(R Z5424 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2032,(R (R Z6958 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u121 Z3036 121),(R (R Z7747 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4450 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u118 Z1115 118),(R (R Z5512 u32 32) u96 96),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨Z2076,(R Z7027 u46 46),Z2076,Z2076⟩,⟨Z3102,Z7806,Z3102,Z3102⟩⟩,⟨⟨Z330,(R (R (R Z4833 u32 32) u78 78) u96 96),Z330,Z330⟩,⟨Z1325,(R (R Z5646 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2293,Z7180,Z2293,Z2293⟩,Z3503⟩,⟨⟨(R u4 Z557 4),(R Z4977 u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1520,(R Z6727 u46 46),Z1520,Z1520⟩,⟨Z2669,Z7344,Z2669,Z2669⟩,Z3729⟩,⟨⟨(R u1 Z819 1),(R (R Z5126 u32 32) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1834 4),(R Z6865 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2918 57),(R (R Z7488 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4009 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4582 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1161,Z5570,Z1161,Z1161⟩,⟨(R Z2157 u46 46),Z7063,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u68 Z366 68),(R Z4855 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1347,Z5701,Z1347,Z1347⟩,⟨(R u111 (R u109 Z2438 109) 111),Z7220,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3568⟩,⟨⟨Z599,(R Z4999 u79 79),Z599,Z599⟩,⟨Z1568,Z6751,Z1568,Z1568⟩,⟨Z2701,(R Z7379 u46 46),Z2701,Z2701⟩,Z3799⟩,⟨⟨Z915,(R (R Z5244 u32 32) u96 96),Z915,Z915⟩,⟨Z1924,Z6902,Z1924,Z1924⟩,⟨(R u57 Z2949 57),(R (R Z7622 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4254 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4740 u78 78) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1212,(R (R Z5603 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u111 Z2222 111),(R Z7091 u46 46),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3359⟩,⟨⟨(R u65 Z421 65),(R Z4885 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1435,(R Z5784 u106 106),Z1435,Z1435⟩,⟨Z2491,(R (R Z7264 u64 64) u128 128),Z2491,Z2491⟩,Z3620⟩,⟨⟨(R Z675 u46 46),(R Z5026 u79 79),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1694 65),Z6781,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u118 (R u117 Z2781 117) 118),Z7427,(R u118 (R u117 Z2781 117) 118),(R u118 (R u117 Z2781 117) 118)⟩,Z3858⟩,⟨⟨(R u4 Z984 4),(R (R Z5348 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1977,(R Z6928 u46 46),Z1977,Z1977⟩,⟨(R u57 Z3001 57),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4330 u91 91) u106 106)⟩⟩,⟨⟨⟨Z250,(R (R Z4801 u78 78) u91 91),Z250,Z250⟩,⟨(R u121 Z1271 121),(R (R Z5622 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2254,(R (R Z7144 u64 64) u128 128),Z2254,Z2254⟩,Z3425⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4921 u79 79),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1485,Z6513,Z1485,Z1485⟩,⟨Z2613,Z7299,Z2613,Z2613⟩,Z3684⟩,⟨⟨Z760,Z5074,Z760,Z760⟩,⟨Z1787,Z6820,Z1787,Z1787⟩,⟨(R u53 Z2819 53),(R Z7457 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3880⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2038,Z6976,Z2038,Z2038⟩,⟨Z3052,(R Z7759 u46 46),Z3052,Z3052⟩,Z4414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4427 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1082,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1082,Z1082⟩,⟨Z2053,(R (R Z6991 u64 64) u128 128),Z2053,Z2053⟩,⟨Z3076,(R (R Z7775 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4813 u32 32) u78 78) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1296,(R (R Z5634 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2267,(R Z7159 u46 46),Z2267,Z2267⟩,Z3452⟩,⟨⟨Z517,(R Z4940 u79 79),Z517,Z517⟩,⟨(R (R Z1499 u85 85) u125 125),Z6581,(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨Z2647,Z7305,Z2647,Z2647⟩,Z3710⟩,⟨⟨(R Z779 u32 32),Z5108,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1813,Z6831,Z1813,Z1813⟩,⟨Z2878,Z7468,Z2878,Z2878⟩,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4461 u32 32) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u118 Z1122 118),(R (R Z5518 u32 32) u96 96),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2081,Z7038,Z2081,Z2081⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7822 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4838 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1331,(R (R Z5651 u32 32) u96 96),Z1331,Z1331⟩,⟨(R (R u109 (R Z2346 u101 101) 109) u125 125),Z7189,(R (R u109 (R Z2346 u101 101) 109) u125 125),(R (R u109 (R Z2346 u101 101) 109) u125 125)⟩,Z3534⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4984 u32 32) u79 79) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6735,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2678,Z7357,Z2678,Z2678⟩,Z3760⟩,⟨⟨Z864,(R Z5193 u91 91),Z864,Z864⟩,⟨(R u68 Z1851 68),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z2929 57),(R (R Z7511 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R Z4061 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4686,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1179 u85 85) u119 119),(R (R Z5589 u32 32) u96 96),(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,⟨Z2189,Z7070,Z2189,Z2189⟩,(R u111 Z3256 111)⟩,⟨⟨(R u68 Z377 68),(R (R Z4863 u78 78) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1364,Z5722,Z1364,Z1364⟩,⟨Z2472,(R (R Z7237 u64 64) u128 128),Z2472,Z2472⟩,Z3581⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5008 u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1573,Z6766,Z1573,Z1573⟩,⟨Z2714,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2714,Z2714⟩,Z3823⟩,⟨⟨Z940,Z5262,Z940,Z940⟩,⟨(R (R Z1950 u46 46) u54 54),Z6909,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2954 57),(R (R Z7651 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4278⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4746 u78 78) u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1231,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1231,Z1231⟩,⟨(R u111 Z2232 111),(R Z7114 u46 46),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3380⟩,⟨⟨(R u65 Z430 65),(R Z4896 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1444 u91 91),Z5812,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2560,(R (R Z7277 u64 64) u128 128),Z2560,Z2560⟩,Z3641⟩,⟨⟨Z710,(R Z5041 u79 79),Z710,Z710⟩,⟨Z1729,Z6788,Z1729,Z1729⟩,⟨(R u118 (R u117 Z2786 117) 118),(R Z7440 u46 46),(R u118 (R u117 Z2786 117) 118),(R u118 (R u117 Z2786 117) 118)⟩,Z3863⟩,⟨⟨(R u68 Z999 68),Z5369,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u111 Z2008 111),Z6937,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z3012 57),(R (R Z7704 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4358 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4433 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1093,(R Z5478 u91 91),Z1093,Z1093⟩,⟨Z2062,(R (R Z7008 u64 64) u128 128),Z2062,Z2062⟩,⟨Z3092,(R Z7787 u46 46),Z3092,Z3092⟩⟩,⟨⟨Z302,(R Z4824 u78 78),Z302,Z302⟩,⟨Z1311,(R (R Z5638 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2278,(R (R Z7172 u64 64) u128 128),Z2278,Z2278⟩,Z3469⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R (R Z4956 u79 79) u91 91) u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1507,Z6715,Z1507,Z1507⟩,⟨(R (R Z2660 u113 113) u119 119),(R Z7328 u46 46),(R (R Z2660 u113 113) u119 119),(R (R Z2660 u113 113) u119 119)⟩,Z3718⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z5117 u32 32) u96 96) u106 106),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1818,Z6843,Z1818,Z1818⟩,⟨(R u118 Z2897 118),Z7474,(R u118 Z2897 118),(R u118 Z2897 118)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4494,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1132,Z5525,Z1132,Z1132⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7053,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7832 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4843 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1337,(R Z5671 u106 106),Z1337,Z1337⟩,⟨(R (R Z2400 u78 78) u106 106),Z7194,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3546⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1551 u78 78),Z6740,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2689,Z7364,Z2689,Z2689⟩,Z3776⟩,⟨⟨Z895,(R (R Z5222 u32 32) u96 96),Z895,Z895⟩,⟨(R u68 Z1859 68),Z6886,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2937 121),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R (R Z4071 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4702,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1186,(R (R Z5595 u32 32) u96 96),Z1186,Z1186⟩,⟨(R Z2212 u47 47),Z7074,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3337⟩,⟨⟨Z387,(R (R Z4867 u78 78) u106 106),Z387,Z387⟩,⟨Z1403,Z5745,Z1403,Z1403⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7247 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3589⟩,⟨⟨Z657,(R (R Z5012 u79 79) u106 106),Z657,Z657⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z6772,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u53 Z2726 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3830⟩,⟨⟨Z966,Z5338,Z966,Z966⟩,⟨(R u118 Z1964 118),Z6917,(R u118 Z1964 118),(R u118 Z1964 118)⟩,⟨(R u121 Z2974 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z4298⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4750 u78 78) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1235,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1235,Z1235⟩,⟨Z2242,(R Z7124 u46 46),Z2242,Z2242⟩,Z3386⟩,⟨⟨Z461,(R Z4900 u78 78),Z461,Z461⟩,⟨Z1470,Z5860,Z1470,Z1470⟩,⟨(R Z2583 u54 54),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z2583 u54 54),(R Z2583 u54 54)⟩,Z3651⟩,⟨⟨Z717,(R Z5049 u79 79),Z717,Z717⟩,⟨(R Z1760 u106 106),Z6798,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u118 Z2805 118),Z7448,(R u118 Z2805 118),(R u118 Z2805 118)⟩,Z3873⟩,⟨⟨(R u68 Z1008 68),Z5386,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2026 u101 101) u119 119),Z6941,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R u121 Z3026 121),(R Z7737 u46 46),(R u121 Z3026 121),(R u121 Z3026 121)⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4445 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1102 u54 54),(R (R Z5509 u32 32) u96 96),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2070,(R (R Z7021 u64 64) u128 128),Z2070,Z2070⟩,⟨(R Z3099 u128 128),(R Z7799 u46 46),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z317,(R (R (R Z4829 u32 32) u78 78) u96 96),Z317,Z317⟩,⟨Z1317,(R (R Z5642 u32 32) u96 96),Z1317,Z1317⟩,⟨(R Z2290 u106 106),Z7177,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3489⟩,⟨⟨(R u4 Z551 4),(R Z4967 u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1517,Z6722,Z1517,Z1517⟩,⟨Z2666,Z7337,Z2666,Z2666⟩,Z3725⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5123 u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u4 Z1828 4),(R (R Z6855 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2910 u119 119) u128 128),(R (R Z7482 u64 64) u128 128),(R (R Z2910 u119 119) u128 128),(R (R Z2910 u119 119) u128 128)⟩,(R (R (R Z3997 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4567 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1146,Z5538,Z1146,Z1146⟩,⟨Z2140,Z7059,Z2140,Z2140⟩,⟨(R u118 Z3204 118),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4848 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1342,Z5689,Z1342,Z1342⟩,⟨(R u111 Z2432 111),(R Z7198 u46 46),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3555⟩,⟨⟨(R u68 Z589 68),(R (R Z4992 u79 79) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1565,Z6746,Z1565,Z1565⟩,⟨Z2694,Z7371,Z2694,Z2694⟩,Z3784⟩,⟨⟨Z911,(R (R Z5238 u32 32) u96 96),Z911,Z911⟩,⟨(R u68 Z1864 68),(R Z6897 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2946,(R (R Z7587 u64 64) u128 128),Z2946,Z2946⟩,(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4736 u78 78) u79 79) u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1203 u32 32),(R (R Z5599 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2219,Z7080,Z2219,Z2219⟩,Z3353⟩,⟨⟨(R u1 Z398 1),(R Z4874 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1418,(R Z5768 u106 106),Z1418,Z1418⟩,⟨(R u111 Z2485 111),Z7259,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3595⟩,⟨⟨Z664,(R (R Z5019 u79 79) u106 106),Z664,Z664⟩,⟨Z1659,Z6777,Z1659,Z1659⟩,⟨(R u53 Z2735 53),Z7424,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3840⟩,⟨⟨(R u4 Z976 4),(R (R Z5343 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1968,Z6924,Z1968,Z1968⟩,⟨(R Z2998 u106 106),(R Z7678 u46 46),(R Z2998 u106 106),(R Z2998 u106 106)⟩,(R (R (R Z4318 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨Z228,(R (R (R Z4786 u32 32) u78 78) u96 96),Z228,Z228⟩,⟨Z1256,(R (R Z5619 u32 32) u96 96),Z1256,Z1256⟩,⟨Z2246,(R Z7133 u46 46),Z2246,Z2246⟩,Z3418⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z4908 u32 32) u79 79) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1474,(R (R Z6345 u64 64) u128 128),Z1474,Z1474⟩,⟨Z2602,Z7296,Z2602,Z2602⟩,Z3677⟩,⟨⟨(R Z731 u47 47),(R Z5055 u79 79),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R Z1764 u106 106),(R Z6814 u46 46),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2810 53),Z7454,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3877⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2033,Z6965,Z2033,Z2033⟩,⟨(R u121 Z3037 121),(R (R Z7753 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4453 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1116,(R (R Z5514 u32 32) u96 96),Z1116,Z1116⟩,⟨Z2077,(R (R Z7030 u64 64) u128 128),Z2077,Z2077⟩,⟨(R Z3103 u128 128),(R Z7808 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z332 u79 79),(R (R (R Z4834 u32 32) u78 78) u96 96),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1326,(R (R Z5647 u32 32) u96 96),Z1326,Z1326⟩,⟨(R Z2294 u106 106),Z7182,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3505⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1531,(R (R Z6730 u64 64) u128 128),Z1531,Z1531⟩,⟨Z2670,(R Z7349 u46 46),Z2670,Z2670⟩,Z3732⟩,⟨⟨(R u65 Z840 65),Z5137,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1836 4),(R (R Z6868 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2920 57),(R (R Z7500 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4011 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4599,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1163,Z5573,Z1163,Z1163⟩,⟨(R Z2158 u46 46),(R Z7064 u46 46),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z367 68),(R Z4856 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1349,Z5705,Z1349,Z1349⟩,⟨(R u111 (R u109 Z2439 109) 111),(R Z7223 u46 46),(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3569⟩,⟨⟨Z602,(R Z5000 u79 79),Z602,Z602⟩,⟨Z1569,Z6755,Z1569,Z1569⟩,⟨Z2703,(R (R Z7382 u64 64) u128 128),Z2703,Z2703⟩,Z3800⟩,⟨⟨Z916,(R (R Z5245 u32 32) u96 96),Z916,Z916⟩,⟨Z1937,Z6904,Z1937,Z1937⟩,⟨(R u57 Z2950 57),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R (R Z4261 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4741 u78 78) u79 79) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1215,(R (R Z5604 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2224,(R (R Z7094 u64 64) u128 128),Z2224,Z2224⟩,Z3372⟩,⟨⟨(R u65 Z422 65),(R Z4887 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1436,(R Z5786 u106 106),Z1436,Z1436⟩,⟨Z2495,Z7266,Z2495,Z2495⟩,Z3632⟩,⟨⟨(R Z676 u46 46),(R Z5027 u79 79),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1700 65),Z6783,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u118 (R u117 Z2782 117) 118),Z7428,(R u118 (R u117 Z2782 117) 118),(R u118 (R u117 Z2782 117) 118)⟩,Z3859⟩,⟨⟨(R u4 Z986 4),(R (R Z5349 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1984,(R (R Z6931 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u57 Z3002 57),(R (R Z7687 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨Z251,(R (R (R Z4803 u78 78) u91 91) u106 106),Z251,Z251⟩,⟨(R u121 Z1279 121),(R (R Z5623 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,(R Z7148 u46 46),Z2256,Z2256⟩,Z3427⟩,⟨⟨Z493,(R (R (R Z4924 u32 32) u79 79) u96 96),Z493,Z493⟩,⟨(R (R Z1495 u85 85) u125 125),Z6515,(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨Z2623,Z7300,Z2623,Z2623⟩,Z3690⟩,⟨⟨Z762,(R (R Z5075 u32 32) u96 96),Z762,Z762⟩,⟨Z1789,Z6823,Z1789,Z1789⟩,⟨(R u53 Z2820 53),(R (R Z7460 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3881⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2044,(R Z6978 u46 46),Z2044,Z2044⟩,⟨Z3072,(R (R Z7762 u64 64) u128 128),Z3072,Z3072⟩,(R (R Z4421 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1087,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1087,Z1087⟩,⟨Z2055,(R (R Z7000 u64 64) u128 128),Z2055,Z2055⟩,⟨Z3086,(R Z7778 u46 46),Z3086,Z3086⟩⟩,⟨⟨(R Z280 u78 78),(R Z4814 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1300,(R (R Z5635 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2268,(R (R Z7162 u64 64) u128 128),Z2268,Z2268⟩,Z3456⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4950 u79 79),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1500,(R Z6657 u46 46),Z1500,Z1500⟩,⟨Z2648,(R (R Z7306 u64 64) u128 128),Z2648,Z2648⟩,Z3712⟩,⟨⟨Z780,Z5113,Z780,Z780⟩,⟨Z1814,(R Z6835 u46 46),Z1814,Z1814⟩,⟨(R (R Z2880 u54 54) u64 64),Z7469,(R (R Z2880 u54 54) u64 64),(R (R Z2880 u54 54) u64 64)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4462 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1123 u85 85),(R (R Z5519 u32 32) u96 96),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z2082,Z7042,Z2082,Z2082⟩,⟨Z3158,(R Z7823 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4839 u78 78) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1334,(R (R Z5652 u32 32) u96 96),Z1334,Z1334⟩,⟨(R u109 Z2376 109),Z7191,(R u109 Z2376 109),(R u109 Z2376 109)⟩,Z3539⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1548 u96 96),Z6736,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2679,(R Z7358 u46 46),Z2679,Z2679⟩,Z3762⟩,⟨⟨Z882,(R (R (R Z5209 u32 32) u91 91) u96 96),Z882,Z882⟩,⟨(R u68 Z1853 68),(R (R Z6883 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 Z2930 121),Z7514,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4063 u79 79) u91 91)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4690,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R Z1181 u85 85) u119 119),(R (R Z5591 u32 32) u96 96),(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨Z2193,Z7071,Z2193,Z2193⟩,(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,⟨⟨(R u68 Z378 68),(R (R Z4864 u78 78) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1394,Z5723,Z1394,Z1394⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7238,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3582⟩,⟨⟨Z653,(R Z5009 u79 79),Z653,Z653⟩,⟨Z1594,Z6767,Z1594,Z1594⟩,⟨Z2715,(R (R Z7397 u64 64) u128 128),Z2715,Z2715⟩,Z3826⟩,⟨⟨Z950,(R (R (R Z5314 u32 32) u91 91) u96 96),Z950,Z950⟩,⟨Z1961,Z6910,Z1961,Z1961⟩,⟨(R u57 Z2955 57),(R Z7656 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4290⟩⟩,⟨⟨⟨Z175,(R (R Z4747 u78 78) u79 79),Z175,Z175⟩,⟨(R Z1232 u96 96),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u111 Z2233 111),(R (R Z7117 u64 64) u128 128),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3382⟩,⟨⟨(R u65 Z431 65),(R Z4897 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5814,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2576,(R (R Z7282 u64 64) u128 128),Z2576,Z2576⟩,Z3642⟩,⟨⟨Z711,(R Z5044 u79 79),Z711,Z711⟩,⟨Z1734,(R Z6789 u46 46),Z1734,Z1734⟩,⟨(R u118 (R u117 Z2787 117) 118),(R (R Z7443 u64 64) u128 128),(R u118 (R u117 Z2787 117) 118),(R u118 (R u117 Z2787 117) 118)⟩,Z3864⟩,⟨⟨(R u68 Z1002 68),Z5372,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2010,Z6938,Z2010,Z2010⟩,⟨(R u57 Z3013 57),(R (R Z7722 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4362 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4434 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1098 u54 54),(R Z5479 u91 91),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2064,Z7011,Z2064,Z2064⟩,⟨Z3093,(R (R Z7790 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z303,(R (R (R Z4826 u32 32) u78 78) u96 96),Z303,Z303⟩,⟨Z1313,(R (R Z5639 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2285,Z7173,Z2285,Z2285⟩,Z3470⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4957 u79 79) u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1508,Z6716,Z1508,Z1508⟩,⟨(R (R Z2661 u113 113) u119 119),(R (R Z7331 u64 64) u128 128),(R (R Z2661 u113 113) u119 119),(R (R Z2661 u113 113) u119 119)⟩,Z3719⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5118 u32 32) u96 96),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1822 4),(R Z6844 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u118 Z2898 118),(R Z7475 u46 46),(R u118 Z2898 118),(R u118 Z2898 118)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4506,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1134,Z5528,Z1134,Z1134⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7055,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R (R Z3182 u46 46) u54 54) u64 64),(R (R Z7836 u64 64) u128 128),(R (R (R Z3182 u46 46) u54 54) u64 64),(R (R (R Z3182 u46 46) u54 54) u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4844 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1338,Z5678,Z1338,Z1338⟩,⟨(R u111 (R u109 Z2428 109) 111),Z7195,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,Z3547⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6742,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2690,Z7365,Z2690,Z2690⟩,Z3778⟩,⟨⟨Z899,(R (R Z5235 u32 32) u96 96),Z899,Z899⟩,⟨(R u68 Z1860 68),Z6889,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2938 121),(R Z7574 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R (R Z4072 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4714,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1189,(R (R Z5596 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2213,Z7076,Z2213,Z2213⟩,Z3341⟩,⟨⟨(R u1 Z389 1),(R Z4870 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1404,Z5746,Z1404,Z1404⟩,⟨(R u111 Z2481 111),Z7248,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3591⟩,⟨⟨Z658,(R (R Z5014 u79 79) u106 106),Z658,Z658⟩,⟨(R (R Z1603 u79 79) u96 96),Z6773,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u53 Z2728 53),Z7412,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3833⟩,⟨⟨(R Z967 u91 91),(R (R Z5340 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1965,Z6921,Z1965,Z1965⟩,⟨(R u121 Z2976 121),(R Z7669 u46 46),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R (R Z7127 u64 64) u128 128),Z2243,Z2243⟩,Z3390⟩,⟨⟨Z462,(R Z4901 u78 78),Z462,Z462⟩,⟨Z1471,Z6077,Z1471,Z1471⟩,⟨(R Z2585 u54 54),(R (R Z7292 u64 64) u128 128),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3671⟩,⟨⟨Z719,(R Z5052 u79 79),Z719,Z719⟩,⟨Z1761,(R (R Z6805 u64 64) u128 128),Z1761,Z1761⟩,⟨(R u53 Z2807 53),(R Z7449 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3874⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2030,(R Z6942 u46 46),Z2030,Z2030⟩,⟨(R u121 Z3027 121),(R (R Z7740 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩,Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4446 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1113,(R (R Z5510 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2071,(R Z7023 u46 46),Z2071,Z2071⟩,⟨(R Z3100 u128 128),Z7801,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z328 u79 79),(R (R (R Z4831 u32 32) u78 78) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1319,(R (R Z5643 u32 32) u96 96),Z1319,Z1319⟩,⟨(R Z2291 u106 106),Z7178,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3495⟩,⟨⟨(R u4 Z554 4),(R Z4968 u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1518,Z6724,Z1518,Z1518⟩,⟨Z2667,(R Z7339 u46 46),Z2667,Z2667⟩,Z3726⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5124 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u4 Z1831 4),(R Z6859 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2914 57),(R Z7484 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R (R Z3998 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4574 u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1151,Z5566,Z1151,Z1151⟩,⟨Z2150,Z7061,Z2150,Z2150⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R (R Z7851 u46 46) u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4849 u78 78) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1344,Z5697,Z1344,Z1344⟩,⟨(R u111 Z2433 111),(R (R Z7201 u64 64) u128 128),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3563⟩,⟨⟨(R u68 Z590 68),(R Z4993 u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1566,(R (R Z6747 u64 64) u128 128),Z1566,Z1566⟩,⟨Z2697,(R Z7373 u46 46),Z2697,Z2697⟩,Z3787⟩,⟨⟨Z913,(R (R Z5240 u32 32) u96 96),Z913,Z913⟩,⟨Z1865,(R (R Z6900 u64 64) u128 128),Z1865,Z1865⟩,⟨(R u57 Z2947 57),(R (R Z7596 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4198⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1207 u32 32),(R (R Z5601 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 Z2220 111),(R (R Z7081 u64 64) u128 128),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3355⟩,⟨⟨(R u65 Z415 65),(R Z4875 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1419 u32 32),(R Z5770 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 Z2487 111),Z7260,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3596⟩,⟨⟨Z666,(R (R Z5020 u79 79) u106 106),Z666,Z666⟩,⟨(R u1 Z1663 1),(R (R Z6778 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u53 Z2736 53) u54 54),Z7425,(R (R u53 Z2736 53) u54 54),(R (R u53 Z2736 53) u54 54)⟩,Z3841⟩,⟨⟨(R u4 Z978 4),(R (R Z5345 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u118 Z1970 118),Z6926,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2999,(R (R Z7681 u64 64) u128 128),Z2999,Z2999⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨Z248,(R (R Z4789 u78 78) u106 106),Z248,Z248⟩,⟨(R u121 Z1268 121),(R (R Z5620 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,(R (R Z7136 u64 64) u128 128),Z2248,Z2248⟩,Z3422⟩,⟨⟨(R Z490 u106 106),(R Z4909 u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1476,Z6425,Z1476,Z1476⟩,⟨Z2606,Z7297,Z2606,Z2606⟩,Z3680⟩,⟨⟨Z758,(R Z5056 u79 79),Z758,Z758⟩,⟨Z1765,(R (R Z6817 u64 64) u128 128),Z1765,Z1765⟩,⟨(R u53 Z2817 53),Z7455,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3878⟩,⟨⟨(R u68 Z1016 68),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2034,(R Z6967 u46 46),Z2034,Z2034⟩,⟨(R u121 Z3039 121),(R Z7755 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩,Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4454 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u118 Z1117 118),(R (R Z5515 u32 32) u96 96),(R u118 Z1117 118),(R u118 Z1117 118)⟩,⟨Z2078,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2078,Z2078⟩,⟨(R Z3104 u128 128),(R Z7813 u46 46),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z333 u79 79),(R (R (R Z4835 u32 32) u78 78) u96 96),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1328,(R (R Z5648 u32 32) u96 96),Z1328,Z1328⟩,⟨(R u111 (R u109 Z2322 109) 111),Z7183,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,Z3527⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1533,Z6732,Z1533,Z1533⟩,⟨Z2671,(R (R Z7352 u64 64) u128 128),Z2671,Z2671⟩,Z3756⟩,⟨⟨(R u65 Z845 65),Z5147,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),(R Z6870 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2922 57),Z7503,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z4030 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4674,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1172,Z5583,Z1172,Z1172⟩,⟨(R Z2159 u46 46),Z7066,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u68 Z371 68),(R Z4857 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1355,(R Z5708 u106 106),Z1355,Z1355⟩,⟨(R u111 (R u109 Z2441 109) 111),Z7229,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3570⟩,⟨⟨(R Z621 u45 45),(R Z5001 u79 79),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1570,(R Z6760 u46 46),Z1570,Z1570⟩,⟨Z2709,(R Z7384 u46 46),Z2709,Z2709⟩,Z3801⟩,⟨⟨Z926,(R (R Z5246 u32 32) u96 96),Z926,Z926⟩,⟨(R (R Z1945 u46 46) u54 54),Z6906,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2951 57),Z7635,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4742 u78 78) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1218,(R (R Z5605 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2225,(R Z7103 u46 46),Z2225,Z2225⟩,Z3373⟩,⟨⟨(R u65 Z424 65),(R Z4889 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5806,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2506 u128 128),Z7267,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3633⟩,⟨⟨Z706,(R Z5028 u79 79),Z706,Z706⟩,⟨(R (R Z1706 u101 101) u113 113),Z6784,(R (R Z1706 u101 101) u113 113),(R (R Z1706 u101 101) u113 113)⟩,⟨(R u118 (R u117 Z2783 117) 118),(R Z7430 u46 46),(R u118 (R u117 Z2783 117) 118),(R u118 (R u117 Z2783 117) 118)⟩,Z3860⟩,⟨⟨(R u4 Z987 4),(R (R Z5350 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1998 u47 47),Z6934,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z3003 57),(R Z7693 u46 46),(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R Z275 u78 78),(R (R Z4804 u78 78) u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z5624 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2258,(R (R Z7151 u64 64) u128 128),Z2258,Z2258⟩,Z3428⟩,⟨⟨Z512,(R Z4925 u79 79),Z512,Z512⟩,⟨(R Z1496 u125 125),(R (R Z6529 u64 64) u128 128),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2634,Z7301,Z2634,Z2634⟩,Z3691⟩,⟨⟨Z767,Z5086,Z767,Z767⟩,⟨Z1796,(R Z6825 u46 46),Z1796,Z1796⟩,⟨(R u53 Z2821 53),Z7463,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3882⟩,⟨⟨Z1076,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1076,Z1076⟩,⟨Z2046,(R (R Z6981 u64 64) u128 128),Z2046,Z2046⟩,⟨(R Z3073 u64 64),(R (R (R Z7765 u46 46) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R (R Z4422 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25463 ok25463)
