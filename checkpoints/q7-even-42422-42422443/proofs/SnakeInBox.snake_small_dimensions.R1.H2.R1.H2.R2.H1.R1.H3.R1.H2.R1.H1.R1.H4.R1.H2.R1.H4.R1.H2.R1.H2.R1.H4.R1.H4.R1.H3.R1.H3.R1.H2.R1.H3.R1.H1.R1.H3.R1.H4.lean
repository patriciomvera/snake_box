import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s31185 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309873) (lf 6789194543922755797030) (lf 90117)) (node (lf 1368103) (lf 1144046255673950320) (lf 1368103) (lf 1368103)) (node (lf 1548473) (lf 1144040757645852750) (lf 1548473) (lf 1548473)) (node (lf 135805324288199) (lf 1022424880303865918) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1646725) (lf 3441009) (lf 8191291221909447508030) (lf 1646725)) (node (lf 103915728511117) (lf 9150422825756193669166) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638143177) (lf 9372081016405773746266) (lf 15638143177) (lf 15638143177)) (node (lf 7584194661) (lf 8117414146134136815628) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013707411) (lf 123157382332421) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286613) (lf 9371972909123995729972) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080987069898621072) (lf 1022435872199081998) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 827477) (lf 7231970434992514236436) (lf 827477) (lf 827477))) (node (node (lf 10403094669) (lf 125351037140999) (lf 10403094669) (lf 10403094669)) (node (lf 1414163272302936090) (lf 1026943872825851962) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 9224371956933029675210) (lf 124807186710560) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326211) (lf 8560226083593100328986) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1138823) (lf 3277117) (lf 8560118009296671146032) (lf 1138823)) (node (lf 8486322024707295297670) (lf 810742496161595436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042086981) (lf 131956428636244) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227529) (lf 1022435875957178438) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403045515) (lf 3539327) (lf 8191345275000580702288) (lf 10403045515)) (node (lf 34637770711055) (lf 1080987067549089838) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132727140365) (lf 8855473108646722584676) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906480301) (lf 855761998686978062) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 1026920779524898870) (lf 1237015) (lf 1237015)) (node (lf 846777897163456660) (lf 1135007169977630774) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 52232641372183) (lf 1022425976996937748) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130745) (lf 936831191234117654) (lf 16712130745) (lf 16712130745))) (node (node (lf 12819062935) (lf 1035945571099918422) (lf 12819062935) (lf 12819062935)) (node (lf 1423205656064065580) (lf 1135019264605536332) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 16980386013) (lf 1022420480512458788) (lf 16980386013) (lf 16980386013)) (node (lf 3326221) (lf 891809487940616224) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1220741) (lf 3539279) (lf 8191246178216592326704) (lf 1220741)) (node (lf 11879653541) (lf 1008918478260371500) (lf 11879653541) (lf 11879653541)) (node (lf 56630687948871) (lf 1135043453861691476) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899593) (lf 1130525567025397852) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171471) (lf 1026915279751708679) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 9371765743541136310324) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 9372081028500401651824) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974385) (lf 8117423154432903200782) (lf 1974385) (lf 1974385))) (node (node (lf 2214797333) (lf 963882479503720524) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651925158) (lf 1135030263614505014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 1022420479572934678) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2089087) (lf 8191147084731138834454) (lf 2089087) (lf 2089087))) (node (node (lf 158331889188880) (lf 136354475319416) (lf 158331889188880) (lf 158331889188880)) (node (lf 16980091061) (lf 1135030265090900044) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 1022435873809694758) (lf 17114587351) (lf 17114587351)) (node (lf 3293463) (lf 990896377800671264) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598023) (lf 3539291) (lf 8117423179721670639676) (lf 598023)) (node (lf 12550791339) (lf 8855473077860397006892) (lf 12550791339) (lf 12550791339)) (node (lf 7047028807) (lf 9298239994716249522262) (lf 7047028807) (lf 7047028807)) (node (lf 1958125) (lf 792710503452639244) (lf 1958125) (lf 1958125))) (node (node (lf 3288604689) (lf 837765192095219719) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 1026919677798547508) (lf 11879686289) (lf 11879686289)) (node (lf 12396716465226540220488) (lf 1022435872064864268) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 2023651) (lf 936830091722489876) (lf 2023651) (lf 2023651))) (node (node (lf 1270064574753816586) (lf 126452763508814) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12416639145) (lf 9298077849736501100602) (lf 12416639145) (lf 12416639145)) (node (lf 136904298930377) (lf 1022413882771505178) (lf 136904298930377) (lf 136904298930377)) (node (lf 2089185) (lf 8560181045397803286550) (lf 2089185) (lf 2089185))) (node (node (lf 88255274378863047984037892) (lf 1135032459349426276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 123159664312398) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 1022424879901212728) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 6936768495413189017636) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548871) (lf 3178809) (lf 8117396146029278461990) (lf 548871)) (node (lf 88859811120682653817520134) (lf 1135043454599921784) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 981902372551442516) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 1130517868430622782) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1384601) (lf 3449251) (lf 8560280146579838173246) (lf 1384601)) (node (lf 130303739076749) (lf 9298077843139431333934) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107553867) (lf 1135032465456332900) (lf 6107553867) (lf 6107553867)) (node (lf 8389501029) (lf 7674728317161321299980) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161207443) (lf 1035926877187244039) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 9150666023434607001652) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 1022399588717477908) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 7674701299961603538964) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832328845) (lf 131948912214023) (lf 14832328845) (lf 14832328845)) (node (lf 9224227824150620029098) (lf 1135030263882940474) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 124807857881120) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3383707) (lf 855774093314916384) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3547567) (lf 8117414165925346115632) (lf 1204363)) (node (lf 3825541159) (lf 9371756731943835041836) (lf 3825541159) (lf 3825541159)) (node (lf 97926681115943860034904068) (lf 1035953265466703956) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66528037642281) (lf 1044959921408114758) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1155085) (lf 139646903238663) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 8486529190285791756334) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827885064449117683724) (lf 9150666049822886068324) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584210991) (lf 7305649321597894688782) (lf 7584210991) (lf 7584210991))) (node (node (lf 10256777044238889312262) (lf 1135007170581987382) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 31339772698647) (lf 1080963973643927606) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110882003) (lf 1022438071625023508) (lf 122610110882003) (lf 122610110882003)) (node (lf 16711884985) (lf 6789140491931134230550) (lf 16711884985) (lf 16711884985))) (node (node (lf 14966841499) (lf 1144031962022789206) (lf 14966841499) (lf 14966841499)) (node (lf 16980091067) (lf 1035940071327039564) (lf 16980091067) (lf 16980091067)) (node (lf 52232909938767) (lf 1022431475628900388) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260687) (lf 1044931877552914464) (lf 3260687) (lf 3260687)))) (node (node (node (lf 122887) (lf 3260753) (lf 8191345257408394657840) (lf 122887)) (node (lf 15637815465) (lf 123156845723692) (lf 15637815465) (lf 15637815465)) (node (lf 98531217821735768159698950) (lf 9150566962934502342742) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9150666052579048063176) (lf 1130531064717836382) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9961593105863934074886) (lf 1116987274514333740) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 62125695672361) (lf 8412553066105004310580) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523139655) (lf 1022399588180606988) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510795824) (lf 8117504219226196017166) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972959257) (lf 1035940073541779532) (lf 5972959257) (lf 5972959257)) (node (lf 9076653868811560468630) (lf 9150611981338590085174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 1022431474689376278) (lf 1777753) (lf 1777753)) (node (lf 1720444884026638398) (lf 8117396137233185439766) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 158331889188880) (lf 138553498501127) (lf 158331889188880) (lf 158331889188880)) (node (lf 69823216705591) (lf 9150611993433217990732) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179345) (lf 1022418282294476848) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244315) (lf 1044942872669356064) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598033) (lf 3408231) (lf 8117459208518689669180) (lf 598033)) (node (lf 1417261) (lf 9298276000423524368428) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 1035951074228093018) (lf 5973352521) (lf 5973352521)) (node (lf 1941675) (lf 990868890009731084) (lf 1941675) (lf 1941675))) (node (node (lf 11879456911) (lf 1080959575597105159) (lf 11879456911) (lf 11879456911)) (node (lf 12282405043) (lf 1144013269855010868) (lf 12282405043) (lf 12282405043)) (node (lf 12396716465226540187664) (lf 1022398488803180558) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056371) (lf 7231862348601457147924) (lf 2056371) (lf 2056371))) (node (node (lf 1269899) (lf 136348368306254) (lf 1269899) (lf 1269899)) (node (lf 136901614297241) (lf 123157785247802) (lf 136901614297241) (lf 136901614297241)) (node (lf 1117015867454570648) (lf 1022424877887946778) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2072817) (lf 8191327228716233981974) (lf 2072817) (lf 2072817))) (node (node (lf 99517413499043) (lf 1144039658134208519) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325103) (lf 123159932780622) (lf 12819325103) (lf 12819325103)) (node (lf 128108474179749) (lf 1022435875017654328) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260711) (lf 7674674287159932289060) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3309881) (lf 7674701309857208188966) (lf 286739)) (node (lf 100617059360931) (lf 1144052852743716988) (lf 100617059360931) (lf 100617059360931)) (node (lf 14161584323) (lf 1117010363385823316) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 1022425980218163268) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1138699) (lf 3416479) (lf 8560226106682844512324) (lf 1138699)) (node (lf 8707655931444491223180) (lf 123156979941422) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504387) (lf 1135033564967960678) (lf 14698504387) (lf 14698504387)) (node (lf 16175177957) (lf 8191345237617185357836) (lf 16175177957) (lf 16175177957))) (node (node (lf 10182836929063844724740) (lf 1135006070465789959) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447589) (lf 9372062981116543303732) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241853525) (lf 1022407285298987028) (lf 6241853525) (lf 6241853525)) (node (lf 17114783959) (lf 8560226080294565445652) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832607381) (lf 138547391594580) (lf 14832607381) (lf 14832607381)) (node (lf 9224227823600260169882) (lf 9298194943326812946490) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 124809065988128) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260681) (lf 891803990382395424) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3342661) (lf 7674701315354766327856) (lf 1597587)) (node (lf 7046766629) (lf 9297978762848117375020) (lf 7046766629) (lf 7046766629)) (node (lf 918844288368394372) (lf 1144039658134208596) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 132506789404901) (lf 1130524466708447312) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9887797121270128132100) (lf 810742494416699399) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403519221903) (lf 9298239972726016966702) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323589) (lf 9372063007504822370404) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735119) (lf 7674638246268285353998) (lf 8523735119) (lf 8523735119))) (node (node (lf 14429642899) (lf 102263507550266) (lf 14429642899) (lf 14429642899)) (node (lf 1396146674501730326) (lf 1008923976489680950) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 135804653084887) (lf 1022401787874983958) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089211) (lf 6494001593950499291158) (lf 2089211) (lf 2089211))) (node (node (lf 14966841487) (lf 1080983764853276679) (lf 14966841487) (lf 14966841487)) (node (lf 12685058221) (lf 8486466156383682871372) (lf 12685058221) (lf 12685058221)) (node (lf 1576329145188302926) (lf 1044959919126413348) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3227925) (lf 1044936275599491104) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1171591) (lf 3178841) (lf 7674701319752812838968) (lf 1171591)) (node (lf 3154485291) (lf 1008926174841880620) (lf 3154485291) (lf 3154485291)) (node (lf 1035937878814244998) (lf 1135030265761988694) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150666052579047833768) (lf 666609712812425228) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1187857) (lf 1144008872278605868) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795094032) (lf 8043699249423435006004) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232238784527) (lf 1022408384273760268) (lf 52232238784527) (lf 52232238784527)) (node (lf 132507057856689) (lf 6789077440436839301140) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563877015) (lf 1144026464464650316) (lf 14563877015) (lf 14563877015)) (node (lf 11511025036863824265240) (lf 9298194941127789690934) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103972048106303450790821912) (lf 1130524462816133142) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114587327) (lf 8191201127926667378710) (lf 17114587327) (lf 17114587327))) (node (node (lf 11476967587) (lf 1035953265466703879) (lf 11476967587) (lf 11476967587)) (node (lf 12819325111) (lf 9150666036628746534988) (lf 12819325111) (lf 12819325111)) (node (lf 15101305049) (lf 1022425978875985968) (lf 15101305049) (lf 15101305049)) (node (lf 3244321) (lf 990906273405468704) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760605869320014184452) (lf 3228009) (lf 8117540273311982485564) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 9371756733043346669614) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399367) (lf 1144037465285181530) (lf 14027399367) (lf 14027399367)) (node (lf 1958059) (lf 7305658327697637818380) (lf 1958059) (lf 1958059))) (node (node (lf 14027202705) (lf 1144009971319816199) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 1026943872423198772) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353741) (lf 1022408384407977998) (lf 132506252353741) (lf 132506252353741)) (node (lf 1126035161941164210) (lf 7010555462912068419604) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14698111123) (lf 117656670355540) (lf 14698111123) (lf 14698111123)) (node (lf 136901614280873) (lf 1116994970223018042) (lf 136901614280873) (lf 136901614280873)) (node (lf 1794139) (lf 1022438072027676698) (lf 1794139) (lf 1794139)) (node (lf 2040033) (lf 792718200034033690) (lf 2040033) (lf 2040033))) (node (node (lf 125905692598437) (lf 1080990363466727526) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 131956428636238) (lf 17114325175) (lf 17114325175)) (node (lf 1044961022799544484) (lf 1022421581634715708) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3522861) (lf 7674692301558441803812) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 7231952435987167510576) (lf 1138821)) (node (lf 6715398561535624495238) (lf 1008901985585709100) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1613893) (lf 1117012562409111636) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 1130524465903140932) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9597722763) (lf 3408255) (lf 8560226107782356140102) (lf 9597722763)) (node (lf 1433647) (lf 1144009971320127534) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 1144046261780856944) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 7674521152677973508110) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268876947) (lf 1144013270459334708) (lf 10268876947) (lf 10268876947)) (node (lf 846777897163571364) (lf 9371783759039157452854) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1761367) (lf 1022418280415428628) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 738672804677025814) (lf 16577650871) (lf 16577650871))) (node (node (lf 120958896783508) (lf 981902375437156438) (lf 120958896783508) (lf 120958896783508)) (node (lf 68723570860077) (lf 9372062984415078187066) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766861) (lf 138004279394336) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195149) (lf 828759092217905184) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3342663) (lf 7674728336952530599984) (lf 172037)) (node (lf 11342766245) (lf 1008908582655574060) (lf 11342766245) (lf 11342766245)) (node (lf 1026932878649892996) (lf 1144040757645852756) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136905372803303) (lf 1022438076188426328) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11611021453) (lf 918828887084204039) (lf 11611021453) (lf 11611021453)) (node (lf 7010555477762724118670) (lf 9372080992216517935150) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793800333) (lf 9298276032309361573990) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194287) (lf 7674674275065304383502) (lf 16175194287) (lf 16175194287))) (node (node (lf 1677910037) (lf 1135009369605242938) (lf 1677910037) (lf 1677910037)) (node (lf 101717107859607) (lf 9298140897932261146678) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 1022408384944848918) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389369917) (lf 6789194535126662774806) (lf 8389369917) (lf 8389369917))) (node (node (lf 122058542629006) (lf 125359359058020) (lf 122058542629006) (lf 122058542629006)) (node (lf 16980091053) (lf 9150566957436944203852) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 1022421580158320678) (lf 15101321431) (lf 15101321431)) (node (lf 3162391) (lf 882809985133166624) (lf 3162391) (lf 3162391)))) (node (node (node (lf 57349) (lf 3359067) (lf 8117540271112959230008) (lf 57349)) (node (lf 11611234467) (lf 1117015864433901612) (lf 11611234467) (lf 11611234467)) (node (lf 1646665) (lf 9150611998930776129622) (lf 1646665) (lf 1646665)) (node (lf 909387) (lf 7305586270103599759372) (lf 909387) (lf 909387))) (node (node (lf 5435957263) (lf 819750798618968110) (lf 5435957263) (lf 5435957263)) (node (lf 11879702697) (lf 123157382545460) (lf 11879702697) (lf 11879702697)) (node (lf 100949364644899552838074382) (lf 1022421578413490188) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175145137) (lf 7674539170375017906196) (lf 16175145137) (lf 16175145137))) (node (node (lf 972878684850667668) (lf 119855693643854) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11511308765289616048152) (lf 9298276005921082507318) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930391) (lf 1130531059885998102) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114800369) (lf 8191237156723686408214) (lf 17114800369) (lf 17114800369))) (node (node (lf 8338730055520019054755) (lf 1080989263955099748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819292335) (lf 117653516222542) (lf 12819292335) (lf 12819292335)) (node (lf 1876195) (lf 1022439173015715888) (lf 1876195) (lf 1876195)) (node (lf 3178789) (lf 1044956066809085984) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646727) (lf 3506539) (lf 8560289152679581302844) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 9297978763947629002798) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564270277) (lf 9150621008329054142554) (lf 14564270277) (lf 14564270277)) (node (lf 2056363) (lf 8117360102938608271372) (lf 2056363) (lf 2056363))) (node (node (lf 1812111379) (lf 98964972666932) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 1144037462735044660) (lf 12550824083) (lf 12550824083)) (node (lf 1080987069898653896) (lf 1022421578547707918) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 991285) (lf 8191147083631627206676) (lf 991285) (lf 991285))) (node (node (lf 12550627475) (lf 15033073671) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 1008923976758116410) (lf 1531963) (lf 1531963)) (node (lf 1558297154291458074) (lf 124806381305888) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3195139) (lf 6936768489915630878746) (lf 3195139) (lf 3195139))) (node (node (lf 8412490009117514285188) (lf 1144040758115811430) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819308721) (lf 1035953265466703950) (lf 12819308721) (lf 12819308721)) (node (lf 1612349146718330950) (lf 1022435875286089788) (lf 1612349146718330950) (lf 1612349146718330950)) (node (lf 3178801) (lf 8191210142822503530532) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 8117360117232259432486) (lf 90119)) (node (lf 56628540203047) (lf 1144046255204073479) (lf 56628540203047) (lf 56628540203047)) (node (lf 1548465) (lf 1135039055815114830) (lf 1548465) (lf 1548465)) (node (lf 128108608413863) (lf 1022425979815510078) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1253521) (lf 3457393) (lf 8560226103384309628990) (lf 1253521)) (node (lf 130304812916909) (lf 9297996778346138517550) (lf 130304812916909) (lf 130304812916909)) (node (lf 1663051) (lf 1035953273654001764) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 8191201122429109239820) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161191059) (lf 123157382332423) (lf 14161191059) (lf 14161191059)) (node (lf 4094107701) (lf 8855473082258443518004) (lf 4094107701) (lf 4094107701)) (node (lf 8855446076609772716176) (lf 1022438071222370318) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 827445) (lf 7969840197942238478356) (lf 827445) (lf 827445))) (node (node (lf 12684845205) (lf 125353386082388) (lf 12684845205) (lf 12684845205)) (node (lf 1414164371814563866) (lf 1035951072080609338) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956933029675162) (lf 124807320944672) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3416479) (lf 8191345245313766752282) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204359) (lf 3309885) (lf 7010609521500759752752) (lf 1204359)) (node (lf 1384489) (lf 810742496564248620) (lf 1384489) (lf 1384489)) (node (lf 97926090784102505085681668) (lf 136354475212884) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454227497) (lf 1022438074980466758) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476787339) (lf 8926117895) (lf 8560280156475442823248) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 1117015864568119342) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132458639373) (lf 9150621013826612281444) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 936826793187606542) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256632912558071889926) (lf 1080963975053443126) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1499191) (lf 123157516812342) (lf 1499191) (lf 1499191)) (node (lf 1540282755513507910) (lf 1022431474555158548) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 136905775456473) (lf 990874387567869974) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14966546583) (lf 1080981567373705302) (lf 14966546583) (lf 14966546583)) (node (lf 12685107381) (lf 963882476215369804) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 1022421580024102948) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 936845484885409824) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1351813) (lf 3178833) (lf 8560181059691454447664) (lf 1351813)) (node (lf 12416524453) (lf 9298077842039919706156) (lf 12416524453) (lf 12416524453)) (node (lf 98530627489893313900199942) (lf 1144050653250650196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899561) (lf 1044959922884509788) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9961448974183116652550) (lf 1035922481221517356) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959233624260750) (lf 837768491972378676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 9372081032898448162936) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 7305793436785970806798) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825410069) (lf 123158993141767) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651925142) (lf 1144037462869262390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 1022421579084578838) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210015244632158) (lf 8560081966206000955414) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 19327623192) (lf 136354475335800) (lf 19327623192) (lf 19327623192)) (node (lf 16980091053) (lf 1144037464345657420) (lf 16980091053) (lf 16980091053)) (node (lf 1144037465621479638) (lf 1022438072832983078) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326231) (lf 999903577189629984) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598021) (lf 3162463) (lf 7969876248729490063420) (lf 598021)) (node (lf 11745452171) (lf 9150620983040286703660) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 9298276023513268551766) (lf 5436416069) (lf 5436416069)) (node (lf 1941731) (lf 828739301008474124) (lf 1941731) (lf 1941731))) (node (node (lf 5436088337) (lf 123156980342830) (lf 5436088337) (lf 5436088337)) (node (lf 16174686381) (lf 1080962874132299828) (lf 16174686381) (lf 16174686381)) (node (lf 12396576851988690042896) (lf 1022438071088152588) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023635) (lf 990873288056242196) (lf 2023635) (lf 2023635))) (node (node (lf 1270064576834265106) (lf 126452897726542) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12416639129) (lf 102260219166778) (lf 12416639129) (lf 12416639129)) (node (lf 136904298930329) (lf 1022418280818081818) (lf 136904298930329) (lf 136904298930329)) (node (lf 16980582641) (lf 8117504223624242528278) (lf 16980582641) (lf 16980582641))) (node (node (lf 88255274414891845003001860) (lf 1135032459483644004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2089151) (lf 1026938369496236110) (lf 2089151) (lf 2089151)) (node (lf 57731139018789) (lf 1022425979412856888) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 8191147092427720228900) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3211577) (lf 8560118003799113007142) (lf 155659)) (node (lf 96218610196643) (lf 1144050653250650117) (lf 96218610196643) (lf 96218610196643)) (node (lf 4765294659) (lf 123159664312404) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 1022435875420307518) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1646745) (lf 3187075) (lf 8560289153779092930622) (lf 1646745)) (node (lf 130304812884109) (lf 123156979892270) (lf 130304812884109) (lf 130304812884109)) (node (lf 13758980291) (lf 1144039664711090276) (lf 13758980291) (lf 13758980291)) (node (lf 7315693613) (lf 8560172032700990390284) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 1080962874132037639) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 9298239976024551850036) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698569923) (lf 1022401787740766228) (lf 14698569923) (lf 14698569923)) (node (lf 16712130775) (lf 8117423157731438084116) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832607387) (lf 136347495596037) (lf 14832607387) (lf 14832607387)) (node (lf 9224227824150620029082) (lf 1144037463137697850) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 138001997414432) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 936838887815544864) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3195205) (lf 8191201142220318539824) (lf 1335435)) (node (lf 7046766631) (lf 6863008545114027376684) (lf 7046766631) (lf 7046766631)) (node (lf 125907571876035) (lf 1080989262411497556) (lf 125907571876035) (lf 125907571876035)) (node (lf 108807751456828358694338600) (lf 1130531063107223622) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9887652990688889487364) (lf 783720902088310828) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015240155303) (lf 9371972905825460846638) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724082885) (lf 9298240002412830916708) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735143) (lf 7305658328797149446158) (lf 8523735143) (lf 8523735143))) (node (node (lf 12282175639) (lf 1144014369836744758) (lf 12282175639) (lf 12282175639)) (node (lf 34638307581975) (lf 1116992771199762486) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 1022439171136667668) (lf 119311441748167) (lf 119311441748167)) (node (lf 136904835801273) (lf 6936714444521079078934) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12819030159) (lf 123159933132890) (lf 12819030159) (lf 12819030159)) (node (lf 12685107381) (lf 1117004865827668044) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451415) (lf 1130517866685792292) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293455) (lf 855785088431357984) (lf 3293455) (lf 3293455)))) (node (node (node (lf 188423) (lf 3342673) (lf 8560289146082511536176) (lf 188423)) (node (lf 15637881001) (lf 1026915279752036396) (lf 15637881001) (lf 15637881001)) (node (lf 127008023060679) (lf 9298140915524447191126) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063144) (lf 639588115048153100) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11745239183) (lf 1116987273641295879) (lf 11745239183) (lf 11745239183)) (node (lf 11215841098488869093392) (lf 9371783757939645825076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 44535523139599) (lf 1022401787203895308) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507192074449) (lf 8191345238716696985614) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5973155865) (lf 1080976068271767559) (lf 5973155865) (lf 5973155865)) (node (lf 1515577) (lf 9298185933928534933558) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 1130517865746268182) (lf 48934106603593) (lf 48934106603593)) (node (lf 1720444884026638398) (lf 8191183113528157863958) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1335331) (lf 138553498591356) (lf 1335331) (lf 1335331)) (node (lf 69823216705583) (lf 9298185946023162839116) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321433) (lf 1022420481317765168) (lf 15101321433) (lf 15101321433)) (node (lf 3277083) (lf 936857579513495584) (lf 3277083) (lf 3277083)))) (node (node (node (lf 335897) (lf 3424615) (lf 8191246184813662093372) (lf 335897)) (node (lf 33538393350181) (lf 9372080991117006307372) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047094345) (lf 1080987070501879898) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 1044912086343483404) (lf 1958115) (lf 1958115))) (node (node (lf 14026940559) (lf 1116988374025961518) (lf 14026940559) (lf 14026940559)) (node (lf 12550840499) (lf 1008923976355463220) (lf 12550840499) (lf 12550840499)) (node (lf 12396716465226405969936) (lf 1022399588314824718) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1859795) (lf 8117306064141126238228) (lf 1859795) (lf 1859795))) (node (node (lf 1532059) (lf 138547391594574) (lf 1532059) (lf 1532059)) (node (lf 12416622761) (lf 1026922976333430842) (lf 12416622761) (lf 12416622761)) (node (lf 1117012018962432152) (lf 1022425977399590938) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2072801) (lf 8191345243114743496726) (lf 2072801) (lf 2072801))) (node (node (lf 125905692565667) (lf 1144039658738401380) (lf 125905692565667) (lf 125905692565667)) (node (lf 17114325179) (lf 1035947767908483150) (lf 17114325179) (lf 17114325179)) (node (lf 1062977070778040516) (lf 1022438074040942648) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3309863) (lf 8117396144929766834212) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 8117423167627042734118) (lf 548883)) (node (lf 127005338427555) (lf 1144052852877934716) (lf 127005338427555) (lf 127005338427555)) (node (lf 13624729795) (lf 1135024762163740756) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 1022431477776384068) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1006739467) (lf 3539325) (lf 8560262135479863541828) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 1080959575597416494) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504331) (lf 1144040764222718054) (lf 14698504331) (lf 14698504331)) (node (lf 16175177933) (lf 8560280119092047478796) (lf 16175177933) (lf 16175177933))) (node (node (lf 10182981044251920580612) (lf 1144013269854748677) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916265447573) (lf 9372080995515052818484) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133264076821) (lf 1022408384810631188) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114783927) (lf 8560280123490093989908) (lf 17114783927) (lf 17114783927))) (node (node (lf 14832607373) (lf 138547525812308) (lf 14832607373) (lf 14832607373)) (node (lf 1548349) (lf 9298239979323086733370) (lf 1548349) (lf 1548349)) (node (lf 68725718556749) (lf 124809334456352) (lf 68725718556749) (lf 68725718556749)) (node (lf 3293449) (lf 936839987327189024) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3162439) (lf 8117423173124600873008) (lf 1597603)) (node (lf 3825606697) (lf 9371765739143089799212) (lf 3825606697) (lf 3825606697)) (node (lf 8412634141899923931268) (lf 1080990361923141716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835916005) (lf 1022439175163199568) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9887797121270329483268) (lf 819749699107340332) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 96218744414351) (lf 9372026949020989390894) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 9372081021903331885156) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 8117360104038119899150) (lf 8523735087) (lf 8523735087))) (node (node (lf 14429905047) (lf 123157785034757) (lf 14429905047) (lf 14429905047)) (node (lf 1396149973036613654) (lf 8486466144289054965814) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 122610110881943) (lf 124804636344342) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056411) (lf 7305658333195195957270) (lf 2056411) (lf 2056411))) (node (node (lf 104463940632718) (lf 1144034161046044762) (lf 104463940632718) (lf 104463940632718)) (node (lf 1548469) (lf 9298122895628379537484) (lf 1548469) (lf 1548469)) (node (lf 1576329145188270158) (lf 1022413883576811558) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3277077) (lf 855787287454646304) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 3211609) (lf 8117423177522647384120) (lf 1237127)) (node (lf 3959791659) (lf 9150566939844758159404) (lf 3959791659) (lf 3959791659)) (node (lf 8486466154191170060422) (lf 1144037465016746070) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052578913616040) (lf 6051198665889813790732) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1140973581) (lf 1144008871808172039) (lf 1140973581) (lf 1140973581)) (node (lf 11216124826914660876304) (lf 1008918478797242420) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232104501263) (lf 1022413881831981068) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177905) (lf 7674521155976508391444) (lf 16175177905) (lf 16175177905))) (node (node (lf 12416393365) (lf 8926167118) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289750364184) (lf 9371981917422762115126) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12691900403601495359512) (lf 1022439171270885398) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9408965512754617893054) (lf 7674701301061115166742) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12013838499) (lf 1035953267681312868) (lf 12013838499) (lf 12013838499)) (node (lf 12819325103) (lf 9298239989218691383372) (lf 12819325103) (lf 12819325103)) (node (lf 15101305041) (lf 1022431476434206768) (lf 15101305041) (lf 15101305041)) (node (lf 3277089) (lf 999913472794427424) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187975) (lf 3309929) (lf 8191327249606954909756) (lf 1187975)) (node (lf 33538124849165) (lf 819750795330633774) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564270279) (lf 8486529214475047567450) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 7010555458514021908492) (lf 1859787) (lf 1859787))) (node (node (lf 936845489248256140) (lf 1144009971924451374) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12282388643) (lf 1080987067951743028) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556881) (lf 1022413881966198798) (lf 123709085556881) (lf 123709085556881)) (node (lf 1024121) (lf 7305703368091958116372) (lf 1024121) (lf 1024121))) (node (node (lf 12550627467) (lf 117656804573268) (lf 12550627467) (lf 12550627467)) (node (lf 16711622825) (lf 1135009369000935482) (lf 16711622825) (lf 16711622825)) (node (lf 52233044189211) (lf 1044959918455324698) (lf 52233044189211) (lf 52233044189211)) (node (lf 1974497) (lf 855768595756744730) (lf 1974497) (lf 1974497))) (node (node (lf 125906229469349) (lf 1117019160485757030) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819341497) (lf 136354475212878) (lf 12819341497) (lf 12819341497)) (node (lf 1062975421309026468) (lf 1022424880169648188) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440943) (lf 8191201135623248773156) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 7674674293757002055728) (lf 1204357)) (node (lf 8486285992611741450374) (lf 9150368781461153497132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55530236715075) (lf 1135026961187029076) (lf 55530236715075) (lf 55530236715075)) (node (lf 62129454243881) (lf 1022439174357893188) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403029131) (lf 3441023) (lf 8191345269503022563398) (lf 10403029131)) (node (lf 34637904994343) (lf 8043744282121173909550) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132727140421) (lf 1135043460572610680) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676909) (lf 8191029986742780477454) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147925139) (lf 100060793061383) (lf 12147925139) (lf 12147925139)) (node (lf 846777897163571348) (lf 9298077847537477845046) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 52232775721031) (lf 1022420479438716948) (lf 52232775721031) (lf 52232775721031)) (node (lf 2039929) (lf 792716001010778134) (lf 2039929) (lf 2039929))) (node (node (lf 120958896783500) (lf 123159664713814) (lf 120958896783500) (lf 120958896783500)) (node (lf 68723570810925) (lf 9372080998813587701818) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853197) (lf 1022408385884373028) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 846773490995822624) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3457357) (lf 8117450194722365145136) (lf 303109)) (node (lf 11879653543) (lf 9150422824656682041388) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 1117024657037197396) (lf 1630279) (lf 1630279)) (node (lf 132506789404841) (lf 1022439175700070488) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13758505101) (lf 94566926155820) (lf 13758505101) (lf 13758505101)) (node (lf 8781505959783715651750) (lf 1008906384169156660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 9372063008604333998182) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 8117396132835138928654) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797335) (lf 1144016568860000314) (lf 2214797335) (lf 2214797335)) (node (lf 135802102669463) (lf 1026943872557416502) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976533143) (lf 1022413882503069718) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711436585126035516) (lf 7305703369191469744150) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 122058542596238) (lf 126458870415367) (lf 122058542596238) (lf 122058542596238)) (node (lf 2072765) (lf 9298140910026889052236) (lf 2072765) (lf 2072765)) (node (lf 140202699612375) (lf 1022424878693253158) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211543) (lf 891817184522125344) (lf 3211543) (lf 3211543)))) (node (node (node (lf 139271) (lf 3391835) (lf 8191345261806441168952) (lf 139271)) (node (lf 12550774955) (lf 1135030262943416364) (lf 12550774955) (lf 12550774955)) (node (lf 4899528773) (lf 8855473100950141190230) (lf 4899528773) (lf 4899528773)) (node (lf 909355) (lf 7674521151578461880332) (lf 909355) (lf 909355))) (node (node (lf 2214731789) (lf 819750793317302279) (lf 2214731789) (lf 2214731789)) (node (lf 11879702673) (lf 1135006070466002996) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 1022424876948422668) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 792714901499150356) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1269787) (lf 119855827861582) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 9372062982216054931510) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509721) (lf 124804904779802) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089209) (lf 7674737329858134196246) (lf 2089209) (lf 2089209))) (node (node (lf 1351717) (lf 1117018060839911524) (lf 1351717) (lf 1351717)) (node (lf 1564855) (lf 15033073742) (lf 1564855) (lf 1564855)) (node (lf 1892579) (lf 1044959919931719728) (lf 1892579) (lf 1892579)) (node (lf 3195173) (lf 7010510435711887654948) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187973) (lf 3285391) (lf 7674728344649111994430) (lf 1187973)) (node (lf 103915728511141) (lf 9371765740242601426990) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012101) (lf 9298239996915272777818) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 8191147079233580695564) (lf 1663147) (lf 1663147))) (node (node (lf 1812127763) (lf 98961684070407) (lf 1812127763) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 8486529193584326639668) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229187940496) (lf 1022424877082640398) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1024101) (lf 7674674278363839266836) (lf 1024101) (lf 1024101))) (node (node (lf 14698111123) (lf 15033491540) (lf 14698111123) (lf 14698111123)) (node (lf 34638710399003) (lf 9298122885732774887482) (lf 34638710399003) (lf 34638710399003)) (node (lf 1558296054712582170) (lf 138000520839200) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3227907) (lf 8117360110635189665818) (lf 3227907) (lf 3227907))) (node (node (lf 8412526037914533249156) (lf 1144040757645852679) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564857) (lf 1080989262411497550) (lf 1564857) (lf 1564857)) (node (lf 1612349146718330918) (lf 1022438074309378108) (lf 1612349146718330918) (lf 1612349146718330918)) (node (lf 3211569) (lf 8560226089090658467876) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155655) (lf 3473719) (lf 8560081975002093977638) (lf 155655)) (node (lf 88858040197222780681601030) (lf 1135043453861691397) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1515697) (lf 1135043453861691470) (lf 1515697) (lf 1515697)) (node (lf 131407143297191) (lf 1130512370872401982) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1384593) (lf 3482023) (lf 8191327250706466537534) (lf 1384593)) (node (lf 130304007577741) (lf 9371783754641110941742) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 1080989269927788644) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 7674701295563557027852) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403111059) (lf 123157383012404) (lf 10403111059) (lf 10403111059)) (node (lf 31339638464533) (lf 9150620987438333214772) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698602707) (lf 1022439170734014478) (lf 14698602707) (lf 14698602707)) (node (lf 696373) (lf 8117414150532183326740) (lf 696373) (lf 696373))) (node (node (lf 14832328853) (lf 126452897726548) (lf 14832328853) (lf 14832328853)) (node (lf 103916399648923) (lf 1080987068354396218) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029609626) (lf 138001460477984) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 8560280126788628873242) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3162431) (lf 7674692308155511570480) (lf 1335431)) (node (lf 2751782949) (lf 1008905284120641580) (lf 2751782949) (lf 2751782949)) (node (lf 97926681079912863791333380) (lf 138553498501204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738633) (lf 1130524466037358662) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624270987) (lf 126452897726469) (lf 8191345279398627213400) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 1135030263077634094) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 9298194966416557129828) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523751535) (lf 990869989521358862) (lf 8523751535) (lf 8523751535))) (node (node (lf 10256777027746147745798) (lf 1080963973643681799) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638441930791) (lf 1026920777310175286) (lf 34638441930791) (lf 34638441930791)) (node (lf 1540282755513507862) (lf 1130517865612050452) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 16712016089) (lf 999881586956828694) (lf 16712016089) (lf 16712016089))) (node (node (lf 12819062927) (lf 1117010364258517078) (lf 12819062927) (lf 12819062927)) (node (lf 12685107373) (lf 123158993207372) (lf 12685107373) (lf 12685107373)) (node (lf 1135030266232520908) (lf 1022424878559035428) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3211535) (lf 990888681219162144) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1613957) (lf 3211601) (lf 8117504237917893689392) (lf 1613957)) (node (lf 15637749925) (lf 123156845674540) (lf 15637749925) (lf 15637749925)) (node (lf 98531217785703672605851654) (lf 1144052852273938516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803273) (lf 1130531064583618652) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9961593089371192508422) (lf 1035922479140667399) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1450033) (lf 837768492375031860) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 1022395190134030348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992464) (lf 7969885230639977381902) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972893717) (lf 123158993625164) (lf 5972893717) (lf 5972893717)) (node (lf 9076626847213796245654) (lf 8486529194683838267446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 1022424877619511318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210015244632126) (lf 7305739397988488773654) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 19327623184) (lf 138553498501125) (lf 19327623184) (lf 19327623184)) (node (lf 1564735) (lf 8486529206778466173004) (lf 1564735) (lf 1564735)) (node (lf 123710025212121) (lf 1022439172344627238) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162395) (lf 1044939574134423584) (lf 3162395) (lf 3162395)))) (node (node (node (lf 204817) (lf 3277151) (lf 8117450201319434911804) (lf 204817)) (node (lf 12550758563) (lf 9371981911925203976236) (lf 12550758563) (lf 12550758563)) (node (lf 5973286981) (lf 9372062999808240975958) (lf 5973286981) (lf 5973286981)) (node (lf 2056429) (lf 855760899175350284) (lf 2056429) (lf 2056429))) (node (node (lf 5436219409) (lf 1026916381478387758) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 1116991671688134708) (lf 16174686353) (lf 16174686353)) (node (lf 101553901283135817486237712) (lf 1022439170599796748) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023603) (lf 1044916484389994516) (lf 2023603) (lf 2023603))) (node (node (lf 1270064576834265098) (lf 131950321729614) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 16711622839) (lf 123157785198650) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454570696) (lf 1022420479841370138) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2072825) (lf 8191291199919214952470) (lf 2072825) (lf 2072825))) (node (node (lf 88255274414894044227608580) (lf 1144039658134208517) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 105015911309487) (lf 1117010363385823310) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307766132933) (lf 1022431476971077688) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211559) (lf 8560081973902582349860) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286731) (lf 3227961) (lf 7010609516003201613862) (lf 286731)) (node (lf 100617059377319) (lf 1144050653720461432) (lf 100617059377319) (lf 100617059377319)) (node (lf 13356277955) (lf 1026938369496236116) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 1130524465500487742) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1646761) (lf 3219847) (lf 7674737355146901635140) (lf 1646761)) (node (lf 6936768500368374268044) (lf 1135002771931119662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698520779) (lf 1080990369439416422) (lf 14698520779) (lf 14698520779)) (node (lf 8389500973) (lf 8117504218126684389388) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 1135006070465789957) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995749) (lf 9372026952319524274228) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569875) (lf 124804502126612) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 8560145015501272629268) (lf 16712130743) (lf 16712130743))) (node (node (lf 12684796045) (lf 136348368306260) (lf 12684796045) (lf 12684796045)) (node (lf 9224227824150619963546) (lf 9298185936127558189114) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294605) (lf 124808529051680) (lf 51133398294605) (lf 51133398294605)) (node (lf 3211529) (lf 1044925280483049504) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3260741) (lf 8560136023695180660784) (lf 1597579)) (node (lf 3288670245) (lf 819749695819005996) (lf 3288670245) (lf 3288670245)) (node (lf 125907840311491) (lf 1117018059967332436) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807751488355205487591464) (lf 1022435876628267088) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9887797105876965343236) (lf 810742494416699397) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318524477583) (lf 9298194936729743179822) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 9372026978707803340900) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 8117315068041846112270) (lf 7449927759) (lf 7449927759))) (node (node (lf 14429659287) (lf 1144014369970962486) (lf 14429659287) (lf 14429659287)) (node (lf 1396149973103861798) (lf 1135007169977679926) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 119311441748119) (lf 1044959918052671508) (lf 119311441748119) (lf 119311441748119)) (node (lf 1121531562716496056) (lf 7674584207470803320854) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14966513807) (lf 123159933149274) (lf 14966513807) (lf 14966513807)) (node (lf 12685107373) (lf 1135019264605585484) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451407) (lf 1022435873675477028) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178773) (lf 936849882931986464) (lf 3178773) (lf 3178773)))) (node (node (node (lf 319495) (lf 3424599) (lf 8117414170323392626744) (lf 319495)) (node (lf 8560118009301034123428) (lf 1116987273641623596) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023044291) (lf 1080987070233444438) (lf 127008023044291) (lf 127008023044291)) (node (lf 8855486620552901755048) (lf 6493893502061884063756) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11745222795) (lf 1135001673023848492) (lf 11745222795) (lf 11745222795)) (node (lf 91882494582086001678942224) (lf 918833285265195060) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232238784583) (lf 124803965255692) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175194289) (lf 675621310113693716) (lf 16175194289) (lf 16175194289))) (node (node (lf 10268893333) (lf 1117004866834595916) (lf 10268893333) (lf 10268893333)) (node (lf 31339772813337) (lf 9371972910223507357750) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426882133) (lf 1022435872735952918) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783983) (lf 8560117995003019984918) (lf 17114783983) (lf 17114783983))) (node (node (lf 2617548835) (lf 139653010202750) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672815) (lf 8855473095452583051340) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321425) (lf 1022421580829409328) (lf 15101321425) (lf 15101321425)) (node (lf 3178785) (lf 990900775847247904) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598041) (lf 3457383) (lf 8117504244514963456060) (lf 598041)) (node (lf 26941055082509) (lf 1008905284254859310) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047159881) (lf 1117015867520909402) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 7674584201973245181964) (lf 2056431) (lf 2056431))) (node (node (lf 11879456909) (lf 1135002772535476270) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 9371909858729212428340) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556937) (lf 124804099473422) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859763) (lf 8560036929110215540756) (lf 1859763) (lf 1859763))) (node (node (lf 1794203) (lf 138547525812302) (lf 1794203) (lf 1794203)) (node (lf 12416622745) (lf 1035930175722389562) (lf 12416622745) (lf 12416622745)) (node (lf 9150593986187843141784) (lf 1022431474957811738) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712081633) (lf 8560280124589605617686) (lf 16712081633) (lf 16712081633))) (node (node (lf 125906229436579) (lf 1080990363332509798) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819292335) (lf 1117012562409111630) (lf 12819292335) (lf 12819292335)) (node (lf 1062977070778040484) (lf 1130524465097834552) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3375405) (lf 8560118002699601379364) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548899) (lf 3391803) (lf 8117504232420335550502) (lf 548899)) (node (lf 127005875298467) (lf 6715398563727063498796) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161600707) (lf 123159932780628) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 1022435875822960708) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1812045835) (lf 3359103) (lf 8191345268403510935620) (lf 1812045835)) (node (lf 8707709974640019669132) (lf 1116988373153251374) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1117024664016584816) (lf 1679437) (lf 1679437)) (node (lf 16175177901) (lf 6493920524759159963662) (lf 16175177901) (lf 16175177901))) (node (node (lf 83418980840614172431630340) (lf 1144013270325116980) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 1008908583326662710) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 1022413882368851988) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 7674539171474529533974) (lf 16577781975) (lf 16577781975))) (node (node (lf 103364428988556) (lf 139646903238740) (lf 103364428988556) (lf 103364428988556)) (node (lf 33539064504365) (lf 9372026955618059157562) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709890977997) (lf 124809468690464) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326217) (lf 990883183660941344) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 8191210149419573297200) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 7527109346167288709164) (lf 7046832169) (lf 7046832169)) (node (lf 1026930679425286276) (lf 1117019159478976596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608659657) (lf 1044959922079203408) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11610988683) (lf 837764097616855084) (lf 11610988683) (lf 11610988683)) (node (lf 105015105872015) (lf 9298276001523035996206) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301325) (lf 9298240003512342544486) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449731119) (lf 8560081961807954444302) (lf 7449731119) (lf 7449731119))) (node (node (lf 7896026202252887867526) (lf 1080966172666970119) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 1008926175512969270) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 137998775877654) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056379) (lf 7674593214670058078230) (lf 2056379) (lf 2056379))) (node (node (lf 122056126677134) (lf 125359359041636) (lf 122056126677134) (lf 122056126677134)) (node (lf 16980091061) (lf 1008926176989364300) (lf 16980091061) (lf 16980091061)) (node (lf 123710025195735) (lf 1022418281623388198) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293461) (lf 990895278289027104) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1368199) (lf 3227993) (lf 8560172056890246201400) (lf 1368199)) (node (lf 3959808043) (lf 1026943871886327852) (lf 3959808043) (lf 3959808043)) (node (lf 1035945575462789254) (lf 8486529212276024311894) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 909421) (lf 6493920523659648335884) (lf 909421) (lf 909421))) (node (node (lf 2214731791) (lf 1144008872412823596) (lf 2214731791) (lf 2214731791)) (node (lf 11879702701) (lf 9298077846437966217268) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929465414) (lf 1022418279878557708) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057660081) (lf 8191029990041315360788) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563877013) (lf 117656670355534) (lf 14563877013) (lf 14563877013)) (node (lf 94300641405253634983526424) (lf 9298239977124063477814) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12691900403601361141784) (lf 1130525562327777302) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 17114833145) (lf 8191210135125922136086) (lf 17114833145) (lf 17114833145))) (node (node (lf 11476983971) (lf 1080989263820882020) (lf 11476983971) (lf 11476983971)) (node (lf 1564859) (lf 9298276018015710412876) (lf 1564859) (lf 1564859)) (node (lf 15101272273) (lf 1022435874480783408) (lf 15101272273) (lf 15101272273)) (node (lf 3293473) (lf 1044949469739221024) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1253511) (lf 3391851) (lf 8191345264005464424508) (lf 1253511)) (node (lf 90673421184014633310388236) (lf 1008906383766503470) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15638012103) (lf 9150612001129799385178) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 7231916387398939181068) (lf 1859755) (lf 1859755))) (node (node (lf 1204243) (lf 837768490630152197) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 1117015864970772532) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579089) (lf 1022418280012775438) (lf 132505178579089) (lf 132505178579089)) (node (lf 991333) (lf 7674638249566820237332) (lf 991333) (lf 991333))) (node (node (lf 14698111115) (lf 119855693643860) (lf 14698111115) (lf 14698111115)) (node (lf 16711622809) (lf 1144016568389894202) (lf 16711622809) (lf 16711622809)) (node (lf 51133398212635) (lf 124805575901216) (lf 51133398212635) (lf 51133398212635)) (node (lf 1144052860462170336) (lf 936833390257373210) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 125906229502117) (lf 1135033558861054054) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819341489) (lf 138553498501198) (lf 12819341489) (lf 12819341489)) (node (lf 1892455) (lf 1022425979681292348) (lf 1892455) (lf 1892455)) (node (lf 3457327) (lf 7674701308757696561188) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3195197) (lf 8117396151526836600880) (lf 1335429)) (node (lf 8486322021408760414342) (lf 9371729710346070769708) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 55530505183301) (lf 125359358771284) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500755017) (lf 1044959921273897028) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476770955) (lf 3473791) (lf 8560280150977884684358) (lf 11476770955)) (node (lf 26941189316623) (lf 9298122879135705120814) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 1144050659827368056) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484301) (lf 792711602964267022) (lf 16980484301) (lf 16980484301))) (node (node (lf 12147957909) (lf 100064484294710) (lf 12147957909) (lf 12147957909)) (node (lf 828761849185206420) (lf 100061195911222) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232775720983) (lf 1022421578950361108) (lf 52232775720983) (lf 52232775720983)) (node (lf 66527500640313) (lf 828744798566613014) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 120958896734348) (lf 1026938371710943318) (lf 120958896734348) (lf 120958896734348)) (node (lf 1423171021246464044) (lf 112155823816780) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 16980353243) (lf 1022413883442593828) (lf 16980353243) (lf 16980353243)) (node (lf 3260685) (lf 855780690384781344) (lf 3260685) (lf 3260685)))) (node (node (node (lf 565253) (lf 3440975) (lf 7674737344151785357360) (lf 565253)) (node (lf 12416524455) (lf 9297996777246626889772) (lf 12416524455) (lf 12416524455)) (node (lf 47834058006599) (lf 1135039055815114836) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915977) (lf 1044959922616074328) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13758734477) (lf 123156845395975) (lf 13758734477) (lf 13758734477)) (node (lf 8781442908838841073806) (lf 8412535051706494795828) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132676) (lf 9372081023002843512934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 8117414147233648443406) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410071) (lf 112159112151116) (lf 3825410071) (lf 3825410071)) (node (lf 100617327796375) (lf 1035951071812173878) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 1130500273559961622) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980353213) (lf 7674638250666331865110) (lf 16980353213) (lf 16980353213))) (node (node (lf 999903581216882830) (lf 126458870685798) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 12685058221) (lf 1080987069562355788) (lf 12685058221) (lf 12685058221)) (node (lf 14967070935) (lf 1022425978204897318) (lf 14967070935) (lf 14967070935)) (node (lf 3227927) (lf 936853181466918944) (lf 3227927) (lf 3227927)))) (node (node (node (lf 204807) (lf 3440987) (lf 8560280143281303289912) (lf 204807)) (node (lf 11611234443) (lf 1144037462198173740) (lf 11611234443) (lf 11611234443)) (node (lf 5436416071) (lf 9150621006130030886998) (lf 5436416071) (lf 5436416071)) (node (lf 614443) (lf 8191029985643268849676) (lf 614443) (lf 614443))) (node (node (lf 3288473613) (lf 819750798753185838) (lf 3288473613) (lf 3288473613)) (node (lf 16174686383) (lf 1144013269854961716) (lf 16174686383) (lf 16174686383)) (node (lf 44535523156041) (lf 1022425976460066828) (lf 44535523156041) (lf 44535523156041)) (node (lf 16174948529) (lf 828743699054985236) (lf 16174948529) (lf 16174948529))) (node (node (lf 50031738707979) (lf 15033475150) (lf 50031738707979) (lf 50031738707979)) (node (lf 101717107974297) (lf 9372080996614564446262) (lf 101717107974297) (lf 101717107974297)) (node (lf 136903762043081) (lf 1022407285701640218) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114734817) (lf 8117459187627968741398) (lf 17114734817) (lf 17114734817))) (node (node (lf 55528894341157) (lf 1117018059967332359) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325175) (lf 136347495596110) (lf 17114325175) (lf 17114325175)) (node (lf 1859779) (lf 1022420481854636088) (lf 1859779) (lf 1859779)) (node (lf 3227941) (lf 8560036937906308562980) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1253509) (lf 3375473) (lf 8117459209618201296958) (lf 1253509)) (node (lf 97318390243469) (lf 837765193840148526) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564335817) (lf 9298276025712291807322) (lf 14564335817) (lf 14564335817)) (node (lf 9224444023323630321834) (lf 8117396131735627300876) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10134659219) (lf 963869285229969460) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 8855464075059188760628) (lf 1482805) (lf 1482805)) (node (lf 1080978823225868432) (lf 1022425976594284558) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1024085) (lf 8117396136133673811988) (lf 1024085) (lf 1024085))) (node (node (lf 14698111115) (lf 125351037140997) (lf 14698111115) (lf 14698111115)) (node (lf 33539064422427) (lf 1008926175781404730) (lf 33539064422427) (lf 33539064422427)) (node (lf 1558297154224209946) (lf 124806918242336) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260675) (lf 8117414153830718210074) (lf 3260675) (lf 3260675))) (node (node (lf 8412526040113556504708) (lf 1144040758250029158) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564849) (lf 1117018059967332430) (lf 1564849) (lf 1564849)) (node (lf 1612349146650951718) (lf 1022439173821022268) (lf 1612349146650951718) (lf 1612349146650951718)) (node (lf 3244337) (lf 8191345250811324891172) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286727) (lf 3522871) (lf 7674674288259443916838) (lf 286727)) (node (lf 88859811084653856798556166) (lf 1135043454465704056) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 104466222612656) (lf 1144050653250650190) (lf 104466222612656) (lf 104466222612656)) (node (lf 9076870068535266394310) (lf 1022431477373730878) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1646737) (lf 3252619) (lf 8191345265104976052286) (lf 1646737)) (node (lf 103915460010125) (lf 1008918478394589230) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107537483) (lf 1117018066946818148) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 8117423153333391573004) (lf 7584194605) (lf 7584194605))) (node (node (lf 12013723795) (lf 1026919677798285319) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 9371981916323250487348) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 1044959917650018318) (lf 14430134467) (lf 14430134467)) (node (lf 17114800375) (lf 8191201126827155750932) (lf 17114800375) (lf 17114800375))) (node (node (lf 12684845197) (lf 131948912214021) (lf 12684845197) (lf 12684845197)) (node (lf 102816351084699) (lf 1117015865373425722) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224362949183415074970) (lf 124807723647008) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 792723697592205344) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3350935) (lf 7969840213335401267248) (lf 1597575)) (node (lf 3288670247) (lf 9297969755648862617644) (lf 3288670247) (lf 3288670247)) (node (lf 97926681115941660810297348) (lf 139653010145364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642313) (lf 1022439174492110918) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 131950321729543) (lf 8560289170271767347292) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 1144037462332391470) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947140) (lf 9371981942711529554020) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211023) (lf 1044913185855111182) (lf 7584211023) (lf 7584211023))) (node (node (lf 84023517546404981246148614) (lf 1116992772072472630) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930775) (lf 1035927976699134006) (lf 34638441930775) (lf 34638441930775)) (node (lf 1540282755446259734) (lf 1022435872601735188) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 16712016057) (lf 1044917583901622294) (lf 16712016057) (lf 16712016057))) (node (node (lf 14966546575) (lf 1135024762768031830) (lf 14966546575) (lf 14966546575)) (node (lf 1548475) (lf 1026932871938080844) (lf 1548475) (lf 1548475)) (node (lf 1826911) (lf 1022425978070679588) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 999895880608120864) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3244369) (lf 8560226095687728234544) (lf 1105927)) (node (lf 12416589993) (lf 1116987273641574444) (lf 12416589993) (lf 12416589993)) (node (lf 98531217821732469624815622) (lf 1008926177660452950) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803241) (lf 1044959923018727518) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81605370723237347941498886) (lf 1080958476085460999) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695688749) (lf 1008908583192444980) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898083468) (lf 1022398488668962828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13577312605488510992432) (lf 8560181040999756775438) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825475609) (lf 1026932871938015239) (lf 3825475609) (lf 3825475609)) (node (lf 9076653869361651826838) (lf 8855464076158700388406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 1022425977131155478) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210015244501054) (lf 7674674279463350894614) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 158331889188880) (lf 138553498574972) (lf 158331889188880) (lf 158331889188880)) (node (lf 34638576148527) (lf 8855464088253328293964) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321437) (lf 1044959919260631078) (lf 15101321437) (lf 15101321437)) (node (lf 3195163) (lf 936856480001851424) (lf 3195163) (lf 3195163)))) (node (node (node (lf 335889) (lf 3318163) (lf 8191237177614407335996) (lf 335889)) (node (lf 12550758539) (lf 9298239971626505338924) (lf 12550758539) (lf 12550758539)) (node (lf 7047028805) (lf 1026943874973335642) (lf 7047028805) (lf 7047028805)) (node (lf 1941707) (lf 936825693675978764) (lf 1941707) (lf 1941707))) (node (node (lf 9731956877) (lf 1080959577006932014) (lf 9731956877) (lf 9731956877)) (node (lf 8855234388183685070992) (lf 1135006070466052148) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12396716465226540220432) (lf 1044959917515800588) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056419) (lf 6936714443421567451156) (lf 2056419) (lf 2056419))) (node (node (lf 1269907) (lf 131948912164871) (lf 1269907) (lf 1269907)) (node (lf 136901614297257) (lf 1135009369000886330) (lf 136901614297257) (lf 136901614297257)) (node (lf 1008925627905540248) (lf 1022421579353014298) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980517089) (lf 8560226081394077073430) (lf 16980517089) (lf 16980517089))) (node (node (lf 99517145063587) (lf 1144039658604183652) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325111) (lf 1135024762163740750) (lf 12819325111) (lf 12819325111)) (node (lf 130307766132901) (lf 1130517868027969592) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227943) (lf 6936804524210208047140) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3277113) (lf 8117414160427787976742) (lf 548875)) (node (lf 127005338443943) (lf 1144050653250650119) (lf 127005338443943) (lf 127005338443943)) (node (lf 13624713411) (lf 1035945568885194836) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 1044959920871243838) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793767374980) (lf 3375485) (lf 8560181070686570725444) (lf 7379454317793767374980)) (node (lf 8707709976289488486564) (lf 1144009971320078382) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 1117019166458445926) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 8560226075896518934540) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 1135006071070359604) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 9298276004821570879540) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133264076869) (lf 137998641659924) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114783975) (lf 8560181044298291658772) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832279693) (lf 136348502523988) (lf 14832279693) (lf 14832279693)) (node (lf 9224218816401005428890) (lf 9371972912422530613306) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718605909) (lf 138002668584992) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227913) (lf 855775192826560544) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3293509) (lf 7305766433879904206896) (lf 1335443)) (node (lf 3825541157) (lf 1008906383632285740) (lf 3825541157) (lf 3825541157)) (node (lf 125907840344261) (lf 1135032458745249876) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751488355205353373736) (lf 1022438075651555408) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81000834017446539126980612) (lf 810742499852582956) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015240155279) (lf 9371981913024715604014) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510062301381) (lf 9298276031209849946212) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 7010555459613533536270) (lf 7449927727) (lf 7449927727))) (node (node (lf 12282159251) (lf 102259816349703) (lf 12282159251) (lf 12282159251)) (node (lf 1396149973103861782) (lf 1144014369366638646) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 122610110881991) (lf 1130531059751780372) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072827) (lf 8191093041535610290198) (lf 2072827) (lf 2072827))) (node (node (lf 14966841495) (lf 1026940570734198874) (lf 14966841495) (lf 14966841495)) (node (lf 16980091067) (lf 1008923977966075980) (lf 16980091067) (lf 16980091067)) (node (lf 69825364418639) (lf 1022438072698765348) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195157) (lf 990893079265738784) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 3473751) (lf 8191201146618365050936) (lf 581639)) (node (lf 1400875) (lf 1135001672419541036) (lf 1400875) (lf 1400875)) (node (lf 963880284776317062) (lf 1117015867252473942) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9150634525732254580904) (lf 7674485122781442850828) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 783705509597364358) (lf 1135001672419213319) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11216124826914795126800) (lf 918833285667848244) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535523106831) (lf 1022407284762116108) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057856721) (lf 6493929535256949604372) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416393367) (lf 1135019265209892940) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136309) (lf 9150620988537844842550) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691760790363645214744) (lf 1022438071759241238) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114718399) (lf 8117414151631694954518) (lf 17114718399) (lf 17114718399))) (node (node (lf 11208532131) (lf 1035953267547095140) (lf 11208532131) (lf 11208532131)) (node (lf 1432213954964701230) (lf 9150621000632472748108) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 123709890961617) (lf 1022424879364341808) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211553) (lf 1044943972181000224) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598057) (lf 3539303) (lf 8191291220809935880252) (lf 598057)) (node (lf 59926672416805) (lf 9297969756748374245422) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512069) (lf 1135030266030424154) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 8191093036038052151308) (lf 1958091) (lf 1958091))) (node (node (lf 14026940557) (lf 1144009971790233646) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 1008926175378751540) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 1022407284896333838) (lf 132505178579145) (lf 132505178579145)) (node (lf 1728691) (lf 6789194534027151147028) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 139646903238734) (lf 12550627475) (lf 12550627475)) (node (lf 16711622837) (lf 1080966172667183162) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454455960) (lf 1022435873004388378) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2040049) (lf 8560289131788860375062) (lf 2040049) (lf 2040049))) (node (node (lf 99517413531813) (lf 1080990361923141639) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551833775) (lf 1135026961187029070) (lf 140200551833775) (lf 140200551833775)) (node (lf 8707908163813707907236) (lf 1044959920468590648) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457325) (lf 7010609514903689986084) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 8191345251910836518950) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 6862972516317008347180) (lf 127005875364007) (lf 127005875364007)) (node (lf 8338874188302428700867) (lf 1026940568519524436) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642343) (lf 1022438074846249028) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812062219) (lf 3383707) (lf 8117504250012521594950) (lf 1812062219)) (node (lf 8707709976289488437388) (lf 1135002771931168814) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140427) (lf 1135039062526099568) (lf 51132727140427) (lf 51132727140427)) (node (lf 16980484325) (lf 7305586271203111387150) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182981059645284720644) (lf 1144013269854748679) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103915996881045) (lf 9150422830154240180278) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995510293) (lf 1130500273425743892) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 8191048005539336503318) (lf 16577781943) (lf 16577781943))) (node (node (lf 120956615032972) (lf 139647037456468) (lf 120956615032972) (lf 120956615032972)) (node (lf 68723570860085) (lf 9298276008120105762874) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101305051) (lf 127558583386144) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 1044926379994693664) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106501) (lf 3293511) (lf 8560145030894435418160) (lf 106501)) (node (lf 7046897705) (lf 837764094328520748) (lf 7046897705) (lf 7046897705)) (node (lf 1026932878448541828) (lf 1135033558256894036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608659625) (lf 1130531063778312272) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 13758472331) (lf 837764092583575559) (lf 13758472331) (lf 13758472331)) (node (lf 131403384938639) (lf 9372062977818008420398) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 9372026979807314968678) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194343) (lf 7305739393590442262542) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253401) (lf 1116994971095728186) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 9150566945342316298294) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 1022407285433204758) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 8191102048734865047574) (lf 2072701) (lf 2072701))) (node (node (lf 122058542629014) (lf 125359358771207) (lf 122058542629014) (lf 122058542629014)) (node (lf 1548461) (lf 8412697194487219961932) (lf 1548461) (lf 1548461)) (node (lf 15101321435) (lf 1022420480646676518) (lf 15101321435) (lf 15101321435)) (node (lf 3326229) (lf 999902477677985824) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1630343) (lf 3277145) (lf 8117504242315940200504) (lf 1630343)) (node (lf 11745468587) (lf 1080987067414872108) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575395639430) (lf 8855464093750886432854) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893003) (lf 675616912067182604) (lf 893003) (lf 893003))) (node (node (lf 3288473615) (lf 810743599364210734) (lf 3288473615) (lf 3288473615)) (node (lf 132503030849709) (lf 981883680853704756) (lf 132503030849709) (lf 132503030849709)) (node (lf 100948774286038799349235726) (lf 1022420478901846028) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175145169) (lf 8559964871516177481748) (lf 16175145169) (lf 16175145169))) (node (node (lf 14564139161) (lf 117656804573262) (lf 14564139161) (lf 14564139161)) (node (lf 11511308765289750265880) (lf 9372026953419035902006) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709622509769) (lf 1044959918186889238) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089213) (lf 7305793441184017317910) (lf 2089213) (lf 2089213))) (node (node (lf 12013854883) (lf 1080989262411497479) (lf 12013854883) (lf 12013854883)) (node (lf 17114325179) (lf 9372081008709192351820) (lf 17114325179) (lf 17114325179)) (node (lf 1013431976714764496) (lf 1022438073504071728) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326241) (lf 999920069864292384) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384583) (lf 3457387) (lf 8560280145480326545468) (lf 1384583)) (node (lf 90673421238059478307651596) (lf 9150404811357684154414) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399365) (lf 9298185953719744233562) (lf 14027399365) (lf 14027399365)) (node (lf 2056395) (lf 7674638245168773726220) (lf 2056395) (lf 2056395))) (node (node (lf 1543675923) (lf 98964972617780) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 1135030263480287284) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353681) (lf 1022420479036063758) (lf 132506252353681) (lf 132506252353681)) (node (lf 991317) (lf 8117360107336654782484) (lf 991317) (lf 991317))) (node (node (lf 14698373275) (lf 15033475156) (lf 14698373275) (lf 14698373275)) (node (lf 9150418326558640242840) (lf 8043744288718243676218) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1558297154291458122) (lf 124805710135328) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 3162371) (lf 1044919782924877850) (lf 3162371) (lf 3162371))) (node (node (lf 6641602578041397330052) (lf 1144040757645852677) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564861) (lf 139653010145358) (lf 1564861) (lf 1564861)) (node (lf 57731273252903) (lf 1022431477239513148) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522863) (lf 8117423166527531106340) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 8191183127821809025072) (lf 1597573)) (node (lf 8486322024707362447494) (lf 7527082324569524437036) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 55531042054213) (lf 126458870415444) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642341) (lf 1022431477910601798) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624254603) (lf 3506559) (lf 8117540284307098763344) (lf 13624254603)) (node (lf 34637904994319) (lf 1008926174976098350) (lf 34637904994319) (lf 34637904994319)) (node (lf 59929625501773) (lf 1144052858850623612) (lf 59929625501773) (lf 59929625501773)) (node (lf 16980484269) (lf 828740400520101902) (lf 16980484269) (lf 16980484269))) (node (node (lf 810731505810817156) (lf 123157517230134) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 846776247694688404) (lf 1116992771199713334) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 48934106488855) (lf 1022424877485293588) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130777) (lf 855766396733489174) (lf 16712130777) (lf 16712130777))) (node (node (lf 10403111055) (lf 1026938371845161046) (lf 10403111055) (lf 10403111055)) (node (lf 1423205656064114732) (lf 981896874993238092) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 15101305037) (lf 1022418281489170468) (lf 15101305037) (lf 15101305037)) (node (lf 3293453) (lf 882802288551657504) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1155205) (lf 3457359) (lf 8117459201921619902512) (lf 1155205)) (node (lf 15637749927) (lf 9371783753541599313964) (lf 15637749927) (lf 15637749927)) (node (lf 56630687899719) (lf 1144046255204073556) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915945) (lf 1022439175968505948) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7527046280383705464964) (lf 1026915281966759980) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 8486322028001467220020) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117504253868195217548) (lf 9298276037806919712880) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718383) (lf 7674701296663068655630) (lf 17114718383) (lf 17114718383))) (node (node (lf 5972893719) (lf 963882479369502796) (lf 5972893719) (lf 5972893719)) (node (lf 7010591510958326464662) (lf 1117015865104990262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 1022418280549646358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1139548160517701820) (lf 8117360108436166410262) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 158331889188880) (lf 131956428636167) (lf 158331889188880) (lf 158331889188880)) (node (lf 139100905971885) (lf 1117015866581385292) (lf 139100905971885) (lf 139100905971885)) (node (lf 17114587355) (lf 1022431475763118118) (lf 17114587355) (lf 17114587355)) (node (lf 3277079) (lf 972881979022753824) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335879) (lf 3490139) (lf 7674701321951836094524) (lf 335879)) (node (lf 11745452195) (lf 9298185928430976794668) (lf 11745452195) (lf 11745452195)) (node (lf 5973286983) (lf 9150666042126304673878) (lf 5973286983) (lf 5973286983)) (node (lf 1630363545496010794) (lf 7305604284502109274124) (lf 1630363545496010794) (lf 1630363545496010794))) (node (node (lf 5435957261) (lf 837765197128482862) (lf 5435957261) (lf 5435957261)) (node (lf 11879686313) (lf 123157382594612) (lf 11879686313) (lf 11879686313)) (node (lf 62127843434573) (lf 1022431474018287628) (lf 62127843434573) (lf 62127843434573)) (node (lf 8892402629997261095088) (lf 855765297221861396) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1270046982567772170) (lf 125353251864654) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 136901614297269) (lf 1008918479199895610) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043033) (lf 1022408385213284378) (lf 136903762043033) (lf 136903762043033)) (node (lf 2089201) (lf 8191246163922941165590) (lf 2089201) (lf 2089201))) (node (node (lf 88253503491431971867082756) (lf 1117018060974129252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564847) (lf 138546787287118) (lf 1564847) (lf 1564847)) (node (lf 1859747) (lf 1022421581366280248) (lf 1859747) (lf 1859747)) (node (lf 3260709) (lf 6789194542823244169252) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384581) (lf 3408241) (lf 8117504245614475083838) (lf 1384581)) (node (lf 130304007577765) (lf 1008908582789791790) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638077641) (lf 9372063002007264231514) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 7674692288364302270476) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 981883683739484212) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286629) (lf 9150611980239078457396) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080987069898653840) (lf 1022431474152505358) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1024053) (lf 8560117993903508357140) (lf 1024053) (lf 1024053))) (node (node (lf 14698373275) (lf 125353251864660) (lf 14698373275) (lf 14698373275)) (node (lf 1414164371881812010) (lf 9298140900131284402234) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 122610379350171) (lf 138001057775648) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293443) (lf 8117504225823265783834) (lf 3293443) (lf 3293443))) (node (node (lf 8412526040113757855876) (lf 1135039056419192944) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12685090993) (lf 1080990361923141710) (lf 12685090993) (lf 12685090993)) (node (lf 131407277777095) (lf 1044959920737026108) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260721) (lf 8560280132286187012132) (lf 3260721) (lf 3260721)))))))
set_option maxRecDepth 524288 in
private def p31185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1142184437808a10da21ac045086910e6022843887131cd41c4438b8e6a0e2a1c6c73507190e3e39a838e8bdf17642f745f38bb217ca39fc72f0e7d475e02191d6a2eb1ccc8ba515780aa455a3bbc777002d4786052867ca3bf01c408887af0f19105622985dd082a1bc2284c5070a1200d28eec67523b946c60a2803d2361477633980a7228d476e0ce8199013602fa2fdc6ab0bf5431e209845086d316e4863436786d20d9a8eccbf50b5e31422b1cbf50b5a31ba2b0c5610ac50d9e1b3808ea3af01dc01281faa3ab014c02a8348916b0dbc19048b3916622ac1e388b4a3331abc8ea48c3918622cc45588b50d5e080c12a919890d71c3443551d5840617ea8e9c2e3052d204e0a1911a8f131e244095139a2720a8a3f7c8850fdd474612a837e8af316ac2bc483f910a20fa8e7c5ab0e8546c628a91b0a39b0bec37851cb84aa0f1c1bf51c58082010c8e251c98082010c8e3c2eb07560c7a8e2c36f07660c828ccc5fb23320dfa8dec04100860ba48de51c383ba36828e0c2251b8d46a68d48070a37f0aa41578390911301c48d480b290d70d941ed8340907b21ac444883ca37b0d9418e51bb8fa6071a3c7c8870f1e01c23ebc84b0382209c3eb519380e2464c0ef42ab8556086a8dcc52f0a6e06ea8dbc8510f73222c3dc45638ac6023a4abc4cf0a3e255a8dac5150f231e4403851b38382466e8cd87bca36346ac08988530f5f22343d750e98b222f0a3ccc79921d20b4a8d7c397147146b65148397147d46ae2328554a3532fbc3c651a78fa207225dacc150b262ed2629c5910b1e2e925fbc0f702492f865f08bf70b52314a5f0c5ab0b5a2f825f4cc7117d216bc62351a598de2f042c68c24a34731bc2d58c50a34306fc886d10d0f31200e444880290ab221c42a519f8f9a1e8e44587a2a33b070442a919b910e1f428ccc86d102d312e4228bef911a1e625f3cbef0b562f9a5f7cc4b0b5e2fba8cbc329223522be1cc8397115d46563cc888d0f752f8e2d585ad17c51f5640081c910ce1f528c9c7db0f191e463c8811310f61eca8c8c555222f01c488b8856a31f014416147dd910e1f724f5c9e713d6023a8c6c0eb011d462e2c68c2ea313055c0474be78b5a2f9a8c3c6b9057d461611681dea30745d42c3867d0a1a142c12e918184b200d2864c16b219121860c58fc09037206c4148860909b2224426517f8d4a16ac42f517d81e2023a8bdc829103521b6442886ca2f30f241bf51778d561d0a8bac6730dd6161a8a8c4410bf142c623d808ea15f1cd4857838f21620bdc17c91508f8b222c3e251738fa645c688b8070a15f1cd433d826504ce42ba406c887101945be1d39164a2db0e9c0b591669023219c40847898f121fb243bc8770cbd453e39a86ef05ee0be48a78588a2d71bf4572516989be1b228b3c73504c20f4c1c6516582d615a244bc6a1017a0a4a42cc89710b1458e3588748a23301c488c83588ad31cd417883e7071515962b2808b0ad1458639a83eb0ea5457e38c81330691151642c878910fa1b2229fc5450dc614fa8aec6b3079a1d128adc6ab0e89456611f82390bd9455e2ed85df0435217e43a87428f0b1e1442f51558b22454e2d684890d621d0c448c4ff0aed216e448885aa2a3124c8a7c49100694536247848b0069452e3a184ff89fe216a8a4d1371135451e2ee85df0069451628285bd0b11450e2d787429077221441d5141912a21f289fc58d0aed44f63528744a2771c6409983428fef1bbc2a347878f0e1fda89cc7f3226f2224435513584aa0a8a899c251058e0a8a892c74b224a0a8a898c2e3051d44be1db828ea25b02f414a512b84aa0e0a894c5050e3216f409985468feb22143fa512784aa0f2c153874b224b1fd4442889ca247086435e821ca24303f408f511f80aa086435e90daa23b1c341b2872ca2370d5c0389119901e445e43d8790a22b10342285113808608e40e781faa223050407c81110386443e3d7910d911a1f3a0b2c5050b05058e0b2800b02c5442e06d81be8203040c08086f0a213000c002815ea20f0bac1c4510585d20d0a855c7172155440e23884fca20314a429886f0a1ff43fc7cc82371f5143fe11982351f6143f60208153011d439e301847521cd43ee2ed86050cf943e60e781f8a1e7015c87950f79f7611847e250f5847608e414750f1a1e23f242318fd4a1e7104c22750f188d6119c7e350ef88de11c425e50ed8e6a096c33e50e780aa439a875c055047a023a874c88d0ff5439e10e803308a543962e590e38dae140a870c05708ea023a86fc3fb080a3e7286ec47f0e4e1b5c32847db911a1f6a86dc23900aa073c10e50d98556015411d821e8003003c001800100e2110c3c58833911620ca86bc4ed011d435623f808ea1a70f5486550d18106159a0bdc17b02fa00d2867c5050e6616242488450a19b0e0c3c1d0b50e8913fe3c1889889f313e404384fea15b42b42c450cb8e6a432612d83a50719431e0998540a18b0bac18f50c3836e0abc0da45eb8bb217aa860c7bd110e1e9a85fc733091a161a85ec133036d42ee3588742a1731cbc34e873ea16f10b401a50b5913220564488814a1671acc128874510eb197c44c889110e9225644b8894a163161c377838ea15f161c856c50b0a1a00d2855c5db0d7a085c30650a98826115a325c7130ea51926324808d0c95) (ReplayFast.packedGroup 6 0x4a4410c82f505d200d412e81f6a52301d403e808904ae098c0fb82ef00694a3e0ea834304320acc0dd528d8ab6020c22c846708c63f147de928b8dae1402944c06900de09c416552879f7a118c7dc5283812601a4940c0c525061e923e4c7250ca11b2e07d8161024a1ef43e444dd88b2360c6c2850109f61a4c33e86cb0d6e114487b410b88b2360c6c2845d09ba11a42358fbb1f7e3f1402b9115081a113c30085190a5614dc2978f1f1f86134475086f12502042c0db5285a5061eea085c04500da01a4050810b019e00d404180e901ce0bb40e98f9d1cca3e2413680af0f361ef443c811f1dbd4a066c28d8308ba3eec2348fbf08b21034227852b08d63f1488a86010de214dc78f85190bfe180c02b804500da01bc14c92851ee6028408580350396097c94082bb0fd603a412487c1011e21e40aa8edea50b11747dd84691f7e1164206844f0a5e14dc0ad81b6a5072fbc056528188b211742358fbb1f8a44542fa8603040e3e3a93fc095015605843e28796a4fb22543a2527b8dda1b841a252798e8a42d41bf5277848207ea93ac24303f149ce3868340a4e31ef409250b1808a42c2937c5e9087149b604c80be98d3307c2c78c68a4d7035c06a8fa2a4d3025c062526781c6036474e44e7807200f401d8ee889c3138403484e6a4cb11a471a52639c4237042fb8e3c8c5f1e34415862ea4c31bbc2a0525f84aa0a9285dc46f217549760e681dea4b709f40fc52599a5a0c1c6d85257822249563d787baa4a71acc3a55251846245c2927c79d0f65493610b8348a497037c2758c4b015d49261af9242a48f0bc437851258d664492922c2f107a20e2232ec65d0705490e174831aa41f0e94907524185e6086a91fc2e906be0c6291ec257052548ee06d80b287570eac91652398ffa20341ac52378e2a1bc291ac6990bd548ce04c8034a4571afc1f043d387a648aa918c1f50bd948be8a49198a45b0bac1c550cd8d6a4332915c261074548a605e86a1244f095c16a8292a44b207c3d88110a447038c8b9d173037d488604680890add487e33d8292a43b080c80651e985d60c6a1d6c3ad23d1486e1fe875287c30f843a952198f5e1e2a90bc1f50d3617ca90ac0830add484e2469202a4230eec39f520f84b60e22906c48d0b36161a905c5a30e7d48260f4828ea27f123489f51ff8e1247fa1d1c3a321f1481e2088430a40b0f4c8e952038d4202f426152019052211a2bbc8950aee19643a151ff8c6647e6303860b0cc21af48a291f9043147f635e8606a15f074c0fb417782ee0e9c85751fb81d60afa8fcc1cf0bd947de206844ea3eb163c8a951f3847e08628f8c423104e01c28f7c699085e17aa8f6c6970bd547ae125864ca3d3096c1c751e787560e3a8f2c2bf0582097c10e51e390021e328e9c261071146fe3c6880105a146160fa8318a307226442d88c2a2b30b6c16c808ea27f16542c0513384921932896c4890aed0b8617082df011d449e3c6880105a543962da85050b01433e4268522a19b094443150bb881a114a461c487227d22ce45988c2911300dc44450ad8e66460a5fbc733215922363599126911711f4872488780ae433a442c5ad2175220e1e490cc86d31c641b4487b8e6a46fa43cc04b17ed21de34a91d285570154155487380764612438c6a92265219e350912c822300e408841e1807607820f1c03b03c5077e01d81de884b00f42124423807a108a213c03d084d02be01b80ae816300dc05840ab806e02aa056c037015902ce01b80b2824f012c093412580960492094c04b0251048e0258122822b00e408a40c38092030a063c049018d031602480c4819301240644207809a081a104c04d041108160268204822f00e408b4429807a10a20f2c03b03c9044e01c8112888b013c2224447809e111a221c04f0885112602784488efb21ec3be482d90f620b23f4c87b0fd11f7e43d87de8f3b21ec3ce47ff90f61ffa3d4c87b0f51212643d88488ef7221c3bd4835910e21c23f3c8870fcd1ef644387bc8f63221c3d84829910e20d2403c829100d1fc641487f090c7221443b4831910a220a413c8271061212e413884a9073209c41c482b90ce21ca411c8671045200643388008fd7219c3f547e190ce1f823bcc88d0ef12096446882a903b223440e47c7911a1f1a3bbc88b0eed1f8e44588628f2b222c412479391161f8a32fc8790cbd01c63ca80708f1b1e4c038478b8f1a01c23c0c78b00e1005e3c080168efb1df400b477f8efe005a3bdc77b002d1de63bc8016a18f015c86350c98e6a432288fc239223d448e02a9122a28b17648ac51218082448288ac0572229450e3589142a20f1ccc8a241658e66059287cc735220d439e11c90f8a1bb08fc87350b98496437210cc0550431086e02a821a843b015410e422180aa0882229c05708a5115e02b845688a3015c228444f80ae113a22ac05708a942a602b90a88ea71cc43a9464b8e62192a10fc055043d07e602181f88b0b1ccc2c245838e66160a1c8c7350721162639985888b031ccc2c045878e66161a2ccc599217107662ef81d8882f177420b40cf80a2033a306c5db0c1904d60298134817f00fc05f411f8082047a2f6c5d90bd917c62ec85f08c17176c30546098bb61822303c5db0c0d07de02181f683ff010c0ff41fb808607ea0fec04303f910ce02284328863)) (q (ReplayFast.packedGroup 6 0x44c08b800b01ee03e417e830501563c7c7b98fab0f3614dc39583770fba114c19c81e1033e17d47c7841d0a763a8231dc06900de1e743ef80b3083a0782318c06d00de08fc1258f8f1f5607341828117252a077a27bd0f71f8a119c7dc840d03b611640f244498baa15ba00ac1db08b200547e290f708ce3ee420681e5886a10c434c85ec802b005476f84491f72118c7de80eb1d42024c22d8fbb010a09b40be8fbf09ba01a422c81e5083a02bc3cd879f0f2e1f744008631002203dc4398f1f060a14dc7d5872b0ad507962248fb908c63ef40758ea101264a9c00a8edf08923ee42318fbd01d63a8422d8fbb010a09b40be8fbf09ba01bc22c81cd1f1e180c31d81e5060a3eac395856f09ee194231dc09300d24a8200ac4491f72118c7de80eb1d42024c1368069254202142248fb908c63ef40758ea1002a004407a826d09ba21cc17e811e802b024c22d8fbb04da01a403780ab0f361e7c3cb87dd100218c40f081e5039600540e682fd1f1e180c26e8459023e44840188f1f08a61464948463188b63eec034806300c201bc22c85e108361ddc0e581cd1f1e180c10d864d05321b04166444984da01a40378459089200340498ea101d63ef422e8fbb081a0cee21a84310bc212540f087dd0f3602ca19ac33b066a1bc2224c44902fa3efc26e8459086a10e420684e19f7611747de84f30c611126042826d02fa3efc034806f08b217842248495015e1e6c3d087dd109607840e68f8f0c7613cc7de845d021613847dd86c10c061f22224c459086210347dd844908ba3a840758fbc889311642f08431081a3eec2088409006600c404280a9058a05f47df84dd00d2360c6c280c101e64a5c78f92a7039a3e3c95485c909ee3f0c26992ab0ad6194428c85390bea1bc4224833d105208643d38299018d4aae2ac8723026a0cf437852a98ace15bc29c86330de20cf410e52a784da01a403792a2a54b1f843cf52a383c24a863ee929f8f3602aa94bc121058a02a406080f302fa3efc31d92718b9206ea31dc17d1f7e137422c86318e4a15ba2ffc0ab249e044a0bec4691f7a18ec0758ea10c6211a47de863b01de39940758ea1012603c47ce808502fa3c7c2328fb908be3eec206846d1f8a01b403484591b06361424a84ab0962113c22885190bea17fc301867d1f1e4a5c29d80af002249c43cd529784d209b47c485e903a207e231dc17d1e3e11947dc845f1f76103402b846d1f8a1374036806f08b242c411f824504963e3c7c48fab039a0ca422784510a3217d410487eb0f8204a2318c46d1f8a11947dc845f1f76103422c84330bd23e242f084691f7a01bc22886310bea180c07780f11f1e39947ce81cd053a18ea432c0f9022505f622f8fbb08ca3ee422c817d222918063d4886482fb11642348fbd08be3eec2328fb9081a11b47e2806f0bea17fc3018f8f02fa1b5c30084f301d603bc07884331d4239947ce85e10bd20a747c481cd0c7709b4103929703c1180622c845f1f7611947dc840d089e011402b84691f7a11b47e284dd1b06361485884fd048a092424a84b3095612c47c48f9d1cca19f40e6826d0a763a8405180cf04be04c401a453b80d201bc14e8093040e02bc5f787e482fb117c7dd846d1f8a18042ff845908d23ef42328fb9081a14ec3a986031f1e17d47e1804500ae1374034806f089e18ec07580ef01e23a841608e651f3a024c14e8a8b154e16b40618a9f037204c43d3817d006a1f9c0e582068c7742c431d85008a7714ec227529d8f764a663d781128c63114431884fc89bb13747df84651f72117c7dd840d08d23ef42368fc500da01a40378459086210d424a84b30bc217a422784511cca3e2428c85f50c063e3c0e692991dbe05340a98f1f1f560ca410487e50fd62fbc3e08127001602b294cc4dd1f7e117c7dd846d1f8a11642328fb9081a11443018f8f039a11a47de844f0a3212bc7e0806d0a264a641828fab029e4a6e78f80f702261eb43dc8878a53301b403781e3252a045a94bc7930fb14a563f087b4a5270ca40e68208a52301b403180610f721ddc09381cd064608747c7528f881a42ec3198434a503024c940528d97de1e9231ccedf00da01a424a84b31cca024c089924f0159137626e8459251a3ef49478fb908ce116c7e28fbb08aa4a4404186390baa140231cc4f10c721592948c08325214a3e26e928d1f7a020c22c928f2523175427d528fa51e00cc0a88f1f02aa3b7c07b81571f560224036842d25221e6c3d8811105fa0c140fd8f88a523055426e928d1f7a12cc732928f085a1254019845923ee3eec0a88f1f1dbe03dc0ab8fab011201b403480ad0166024c04a82691d423dcc0fc81a71f123f0c182852124ab044492a8124a51f116426e91f721ee4a347de81511e3e055476f80f702ae3eac036806900de10c424a84b31cca10d42f085e91f120c1408887b30f3a1f7c056800d03c54a3622c845d08c63eec8fb8fb889bb020c22c855b09ba13ec7de845d08c63eec7dc86b7881a10c226ed28d1f7214640a88f1f02aa3b7c07b81571f5601b4037845909ba3ef422e846b1f763f142069115086a180c2f085e91f1e3e2419481cd060a049c0f187e10f8113769468fb90ab6055c0a880830112116425584b10a021b5c87b85350a5e103488a843509ba1adc304928f03aa01d403e80890bda) (ReplayFast.packedGroup 6 0x1bbc8a74bf78cf609941338bf6a50f056c2be52858f521f2a941c5bb0ea5453e2c48493229d49c638a853ca4df136c30786c4a48f1cd4923523183ea44fe1d883188b6b16d489f42cd815648c4166526d81ba0b2c055923197de1fea909c7150c0d43de12281fe89ab11048a185af113a20fc26a4fc385d21bc21bfc25306fd3efe30782c50d8d3eee0e782189e3f1a9430f8f1f0e893ee637283189f6707d434d828e9f1f0bbc08d831a9f131b8c3964f73a2821d0a7afc69b24613c7e8a086c486674664101886f100e0cca76fca4914a2163c52d4ea181aa06fa084c135020f042408386f09ccb1af415d49758fee1e02263c6610cde130225fc4c70cce12fa3ebc0e30fae138a48fc2f704ca0e3a478c11106a2238640887b489c3116c205811309c2108a103c5f7040d236e07191a69117036c01b8141022e1ecc3ce9171000602b2414c14f047a0ce41bb47f78f72048a3e4c6690cf6130a3e1c315023d12b639584810c9e17cc39584ad0d22193a3cbc8390f851dde027804b1ebd1c8e35d87528c7f1e3440082cc8c6f23c447083c911b518c621188270f41140e07885028bd312d4281456181de140229dc1230022081229ac59b242513de330866f0985138641387b689bb184462e44b7811a021428044ad8e561942224c4610f1d0d1e1749272867f1c6409987f722bd0cee38b86bd042e18220bec4ad096e19f2085c3470dca0cfa013c14501ee147c093401588b200547ce802701e23ef422e84631f763ee42068431092a00547ce802701e23ef42318fb901da39940748ea10126042c9414027802a3e7422c80271f72119c2318fc51f7a1b6c28080271f72118c7de817d0baa3efa036c9530b5a25d2014c5d50a05009e00a8f9d09ba01140138fbd08ba11ac7dd8fc504924382013c045002a3e7426e8459004e092404780551f1e11640be8fbf00a63c7c26e80290ace15bc385872b1f560154029834b06520d1c48f402980a2014c9384027808a00547ce84dd08b243dc02b840d011e090401384b10bda10d2013c4590d6d00560368fbb08ba3ef400a8e6508b63ee425980ef005205f47df888b067601b47dd845d1f7a0054732845b1f7212cc0778029007e05f47df84dd08b210e421885670ad6009c3218560867701b47dd845d1f7a0054732845b1f7212cc077802902fa3efc26e84590676014c85884390c86112219dc45902fa3efc00a8e65005201b47dd845b1f7211747de84b306761374224433b8e46481c2a3406d80da116419d8fbd08c644547dc433b89ba05f47df845908920054732802902fa1c947df406d802a3994014803f02fa3efc26e845900da15ac947863f1f72438423180ef1f7901b600a8e6500da00a422c84dd02fa3efc01f852f0a6e113419d90e10c6e10d47dc84630baa3ef219dc0e7037501b6014803f02fa3efc26e84590ade159c319863f089a438421a80ef250d018e073926c805311647e290f708d6119c7de8fb909661ada00ac17d1f7e137422c8d831b0a02a400a8f890086018c76f833b1f8a43dc235846700ae3ef47dc840d08621254257844f0a6a14ac37881d300da3a8401480350142065a036c06901264a140be8fbf00da146429b88791e3d0cee00a8f89008605f47df84dd08b2091419d8fb924de083c013840d09c2023a19dc06302fa3efc392845b1f763b7c0be8fbf09ba11642b5856f0f920cea107c5e9086900a6014802301d6033c04791f7222a1af410785350c11106e07b8112867705f47df806d0a3214dc94d41e183a607ea031c1e1002a3e24054817d1f7e137422c8d831b0a018c7dc846708b6118c7e28fbb1f7a0cec080811f061e0c5c378819b0a56173c2b3433b8e4614d42b54063802a3e240be8fbf09ba11646c18d8500c63ecc18b811f006210d42f490f7020214d48fb406383c200547c480a909ba11641c980631f560c5408f819b006210d421885e9095e3f142358fbc80c707847b9809500d209c4055879f10021e6c40680151f121374036806f25120b4c14c806306b20d5c17e83232242047c78f802f06523e3c11c821880c71b0422c871b00c5078600a8f89058a137407f811f03060c5420340638c4e3f1412285e90ca5005619d8fb90a763b7c136806910520cec7dc84f704da005429d8edf0c6208fc7c781cd09ba018c030806f0f361e5c3ee887303c20bf420d811f01ea03fc3bb80951ee520a605580b3012a128c7b981851f810cee27b826d002a14ec76f8631047e3e3c0e6824b058a1374034806f067600c408f82fd03be1f743cd80ab012a3dcc0c18406867701a40378459067518c602084dd08b243840478fbb00aa116c7c78fb9039a18c229dc4f7002a09b40be8fbf09ba01b403484590a76003400881cd0bfe02ac7c7879b00aa08fc3d890b102223ee418287c91f561cac2b7453b89ee0054136817d1f7e137422c853b0c760c147d5824b0e5615bc3e48fb90c6242c23e4c17d1f7e118c28b8fbd0b9e3f0231dc06d00d201bc0ef87e10f6a1e7c31cc111001602aa318c06900de116402880271d4210d404985e1254514ee08784f7002a09b426e84590c6214ec7dd845d08b63ef47dc90b100a601440138f1f1d4210c407b86388bff01b4034800d002217fa29dc01509ee137402b826d0c6242c47dc8459011e007c0be8fbf00da01a4037863b0f66))) (q (q (ReplayFast.packedGroup 6 0x1e760c48d5a873f1e6c3d882df0d3e0f0c39f87370f3a063c6c08d0d01f20e7c6be8aff8602050c088439f9b021e7c411826907f60e7c1bd8d828f3b1e7416f8ccc8f3b1e7c41180a90f392bf609c8ac981ee048a3cec69f0cea0f0c149829524ee0bf416f82690e6e15161d08d8085bf176434f83c30e7e168c2ee84370cea4c9c2ed85df04d2317c91282df052a090493b8545030a0c5408d879d1bfe35946f98cd71bba00f423380db263e051c11b879b0f1e01340238db723ba0ab410d479d8d3e0f0c33a82df052a317c93b87370e7e09042a28315030a0bf42ed85d9244a177c1348ac905aa0ff41d0821b103e2084406879d15fe4c7c6b18d6715fa357a57fccd519b2334457ec147046e0c941a84ac9a64235ca2a2c6ed080a0c6a252c9bf0bb2176c6518c75179232a435184870af612742528544937f176c4df92eb08422f4455ec611179d26fe30f8613179a108461942df8bb6176434f83c318be489439f85a30bba10dc37687370312063c13e83ad05be2af2405c5d90bb62bec57f861715f90b7e376831f0bb2176c2ef8269080a0b5416f83fd043647044058ddd1bde358c6cf89bf1bbe0c1c1bd8ac89017050498a9311101636849868d5ca62336dc6af930d81f24c92405d25d0fb61f74405881f06a20e841928df0957b1bb418f85db0bb248942ee84370dc2177c6888d2d1a3e178c20282d505be0ff468c821b0682347498a8d13064a2af297fd30d1c3a118c71a51c1a62247046d852af860e4972912c6d90c91317e2ec869f07861cfc2d185dd086e168433a93270bb609a439b8293051e062405a818f2656317c8dac7690c9134260a481411a4d317e62f932925ea34248da8def1a5a090c9124d098cd604dc0a4813b0282349c684856f0aca4abc23e85330dbe2ffa8dad2ff236a346468f8d131a2a3234233804d01c20bf43c7881f074146d697f9225011a01dc0448243228e15bc6e48de11b6a03d48da8de8a44b17642ef81fb05fa4cb491280f901ee34c2996c053228e03d4912532b8cea4c9c37586ed0bb2176c2ef805521ea0874889914706360ce40865329a5fe176c2ef8dff1b9637746b28d1b1be608d40708243191a050407c846705fa04443d99171009a012c6db8d41262f0ce410e4c5fa5fe1bb42ec85df0696051c18d81fb23ae444c04680890446451c2b780f518be37fc6e58d1b1be636dc6fc91b581c2119c02691b498bf051c1a592ff26524cac180931318be3454026846d01c2449c36085e9262d4cae1d0881f101a1ec41ac81110e3a349a994c14725fe376c70e8d2d1b8e38f40708301022201342329218a64f010c01f8294a64b050498a9225a44a0e8298cc6750dda17642ef8293051e4aec98c5323a2e21c744078358a64337fc37685d90bbe0bf418c83a124b62084673879d263f036c98ec095015549de2ec85df24ed4c6e0aa856ea6330c6c0fd5317a5fe176c2ec864902964c4c02693171a4634b468a846b01ca1b0c89353178bb6176432483011bfe37cc38e851525d5317e6f48df90602349a26ec5d90bb6317c26e8c5896132c245825315a62a346c17f8d10a62b0c041828da0a62736dc1808d128bd3174c2f45311846208ac6cd530f807a00ec6d2530d88d6119c7095193839a464a985c49d11114c16982878aa613036c0718cdea60f1e3c3c5879b0c731ebc31c53058f5e045a981c4b9086d4c0662d8c590c2e315a606cc0d18214bfe01c803d1a3d2ffe5ff8d2aa5fb00e48ef52ed8dc21bac29e8d0d1b1a36246c892d125da365297dc31519194be6026804919e14bde04c80cea5971b0c96552f5a5ea376c1138dc6a5eb08d41158db2937701344dd8dc6a59b11cc96652f382ae11cc2b74bff8bb634b46918d151a261b0c69084cd0bee2ffa8f5c6db23d54bc607c91b0a5df0a746834c5d9c5e1b0c6eb4c5b8bb2176c62a8c5d0c3e316a78fc6811e3d4bb6266851b17b14bae2ec85db18764ba6616861118692e9e5d58ba90c262e9a8dbc125236e153a584c61116114b9e3098b02a5cb1e8c06152e381b60254970d1a101554af624d850f174932362ec85df257932166f5871d1c71320e6428c830c3e3232642c6130c2e321296fcd631aba0c1468552dd8bc6361a96dc13b02494b6641687bea5af013c0258d46981f03848934c0d8bb2176c607861318194b5637086eb0bb617742288542a5a717642ef824503f54b466c385151b214b3e2ec85dd08694b362ed85dd0a5e114a965c29d0c7d4b265f780aa895f12bc23b8432a58f0ca469952bb80824aea962c6e10dda176c2ef8343068a0fb410d52c39b6234b41828dee987f17642ed8c31187e184461c52c18bb2176c03c80770c9926fe6cf85e31bc126ee2ec85db136e26ec30889be8bd303bc2f452bf81de13ea95ec24303f538ee6be8d75060a3432713ce271c76147c6a952bb81fe026c8a352b98b562de288bd1170a9d4ade3308669057d4ad60eb82faa567444c17b92b18d3617aa957c1510a6e11cc2b549dd8e3a178c4ee52ad881a10d2955c82d10ad071e0e387cf25531ebc08852a786ae4a8e40691a6a53708f410e5121829a448217bc1cf03ed099617b8265071147ce30691f30c0d4a5e2f982450bd54a4634c842d0be5453e3508294837b014c02881bc97ef05fc8a78bf6a51312342ca858497ef05fc5fb8390a29f) (ReplayFast.packedGroup 6 0x2f435084c4930b176c4c29146875b05ac17583ac89e713cc86b53b58922124c0bd8035023606629d7c6f50df6310289cc20322724eba9d9c24b0ca54ec612b86950cf9224e855935d067516d628285b48fe31fc444953af8c2246629d3c39506fd1cde30f8736a67f050499f539382824e4a955c465255515460a28550a687116c9a1537f827a4dfa058c22501610c2e0a9830aa633198c98c532b8cc64caa887c141221d23c60a188f0882b015c20a4867877a219a9cbc46d272d46ce07d91b28b63025c2d8442788be109a95cd2b916f93a860a38ea089ab1ac426a44ad849612b2888c039222147be02191eea72b050c9ca513f86b644fa999c14326654ce606c9338a67b036499e533788ce4cda952c13f2549469606c91a4a55f0894957538b82764b8a97ec0e925f94a060699280840f08ac103528f88f64a3a9b4c70f274d4d062e49340a5ef092c9b4525d844a49722a2c6630a891f0e0a987c2868f0d7c1a351518d5a454292dc24124b549ae06c926aa4cf03949335229876e48a243cc13910f10aae11d82aaa5cb035c16892e50ff13eee11c8fbaa55b11bc956529181ce4bda8c0c479259d1c8e3878722a2f311c4863511f839e447a88ac46f2229439e02190e68f070f243c19178a15b21d48ad42ef85de4e2a0b8c0bd0bb2123485684c50cfa05c40ba842d230148f616b923c90cf07d4433929104ba096401a82ef02360c7a9d6c59d27094eae246859b0b09206e3b48c248703206c1c053a9a752309433f93ab07721cfc3b48c210d0a168c5d253aba752309452486870ed230829d4c68318421dbc3798c22a4630ba41ad9230a74f170439153a5890215ba9d1d199183d46261239188a74309040fb539f88fa15aa22ac47108a94e76046808704fa496c01580bea737012c09f878ea3c317ac0fc42a981d2033c15491e0818f003c063539984c60adc8f05397846e052c3c751efa3de439a886d10d221518ee8d0937a8bff17fc31d5395860a045a9c9c517221d4e463308671051d4e3e3858546a71b03ac06750d5849243529c5c2ed006913ee07584faa5574aac21150ed875a43b40b7c17302de451a89fc2e9227d4e262ee85db0dd61b8429e82c188e2114215cc2c10ce20ae2152c6a905494e1e319833aa70b1a5c39f51d385e2474a882c35b22094e0e12a8882959303dc564441b8272106a9c0cbef26ad4dfe1aa929d02454df6250937b8126034c0565379899a110a9bbc1cd04094dd601e846322e1006e011801b02aa11f40475373a34202b29b8c473011d4ce604b9338a6df00dc071934582764d129b6c04f22e54dae24a80aca5b302549ac4297860a0d62146c28d0cd20a5a94cc12710a71e5c22344278a2a102c01392d9084d15462a8929910a54aae955854ea6d3055c3958376a6cf11d42285365897a2ed29b1c47b08694d860fb92b103f54d7e0ab872b090215aa9aec475089d4d6e206846f0861180623c85668b6303642688573018a18042d8535981be12740565357812a02b2221c45d088546ce09d91b302494d56125808ea6a704f411b812306ae4a7640887c0959304e494e8ac8a6a3034c062534f8f5e4d363e781c88893013c224534b83a60bea184c3090de14d2622e84cd09c518e65f7863891c3238408b5347894602b29a2c04b22e54d0e027840b23e1438e23f85d321c52196125864e8617047c18586f0813f0504432409d813a027c33e534188fa05442998566a67f00e40e487cf0fa21ebc3c7800502254cf626880c4841f11ec107533b8542030a17bc23905ed4ce626780c48f2300e43c85337881617dc22251a581261274057402988fa00a2629c411086d2ed66298bb52349314e62991a4a66b03e4270c51709c14a9628f8124816302c4952925ca66703e41828110a66311d430190c6a65f20441a8532d8fd60822994c13b01f646cc0915325805a033a868c08721a14c8611281cd03c54c5612582430bd94c4607091728553028c15480cea21f07048878112a3ef11bc8fb530d8e52159286ac0f121a94bf6156821b0056033a975c03d08ca45c28cbc097018543d628f8d569a87178c60e4ca9a1ea0aac1a1821c98eb051c1a94c5f8142451a2a2c6750a8930a61af8c8c97a3014c02a927a979f383c66c8ddf1b72350c11b803701b6051c8cb4bcd80a60414410c169228d207e98a8d9f1bba0c1c68c479f81aa33fa2f4c4590bd24bfa2a2c29524ee0a4a252c6c31b190e7e68681451b210b7e3b2869f07861cfc33a85d90bba09a42d185a1086e0b7c1cf8d87094a063c1498ccd0166363436e84f8894b0b7c1e18d81073e1a7c39f85a10b3a168c68684a50a8a0bf418383011aea32346be44a58bb2177421b8d870b1619d42ed826902b606241498ccd058a48946cb80b31b1a1b7428189bf094a11f49688c2b0e6f185c61440b3893a037c059454585be34342ec869f07861cfc2d185dd086e361c33a85db1ab6065407c80b50a8a365c32486d7244a36341478d7908c64cac12280e51aee193c0268227090236440a292fc8a8b0f0c0ca80b505be34346ad80f90bb21a7c39f85a30bba10dc6c38d810dda09a439b8769074226fc40f882110161ec43ff831f0636044413e932b07f601ac0328d791aee360c14d82ca873f0b7c34f83c30e7e19d413487370f3e208c1cf879d052a0a4c93b82fd0a89)) (q (ReplayFast.packedGroup 6 0x1a3c937c6f5185d10bea5c86b90dee306c2cb899113260f24a5e913d113a20c4352825328fa1a1c37a888315ce30bc0ad819b03322f7c08d8579175a10bc05b926f216d197632e857ca9871bcc61254bd8de652e437b8c250ee630f2a5cd4bd0d7252e49c2876b0dee162c8a98bdaa98319bc26254bda97a1dac37b8c14a97f094c3438862a97b4eb4a5cc76b28a71bdc8c1c6f5183945ee8c1874a9143300ca5b85ad28a520663e081248d73206437983bb0df21ae240cc3930de60eec37b94b88d730ecc1db8a2685af095c35c82d7057519668bd88a110321e142d5874b0cb215f2a5dc3df057552e612987830d622f7a08ad219022952de35885ad0e9552d635885af0e952a363598a8ca9670f7c0db54b180fa04748ed54af810a020c1bb47898f1209da546c6b115190c5618a819ca7bb06d40db83df252143f6202828e885f123434c80bb27ba12f41b5842f21f94e0e3599382a95b05a406681b8a957059c09881b6a95302dc0b4819aa8e714248a694730069529e05b848f0985527634c914d293a00d2a52c16d0331528e0a68134a943165ca2f53dd9f1e1a6426184bd016e10b49ee8034a93f107c8b954758b2e05b42db9474a93b10b425e432f869e0cba91bc5db246d484e35e9212a92b008ca4a549b8f9a070aa4cc6ff158d4ef62cd93bca92f16740bb5161871a19c48b0549580ea047a905c69d2415524e04182e684c309841d754918d4a1ac45f8548f80a601440d951f9a8e2327a347c2d50d1d17ae2f5935b23f14eb61dd93aca8fb51f489e52378a0a48da9e4c2530f054f0626f8b64838b0ecc18d41c3838601940e2484fa782213a347c2571f650ebe1d793c88af3121434744ff8af213fc8e7548d8d4a473aa45c2c71bb552261e5913ca90f0f2c359825524f152161ed913aa9070f0439f548185d20d6c1a0426384c60b0aa3fc5af224951f644c8815274d1ad624486b4a8f7466c09450cfa19e226aa3cc211068151de37782f509221622a3ac19b252206e2a39d3d5085a105a0bac1750926162285ec5bd02da42f2a38c6ff15f151be35585fca78f0e9c9e3546d876e0b54203546ba242065286bc59b21ad51a612b82d51cc94f3e3408862a79707dc9e593cea5fb08ec97e546784760b9aa32c5d921ce0c62a31cbc117ea137c64b4ad995b22b4aa30c7190a0a04cc2de854085eb0bcc17a545f82da059256ccaf309be2b62a2ec7110de105962de8164a3a74fc48e9545b8b02062c2c445bb8a0a16ec2c454598086010418f52838e224a0a8a5d14b1185515e2108af0a25b16b48965165875e4592a2ac43b21551d163598744a8a713fc8965451837606dc05080ce815f024c06980aea7631ae49d8544f88f215ba283c5410a7e141c22851618e2217048b0544d82da4eaaa25c1b30ea206d292bc0f70272495aa24d3d523e50f961d783e4a88f4fd4262435d85d204741ae831a8d771aec303443988f210e21f0c7110d7e17041f053f1808a010c2f951d3a3a64fc2a19c3eb287d0fc61f881330b8206eaa0dc5970b6e160c37186ef28660fb40de941b06815116356848910c5510e0dc912100c60652a20c7b1108d50fe0b583aaa7e7130c9f984c4a87b19cc378543b8b3e0ef49de42ef85de1bc2a1cc101023d422e361908aa86f1c341af872ca86b178c2125433807e01040cb51e785d6479aa18c46b0f1d50be30784190bd550b6372872c8d6b1ad4431542b80aa015c3065429840a1fa43df5427811a086aa12c20310e1312e62584e2a847073c10d519fa33e07029b9c09501b64dca92bd2570245508607c8110838f05040e345ef8d3217ba8e6c03100664732a0fc49309220bbc01a941d83d20c62a0dc211277550661f6924ca82f032c07947c9817a1f2444b541582da16dc2c154138a0a1bc20acc55b02b150462dc90bc85eb0bd401a540f8e2e182a944c6a72511503621a84bea817085c1a0540981c646caa03c0e326514a2626f86c48af716dc0b6928887030e042bd540580c6065aa01c54d18c11dfe3f0877ea803183c7af53ff8d761c3c30453fd81fe047a9fdc479086115ee2c6857aa7f302d40cd53f7877a04749f553f58cce19ec14a464b808600fc14643ef8d7e0fbc325449989321b229f8c5f327e217b29eec2ef27b94fce2768434a7e311ec21853ef81da02fa347c68f10c54fb60f48294a7d7167c05e819ca2d31a9c8b453e9997e32ac3098cb4a7cf187c65c53e590621b222bdc4870af54f8e330866f09794f8623c8434a7bf1aa436353dd83da0c628edc19d01da476a85bc6990bd642dc2f651d383da00d21f2c3e523a54f6e9e193cb0861103e2078430a7b317b42f8846f081a1a6421853d782aa047a9eac057089a00d29e9c23d04354f463088cbc9d6b3ad426990429ccb085c732524d8e2e493287bc617194d076635e821303b243dc3044c7fa3e619bc20b4c6580a601440dd4c0798fe301c2d48c64a79f19442f65297a52e19442f553cba786023423d93caa79b451410d53cb83ee17b29e4c16b07194f1e0b5838aa78b12fc2618045229942de0f690b6a78717cc94b81f6a78321b42fe489184c20fa41c84805a39e16ac44842a384aa080c19682a30fea2012904c25924114efe30786c6a77b02f40cd53bb8b6e4ee62cb93b7a76e05ec2c185850a1a124c01a53b78a1612442c050d7891a) (ReplayFast.packedGroup 6 0x11fc5f94b1196222c043098b069937036c64ac141037d321e23e918c98db45dc8a4946e989f1bdc12742158066085422846478dee25da00cc16b00310f9e34d86330bd900661f382f10266224403d8019019e06ca322c6450c8e023a61dc07500f2159a26ac48509a9308e03a80790ad52efe02980570a8d2e1e0b69106967f13449404af580ae4dc2551d4af080d29662dd866f2505247e8328f050a2a41c2063c0710f1e20e43d380c70889197632e824e910f0e6412983cb0d6649e23f9c6e30dde0f6ca6b465d98761bf43b58cbe8cb7167c12746598b56196432e83831132196c3a5460d910e48dc883849328ed16268ad91490bf50f5e238845285df1ccc339849305dd0ee6399943d0b11093e1eb824f18da0ee49d68c8687731c0461142618a1614343339104849f538c64d8c950fe63274611824f0f0a09845df94ef11850986130839329c6482c64d426184c22e1c1dc825504a6247c55143b984c22e1c3f98c9d0d4a308c1dc8c4f0f062cfc38c813329d22bd21dcd4e31936183452c83b90fe632742d5824f0f0a308c4618bbf0b46541a306d4e31936183464ac769192918361308b8704a6538c64d83bb1ff2121c3064ff98fe6327435291cf113a538c64d8805279e162c9c28c869fdf0b1c8b44fdb816e1312647c0ef21c52fce2ed85d90c9d270e05c828c8cbf0f2489e424f87ae0eec127860da4162efa127c24f0c1a32543ab8c9d0d4a1a144e1865e849f0eec1308b87049e09541298aa314b20b5434f828f18461c0464381f515eb1c1457a49c3890a2fca48fd22914b118363b483d68c131834304841326b91fce3ab83d7a9c6326a130c9c31382432452c826102d60e9c8b3891f0ad22a8c59f87f3193a0f5c3ab838b19360bac7f78af5081a0e6c90e47f382d60e9c3f982eb07aa0e2a3f9c16b074e15a459f8af522ce2a8c7fc8c8f040609843f98803065a0f541a58af502d60e9c8b38aa30ad22cfc6478203123e088413090c9201a0bfc7ed93c3a742101a3f9c16b074e459c5518569167e3fe46478203123e088413090c914b21fcc43883d5192a40343b4839b193547ce12281f89ff30f548f9874102d60e9c2b4891f22ce270c4e0838b071a1b9417c82eb0ce2099c57a8fef2892326c6278bf30b5e3fe4a4b85c2a3e705ac1d3856922ce43244e189c107aa0e2c175840d923e0e2c1c686e505f219a43388267278647cc2068034a43b323c110921c885b10b42624fef990e099413090c914b22bd40fe839b03ba3fba7fcc2fd04c2432452c8c8703fa3fe2a85c1dd1b4509861308af5078a50fa130c2610dfe326a130c757193a098455183cd22de2cfa130c3c504c143261ea90c8aa13026c01a54138e66504aa83d3850e02321a41ed46f107a1362a71c6fd1845474e021804106394416249848d23a5418e17494e29e070f7488247b19e06145c831477b8f621dec02e8110aa0b08b416587fd0fba1e3c00381dea32701348c954478d42511aa81c26d059548f634a923ca9ff53fc25e55018d2613c42468595097953fe0c984c0a8c319ec25e4b7f8dee309a443d461225211cc443485990b22db259ccb7f085e2ce289ac20122694cbe5b4842f16452d9e99787c096432d9c2178b2090b310bc5a8457790b215daa7ecb55085e2e4a892c3cb2249433616e94fa8d171a2c8664351828e0d42892c25522492a4e35286b3152553ee1ef8406a9f3062425e54f794ee0f2454054f584aa1ad2a79c58f0b222eaaa78c1a30329213e4278526a9df16b45f954ed84a20a9616382a4a9d716fc91554e987b64412a73c04f009a51ba89ac2c522690d469518350a9cb14cc2b254e386b65212a70c80f06a12e462448b90951f1a9c3548a8e986730ac61d861318654ba639b92e8a9bf0ecc20354dd8c2e184465754db88e6114a420c70b0e59201e4038840a6ab08dc8b94b8388fe4d525b6cb8316d92e46358880496db2db45c854d9846e051c8b94b6d8dfa2db2a6bc12b06c60d0a5c1c76b17051c1e3838752a32708948c9453b8f7a1f9c29d54d58126030a8cdc1c123362bf2a69c479008a014407491889ff307747fc4115828a03e408a54d1a3524c7aa67c0f70f2153362438862a8cb1bb4a32543588ce50d2347c3b10d1d50562cb9414a46f1ccc91b546987b251a29e3c3d5278d4ebe38093ae92eb01344ba54cb8c2632b2a64d45101d206ea387c81723951aee38786baa98f0e5453554b9811652e2a62c5bf0b4948360b6920c8d3b1a74a4154bd8d2e4fc290ac087242952e604184fca8fb0f1c538438184a60e02365c0970d954da61f19368a85f05b40da525581ee49528b4c68522d1500620684328cbb205442d865ca4df52ac9ea4fbf8d0a290a2bcc6b10af13c7e07087d505a51ae637f8c24885f52e421786f7298510be35c842f0dee0f24a5e913d113a1a94a5c86f3149e52fc2448bde8d7310bc37b83c9297a44f444e88310d4a52e435c86f30df23efc34284871e3d46de09f91b69f7f1bcc37b94b91f7e264c4c88ae710ce2eb278fc863049e3efc78f8ae68eff00ec3bf93209f7f1bcca5c86f724dd12a6362942f095110be379842e9e3f3d7c7df8fb2885f52e435c86f7079252f489e889d10621a9460d842f149e1be4573947d02b64ef45d68bdf0d0a137c78f86c5280230baa3ed4b915ce293c35c9383152e)))) (q (q (q (ReplayFast.packedGroup 6 0x3a8404b87cd0f461ee406292db08824d9c6de49e98c3a176c2ef83d10532088465e86ff160e27a42ed83d1165e1bdc65d8771192527a62ed89fd1426371c6dc83fd25d527962ec85db194e1c0c583461d8c3a1d943b795450dfa30fa312d2a306b118762ed85df07a20a641108a130bb2532c87b8769156636d46dc823707fa0fdc6d98d771b6e03840a386250c3a282c6588a0f198618545ca461d8c2618744f289e9172a32ca312d0f70bb2176c4fb89fb194e32ec65e8625172b0e648934ab385320f442ed95430dee30c2509c3d12a6a0fecaa68b9515660f1c5098db89567438c33584050cea0f44a9a83fb057617642ed8ab3155e2aac3b78613156d2e5687186ed080219d41fd83890bb2176c5c78b6d0c2618445cc876f1729284eaa686ed080219d41fd83890cd610141e895350576176caa4954b1be25524aa682030bb619ac202867507a254d41fd82bb0dda10041c4954721c633e4a658cb70eca0dbc509839729c533e61fd85db0cd6101433a83d12a6a0aec376840107125524aa6954b1b9a0a7467c82032a8e198c3b48cbd073229949488292aa9b438c1e885d90bb62d345a986130c222d6c3b78b56aa970f1caa35549a1c619ac202867507a254d41fd82bb0bb2176c5598aaf15561dbc3099542aa8f2db41018a84a1c71bb4200867507f60e24335840507a254d415d90e31b8e37fc6ed8e0f05362a1453d88ef06f60cac6b98bcd1aad311637b8c44aa8b284c6604ab38bb2176c5578ab30c222aaaaa1ccbb16b6080c55b55418cd619d41ff83f3057554f6a9e8e1eaa7f54ec6c454cba1ee17642ed865d299632da932d26508da11ac7165265a4ca38f2257c5d90bba12baa9ece350bee36faa9dcd770bee365aa9cc46708da3852a9bcda5264236eaa9ac5db0bbe4a6aa99c5db0bba1142a98ce110bc6369a7fcccdb19c214546634c318bb2176c7fc8c30aa5f05bc448552d925a27f410188f2942717642ed8a12a5a34b44686552b94d6365aa68d4d11ba9438e39390e2995b19d43768caca8fb51f45654b2f9872080c59751eb8bb2176c23f91eaa1c7176c2ec90e30c9154a6240952784922fca9b8c5d90bbe4dc2a92cda9199e12746d2552399b6128470955219af209ac6c051adaa4246b2898c6750cc644c2a90c39b07322b2a876c66b0cc61c9c36f49198cd619cc3768663159624648768a28aa3f335c6f9849d1bed4bbe2ec85dd259e10dc2cf92eea1d343a464f551d91de23cc0b7551b999a35e41368d7491ab2354468816eaa3307e41888292aa2f0a746bb55159aea35f417f8d80aa1f08ec8ab53d18cc619d414793d11bb554366e48d9f04da3352a70c22f04663672a3bc3db080d4f4637683191bde36c46ff82ff04d628a2922c6e10dae1cb21e8c3d10ede491298cc20d049912ce2598432a5bb176c2ee853708a549161e890e38ee62dfa7fccc390c26310a656c16f071d2f4637086ed0bb6177c1a182ab24f529ae96e8d7487a317642ed8cad2a1a0f4487b876514274f4465943d1942617642ef8ff905fa438c6f783d105be07f46d882ff077637fa1e8ca1321c637bc7fc82fd2a1a1b8437685d907a20d048898db12a260bfc1db8dfe87a354341e88b9b07ee54345088a1321c637bc7fc82fd17a21b8437685d90bbe17746ff830105fe0e546968db114d6444c2a28345016a51da871c5db0bb21924a8687650ee2327a7fcca130dc21bb47fc9245263209241fe84030682438ca32531994262f44975c6ed23a619d42ec86630bbe0ecc18c8f8f23e6451c05a8292a48b176c2ec86492a1a1d945894ff99ff20eec7fc950d07662c4a7fcca132a1a1b8437685db0bbe4bac589831b063253840f7950f2a1a19d49228b9b142237fc5098bd10dc21bb433185db0bbe376c14993191ae60dec70783d904362ae41a28ff901fa02648a354e194261bb418c950d195a1b842ec85df14d651940fc834104820f646ed82c715714bae5098def06461bb42ec85df0bba0b7c3b2876b15f20c6c18c946503f2371c04682230482013421a931b1bb6365c70e8e3d01c2051c97594e09427543465685d90bb60d941ad8c8d0c9243dc6d88a1316260b7c51484011bfe09ac2028dda942710042ed85d906ca192465690f706b632346d8950d0cea198c9228dff24b2284ca89873f07f610140c28e0f1bb635cc135837b147d544e65981dd14d5284e6ff86750cc60b7c147829514262e6c1fc92bb1c1e0dec6b954e38bb2176ca715511860a23c20e2c6ed0389543e16a821b07fa0d02a86c6fb0bb254343b88c8aaa1b1bec2ec86f31961541e01d822f22e543a68748c709fb719cc3318fdaa87b177c2ee943ca9df0c146d654e3960218445834c01876207e2353c6a30d4e3002a6bce1f1c22127466e54d19a2a14546e754af810e0214326547781fa00d29b3c5db0bba4d9a87bc5db21ed51be71a8e4709a2341aa1ec17b22e943de87b861f0c2232ea87bc5d90bb643dc65853ad81fa477213dc5d90bbe09ec9b8c24103f1317662e8e42894b365c2528d78a6bb36bc2f18e16a5df19cc2ec86630bba11dc91bc4c3086d48766c38cdb1ad2036c0a094d0a31b0a4c882cf8f016a451a871c2d522ad40366d38e290bc6384262fc10518bd32b62ec8cad0dea19743b286fb19813fe69778dc69e0b485465fc47d0a012dfe5bf824e993b) (ReplayFast.packedGroup 6 0x177c10e808d0bba114453d807f019a00d411185d903fa21bc6cf83831b3a369c6ba8327069a013c23080e11a6e45cc07e80391a2128a61e2840690df176443483512a2603141e2838914f617742ef85db07a20e8c1bc89e90c2a087403f866b0cea27dc15f80cd006a0a640fe82bd1426059c4378a2911ab1bec645486f8bb6177c10e822313ee0ccc9618ddb031a299230ac389018a0f14335867515da0aea1c4c5df0746176443481fd057a03141e885db044221bc6cd838906f20f1c30a947c90df177c1d185d910d207f415e80c514260c946cf8a710bb60f44a9682bd018a0f1433a86ed2a96080c1c889f902dd0e261c485db0bbe0f4411083a30bb221a40fe82bd018a366c1d3947d1556077451f43898bb6177c1e8822110d20e8c1a882bd018a0f1433a86ed071227a4aa38db690d303141e286ed241e2354437886915092bb62018db690df176406282bd078a1bb490788d515560d441e3886e95572e3c1e38aaa91ab03141e283a307a2235256ec3a3057a031450985db160e2b745868def1c520c9c2208d5702622bb2586c3a30bb2176c58894e30ede2c3246ac8d50cea198c16a912e94e318545384a7b8cd619d402880550585235633586750bb6436c93b82ba874729ec1a880c5078a19d42ec83a311aa21a61a882bd018a17641e3886894f703141e28a1307a219ac33a86ed0bb629ec15d90db07660c62532c3831ae629946734ac184da49b253dc0c5078a284c16a840314f52abe1958d3e854f28fc2ec8b8f1426177c0fe82a7159529ee33586750dda519418c937105750d4616f82bd018a284c2ec85db06a21da43b283b50c92532ca32892b9bde0c946e343839b3e36c419283331b350d462ef82df0bb207f415e80c514260f442ed87690eca1924a658def064a371c4fb83bb27a10af650983d10dda0af41a882df14664dc42018383063224ac58c839515810d461e885d906a22d32495c3d10bb22d3450986ed063224aa15ec3d10bb22d3415e83518df62d7215ec351018a0f1450983d10cd619d42ed82df0ed21d945198b572996376c1638a7b0576436c6d882bd27a10d461e885d90bb60d445ae87690eca1922496c5d90bb61dc43b9864886a30f442ec86fb169903161e880c506a21dc45a1435187a2176406285db16b60d443248773168524ae8e18ac086a30f442ed80c516a617645a68613155e2d74495892d1426383c6f783f707fa37fc6ed8d97046603846568b19072e0d42557c0c507a21dac5a142bd87a217645a682df076a28cc0ee8ac0818b0af420180c493ef176c2ef823b04390fa64fb805507d1187630e8d7c87d319ac33a83e9231e27de376952e818b031450983d10bb6177c2ee83df13ee377c6e68aaf043a436ca70808d1b46114401d8e031b06013c230814726212ace02085df0bba028407f8034955f19ac33a82bb0666383a532c26d012a49b2514c7710ee6532a062c2bd076e28a406285d9057a0ecc538861507ee368a514c5d9057a177c4fec3b303f91e1e0d5810c8c2b2aac0ee8a1c8667176c2ef823f04390af60628333057a37c45098ddd0f0e1bb430a8d4113fa474c18d80fd0356451c6c08cf70122051c06a8a0fa33e030a4fec9fd07be29c2489c6ed0bb2177c8e983190636496c9d6461593fa284c6ee83d10dda17642ed85df00960ca409e8db7043a088415a90d921b6088c11f8cf71b960c646ff80d712262c04a718615237d27f61e885db0bbe27f46db83df044127f65098ddd069a0ca46a081a1035635946c08cf701aa23ce8cf91968f0f014c02a8786857b0af406283d10cea198c2ed88f3141627f416a828f21b627da4fec6750dda2ae4538839713fa2a12505c6750dda27a490289fdaa3a0e3a4f4d1ad1736531c58948f3942617642ed85df05be1da40fe87650c92532c70783fd27a10af60628a130dda0c6415e8a130dda0c64479937113d2284c37691d3195a53ec54249fb9a72355c2fb8d4693d323cc50986ed06324dc41e885db21b627dc50e839913d127de3358675297527a6a7d8ab915321bdc3b28ab691e7284c33a866311e6246414949e59abe34c41948d6292331bb48e9910491e70b7c2ec82d511ab2aac437c6fb15710af61e885db21b619ac33a85d90bbe01dc02888f303f20b5415e461da58e35da199c5db066632f40628aaf0c3a0f7c6f8461d8bb61bb49028b6d13f227f450986750cc60e641cb8a65160e0b548c643338bb61d9465d86f718710a9e0ee8d9e818b03142ed85df07a20a6411085d9054e0ccc1018db907fa0fdc30e8869971e1bec5cd461d9b6e36cc33a86ed071e21a430e8cd104e2235230ecdb7142636d437685d90bbe18740c0831b03fa28a41358d9a90d31bb433a838f142636d43318269264e0a4c30e86ed0cea0e3c5098919030247a230ec18126250cce06285db13fa27e45b683330c391e1e6a083291b6d18762ed85d9194e19d437685df0746483c5838a6503fa542a1c1c6750dda0ff4201838886670fdc65642a78bb6177c1e882990442176416f87690eca532c3248dc71c1e080c1fe8a65291632da062ca130dda17642ed861d018a27a416f87690eca29944f28cb70c920ed418c82c726e2376a062c61d04aa176c2ef83d10532088450986af04060ccc8cc8dc71b6a36e4434886f07fa20543c38db31aee0e0c15380e101f6)) (q (ReplayFast.packedGroup 6 0x24c055826926e2284c6d24787969a1e1c0138acb1b4a361c0a08639142709cc5ab478785fa32346d2830716ad092e6c38d690496336c0138bef02824c7c51483d1100237ca125cd6901f229941e780270f5e361c0a0811105fa32346d2824b0f0e08b41188dcf23d63872125c3cf04962c4470e879594262cba125c0ef007e3854a9c879508be38740a78e1104964382532c04d14ca54d46dd4a2981f2009c3d7811105fa0c1c6468da48f0f35a407c80270f5e361c0a0811105fa32346d283071be61e1c400c3ff1b9d1e1e01c8d8702824c421e7c10f00721bac37685df0bba384c51488011b76013457683cf1b9e089c6c38141150a3804586829d19f601445ca8b9b007e02643c3803497372e544008dbb079e373c113804d145200e466d83d124392e561e78dcf100236ec01c804d15da089c6c381411c2628a45428e01161a0a740d28cfa961b384c5868a29237d2a16113804d05362c348df43d18bb2177c134826d24ea36921e7cd87150a33ec1e88cdb0126009c4008dbb15da01345148bef007205041e78da5044a45ca1e8c3ff0bbe176492d8da5100236ec01387db0f5e37cc18392af04d22e5404d83d0972b19cc33193ef097a06241e8cd691b0e03e41e84a85804e2bb43d78051159636946c38141150a00fc04c914701ea2d746f98b8f860e04425aec6730cc60a040c984bd00c52a164008dbb004e1f6c5768acb1b4a336c5428b5787fe37ca5a9d523160f062c70b4acb80a2091c0138bef0bb2177c0218c8d03f2496c17e826919b618e498e81391ad2317c6a24a8584e64aba400ca291c2608f48ab880101ca03646e782ad19f528a622c8b0690032004a9a83391a8a04e45328323007245c43df8afc900308f48ab82990bb2177c51487c10f7e20043d48a851b9e0ab467d94d50192336c267925b1c2236949b382311c392a1611e9157053254d42ec85db0bbe08b411a8da51c3a30a40fc864904d21b0416740278f76009c514ca852a69009e01c8dbb009a2b2c6a2813914522cbc3c5802715db105470940279596351407b8aed004d2d3606d8d8695db1eec23e84711c2a4a94708441581c6361a013cdbb1596351409c8a29007201343dd8b2f0f161b8437686e70bb62d3470a92d5082a38445768026969b36ec5658d45027228a401c804d0f762cbc3c58157169a14645558e1b0b92159a5a6c0f70272049c576c32b1c020fe45768dce965f176c2ee8459160e1e545888e1d08c22c662288e109623092c3958c9c8f2b116437086ed0dce176c70a845f25aa1e52583c5d90bb62c1c7094add81a65352565cadd1c022b2c1fc8dce95972bb46dd8227009a00e45888b1915961e2a58cca130e4e3872588cdbb009a00e42ec85db15961e2c22c8a1310ca3872583c46925fe3854395886495bb36ec56e8dbb0ff610146e78227160e384c07282d1161b17642ed86c10d8638743938648960f36ec2028dcf044e013401c85db217238745098acb0f162bb60708d8695bb0a6c2028dce959705046c34a29844e08ac6e78a291c392aae28c85db0bba14742908e1529b63842542c33906462bf46a24a71809a08ac3c54a65809a012c6dd83391a8928a62ec85db0e4e4892509c4592a721184437d2dd1c2121a6376827b063649da3f3c0f723bd1f5638d87bd8bb2176c912443d88b2549c97f41af8bee38720d0ccfb035e06846dd41af81b6176c2ef822105860a643fc87a329a9068667d8093009206843de814701b600dc2ed85dd04521e3c22c87d50f9a1e8c9a8933b0f56380470d8451035e38446a2843d25b51f560a3910a887f092436c864c87a3050408843cfa6e209a405542c38bb6177c10e822121b627dc1118299079d068667d80d3012602a402485db0bbe00441618615034206a46a28e1b1b0e03dc09d8d1f0f561e9c3d28bef0fce10fc6dd822105320f423d5c0930bb6177499e93511c26134c1608e10887f00dc21f8de103064bec6f98da504e602aa21fc7bd0dc21bb437385db04520ca4104878f0252116428c843f0f2b1054708461581ea35a407c80fb1a3e351402083e980a64772102c229065208121e8ccfb01a653543d588010bb6177c10e90db13ee088c1e7cda52a06373a161c66b0cea0f3c16189f7057d0f3e67d8e01074603d42ed85df044236ec1e78d4501f60cac6b488dd11b220821e7ccfb1c02024c06983cf0f461f3407a80a900a60f446b491dd01f2010468f43d180a6361c1e880411936347a1e8c0f510410e8e2ed85df05320a841d143cf8bb6177c061933b05320e8e1108dba87131f5416543839bde36c417f8dfe86a303540708cf2869b0d94a9a42bd8c26184432e42a79a7603f468a40c58bb2176c2ef83d1018a0af41d1886903fa0e2414c8383079e1e543e6886f06a2185410e89f700fe0fa45658b8f147e0a9c1a681dd1b3a35d4505c0e1037d0d461c4829910d20e8c1a88393141521be1c1838910d20e8c15e80c5078a284c33586750dda0804195832505860a9c69f819f07210e0e1c4886907460d4415e80c5078a284c335867506f227a41c18201064a0aec2018ddc870721a41d1835106f227a406283c5071229ec1e8866b0cea176c2ef85dd0c2a087419989f7011a01fc15f80cd006a114456e83a306a221a41bc8a13018a0af44f483d10c2a27dc33583890cea0f1415f8a290bb6) (ReplayFast.packedGroup 6 0x9c68f80410bbe1774a1e817b058735a43ea8d868343026c0138d1f008219cc37586750cc6068402980fd034606b48a380a7016e063c0c68e170b0e0b0a0d0c0271a3e176c2ef85dd1a8a0e8c6b481a1011602240a9815508a637849628e151c22087428f8dbb06522cc21d1c09b004e347c02086e10dda03fc54281690352451c67d8e0100aa475453d8dbb07460cac46e42c38e7e2ed20d0c15b168e026c0138d1f0ce619d437686631b0e1f5470b81a1031a37cc1c7873f058611549b2480180a248ca22ad329064604ec0138d1f0bb6115470881c123661f4428f880d1c2a2c3438d83d11bc24beca9a872b261e47042248e1c87a30c8c09d85db065228a46dd835921b60bfc6d242c3804e347c02085db01c6038406a8e131b9e33ec22a80510362384486a8e0125fa38741bd8dbb0bee2db20d0cd870faa056c04d8cdb0336036c5a6932901b60c8c1e88de1065206846dd87fd05850f461e8880083430c8c19381a1036238025a6d38b19b51f5609d87d4968f009c68f857102da35a48ba80fb0322063c6f98d8719b6036c143927e965f1b742814b19853e4b92588c47d26352c360aa847d0ad92c1e2ec85db19051fa607e9146840b04f4194820506ae1fa44074aed835a150a528c5d90bb61c6c38e8e1d12331b5c324409b9c36026c70b8aed1ad215cc33986eb0b02176433185df12320b7ca4181fd14a2369248cc6730cc6026c48c84c51c2e1bac2c08bb494a3319c57781dd14a1246670d809b1c2e2bb46b485730ce61bac2c080271a3e19d43768663031a37cc1c7873f135a2df4637839706f60e645778e0114a20fec48c4aed804e347c576818119b52bb60138d1f150a33ec70d8d870f561e8ca4d409b804e347c04d8e15030a06440c78d691be6361c66d81490f0d2a160288ab290df146428d83d79c220dc62ed85dd07ad026e04d80271a3e1b84375847d02aa159c5df8d87004e347c0c78cdb02aa11f42b38519030a35a42b780410dda036c8d98d4501fa44848ee8191190e37cc1b88de10632051c12092e304e2373a04dcd871c26009c68f80e3013635a443781471bc24bec6d28191031e070c6f98cdb0f9e09cc5f7931c90df026c6b487d5804e347c0c8818f1be6336c3c3d2e3050f09a413982711b4a4dc46e741278a9e1bdc2a9409b804e061468f40278136009c6f0810f046608bc6e788691b49026e3c380271bc2050c04d8d4501ee1f5466d828702222bb40934287804e37842ec85df05fa0c141808da51be60a1c0fe47d58136351407b87871c26009c6f08143021e19ac2ec86630bbe037c093811105fa0c146d2886922264b4c0fe8dcf1b7649ec70e86df05be0ca43618b470df62d52093c0f70096384c0138de1028600e42ed85dd0f5a1ecc3dc917108b24bfc22e8e1108a61464093832306520ccc6dd409b8f0e384c0138de1028600e402987d510de1ecc20a8a8519f601243c58bef0fb6026c6d28305266604446b480f50022077c5658cdb26f609cca918b071be52b2e2ef85dd007e542204dc7871c26105401c87d5004e37840a18a8519f601243c58bef10de1ecc029810f0dda177c2ee804315960bf418d811101ea03e401a8d690136336c5a9937a9597009c08788691b9e01246f08143007217642ef911325a607f46dd8e1d04d24b2a542c7871c26105443787b30faa014c0138de1028600e42ec85df150a373c5658da50086317c6b480f902220bf4180911325a607f46f98dbb1c3a09a41438a7119b62fbc5324acb90de1ecc5428dcf0f0e384c20a87d500a6009c6f0814300720c1499981111ad200140088c5f0f1600fc3ed8cdb04da077a542c0271bc2043c4348da52666067c6b4486f8f0e2bb44374a138476282e156915690df1e1c70987d5004e37840a180390dc219ac3319171009e01340248e111b7633ec437808d08e611d48ab8e151c3a1cb4156871d1b9e1b7c361865c90df00e43c38e130faa009c6f0814322e2013ca998e108fab1164234845d10de38523c3cd870f0e35a407c80271bc21f5417e810f0dda0c740a181110f5e1f3c4348a0a8fab1e1c6b480f9004e37840a18a1302221ebc3e78d870faa282e5058dce8fab009c08788690f0e35a407c8de10286284c08887b510221ecc3ef8a290bb623c41ac83230faa27dc70e95370dba187c9734a65812a03740554a138f0e35a40138de11452050c08780390bb2176c2ef85dd060a0c046d28df310d207ec96981fd050e373c0468e1d04d2336c06e931d14261e6a3c3cd87004e37840a1810f0f0e038406d80d51b9e336c67d8869007e061c02881a718be207c70d8d45155649523c3c0271bc2050c3c381be945317642ed8223046e08cc70e8dcf0db611fc3264787804e37843e887951b4a28a417e87869453009c6f0810f10d2373c1198143007217642ed85df0bba4b4c0fd8e1d011a284e2248b188f0f009c6f0810f0f2a36944348dcf04661f4440687cf0f5e050c3c381168f2b1f4440687cf0f5e050c1178305272a1e1e37b8358879f17642ef91f307624b4a013c5db079e009c6e78d870282282c3e88787217238723c3c0271b9e08d46c380e10282299401c87950f1d092e04980aa804f092c01387af0bb2177c3c38cdb007e026c92d81871b4a37cc1838d870282044407a80f7228e014c6a24787804e2fbc5a6878719f6))) (q (q (ReplayFast.packedGroup 6 0x33346868d5b263a1e6c410878e90df34344378821828a2082437c0510bba177c0228099006a03d46868d8d1b2e20646ba85d9114a03946bc8a131aee0734948829912ae04443d68793040e21ba4abc4051c7522962ee85d9086e365c40c8d75046200ec6c6846b114a45c442b878f108e125425c91811b26343423585d90bb6364428984eb0e6e1552452c5d9009e21be9568d88904346046c845499afa365c37085490e3a1cb441048199b2e20646be82370c9e363423586e10bb2177c2ee91811b221cb40a5871d1042496c9b88ccd04d210dc95680df092a36240278888904319ac33184a50dbe197240ccd970c9e36342ec85df0bba090c64692fb03f20bf41888d0d230236440a28819260600e4134846b0cea198c666829301be18e45388a0b1aed20663399203092d1b6e2ed8b091015026e01386db01351eae71a84cf1c511e961e480c48f0f04e492a46db8bb644546c484cf0c9e363204dc0270bb6026c88a8d8886fb059c410409b804e026c1be464f88ee4b3a31dc139299d18562ec85db0c290df62ec85dd1b1a11dc1be8433199a125494046158db644ca272c3392a69026e013845d0136364c2d884db2302365c6c880d9009217642ee8437092a12e46668037012602b43cd87a1272e212c6be84e5080a12922d8c5d90bba4d8a20ace390a3e353a04dc43b08ba009c20a809a89670c1c24fcac315b60e64510441b808a17642ef85dd00f2023423d8479006a07e46b98d6f01ea35740a2851304621e421b3c26b24b9026e6ad809b01b2333404984a1189602b204dc58b008a198c0c3873f013625b424f409b834234cc0c08d0d09b603642ef85dd013605ec259858f0b22106ca2084e2813717642ed807900ee015404d896306ce54fa259c95b093f059c56544978bb2177421b44158bb2177420a8453892a10da20ac45d01b2138c42187a326710fa62ed911487a30c9c9a9437d8bb2177423b84b286ab0f2c06242879c4e0a1c28d851d1a8d0a1e71085211a99068602981051595026e6c68d9100a6015c1d18d3312ae3622013cd870342386c04d8d6906aa33ec0138d1f01aa060c0c08df319b60a1c04987ab035f4a3405541a1804e347c04d8d6903020f4204dc1af0136172c0d7809b0baa068470b835519f6386c2b983e90dd619cc0ad8587012e009c68f86630bb6384c25e933d09a216c43d28b9f17d61aac3e381b9031a127c24b8163078a37cc1be90ac87d3068470b8cdb06aa056c30a8cfb012e0f4470d85730f564a140b043d199b60d5467d81af0342385c04d85c9259a384ca918e11099e4a021aac09b035e0d542e58e1a86ab0d54709841507a235145558051004e347c5598d692366361a1e8c3551c2601440138d1f035e068470b804101fa06b48a38e1b0122026466d952301be02b43d0884b2692384423992dc86ab06bc2ea809a835f38546c3814907a2114c6b483551a8a03ec0d7812507af1ee4a4d4355804e347c1aa809b07a2010402980fd228e026467d85cd1b0e03542298d691c2a05240e087cd0f4649a41e88e1b2712134c1eb435588a6361c0138d1f0082336c06d863b1a8a03f41f483d1004e347c22981a103361bac6c38cdb01b618ec6a291210626378451486731ad2161c70b867523ce0bf407e8e15029207043e8880d008201448a381ad1c3606ac0668a5110de15cc9c48e0106aa2ddc1e38a9a8c77114c6b483d11b0e38540d791b288a738546c38149004e347c5428183030233ec6f98cdb01aa0a1c04992e087a338546c381490342385c0138d1f1c26038c1e88d69150a060467d8cdb2a4618ea1e8cd871c26038c04d81a10bae38540a485db0bba07043e687a30b72115c708933919f606b46a282c38a3e46ca0d7c5190a3e0f5a0d0c09b1b0e06840a485d11c2906860138d1f1b0e063c66d81851ad206443c38df28137009c68f8041013606840d783a3058603f41e88185031e06b48ee43d1804e347c16180fd029a06840d783a30082385ca1e8b0c858706840d783a30dc219cc37586631a8a150c16184531c2e0f4439f8bb521de4b521e8c0271a3e06846c38519030606346b48cdb01b646ca1d1c6e10dd6014c02b8542835f068428c809b0bb64b342998e1125ae35140d7805100aa33ec6dd8d87027603541e88e1d08c217dc11588a50f020e8c3dc8d6901f604921e8c1af00ee01e42ec85db06cf1c9432741af8342026c2998d4508a60b0c70b80271a3e055428c8b0d01ea361c0d7813b103106be0138d1f0342026c2998d450586385c2298d8702aa2c3408d8b0706ce4b3470886730cc6176c4088a7b11ba2ed40d784bd098a378423e818d0ade37cc38d83d094f7068404d853314f63512586c0410cc6451c08f8fdb29062ed2583c3670342026c2998d4508a60b0c70b92cd1c22009c68f8155008219cc2ec86630bb6177c2ee8b071be61cfc46e8bb5097a3f6c262847d006a03bc05e856f01ea046c04781fd0e362c340d7d53525ee06bc6dd43678cc6068404d85331a8a0b0c1918b070e7e37cc2298e17004e347c0aa80410ce617642ef85dd176a12f47ed84c508fa00d407780bd0ade03d408d808f03fa1c6c1b38b0d844636946f082ff26fd2c1e0138d1f030606346c38d6919b6036c9944a7b85861f5246ecc6919211f56331921088ab2c1c12742c3804e347c0c282c288a7) (ReplayFast.packedGroup 6 0x1fa20a2c0270bb217749b181448c9f08946d94145804e193c0a246db81c2036c6694433829204ec6a6441b8a3e445a0a2c09b004e499436d84330e6e1e7c3d581451a0233bc20d88da828b026c01380450bb2198c2ef85dd028a0524684813b1a9a03f40298035294e10da0a2c7ab0136009c36d84330e6e1e7c0a2926511e620641188235080a367240cc0270db610cc40c804912af45cc04d4819807620644ab81811ab91eae04d87370f3e009c36d843324ca341c71e8db10092052401d81c10f9a1f443d1878f108e0a6496780c908de1eaa46dc1490076258a39bc145004e01140288737228e026405088a58802066a3eac04f009a36f239bc7370faa093c0a2866b0cea059c200834d080a0fec0cd82bb2521105620a8e228fab1cdc2ec87d50df61dc437e8c2c8fab1f5439b88a50ee24eba452c7d50bb21dc46574737828a009c1f486db08661bdc1c185d924ca026c2ed86f5130225f43b98c2b0e6e38f471a814901c6236c42a878f0a9e4704272882087071c6c2ec8c4f2305051601386db086605141c144338ce617642ef85dd03f2480c21b438381361e7c3ee9265004e0e0c6838cf519de08dc01d91730837013c1f48cfc8707106c04d879f0fba499401386730bb2198c2ee88f3086622941c18d5d05fe35940c692368707499404d87dd0f3e106c47988a5086601240c181810706255c9aa48a5809237946f58def1ac6367c118818100761e2c66a8bef26f91f760a484b3828e37a2219c0490836026c3cf9265004e011433986750bb2198c2ee88f30966060c0c0873f052a1f74261843300f211bca1e816f12ae22944ad87ab12c708c48b9495b8cc61cfc566849f15b62b5c2c88dfa914b36a46d388a51b41255e01d8037199d23ce024809b004e176c47981c105321f343e987a3222a211c8b8803b1b524ce46d348478446455c8e044b3809235cc6b18d5d046e00ec8b9441b81361e7c93280270ce6176433185df092e34242619203294e4b3c9568079011a07e42598299108e0124479895712b635c420d8d0a92b71bb418e8663004e125ca538045228e03d433992030986026c3cf816f030e1cfc9a692a912b5255e40f818725bd211e376831d0dc21cb46838d011a0633d46748cef0a261c741828ae48f3f038c3cf44b38bbe17643398027092e480c967808d03f22064376831d0cc6011403c92ad0986125404d8d0922ae4be4423816f030e1cfc40f895b12ae341c6ff8db10f5612ca4adcce91a42346c69188a5899e127a423c5df0bb207e48ab91c11032229442349578bbe17640fc9157238249944ab48a5a5f2342493288a512af488c370872d0bb638bc7168de52a7a144c38e8c34914b33a46908d23099e1f5a40cc039007634420a2c09b004e011433985d90bbe01441f492cf011a051424b920303f2206462f88470dc21cb42ec85db12ae256c4528c1f0c2630724adc8a5049d255e370872d189e22960d685d690df093c37b8ade908f499471e8e431bde35cc7148e351a5a36c4961804f01c600e4289822f022920660288027008a198c24b94a7228e1bb4375854986fa04320a2c02700a24b3c04683e9008a50f4370872d013619ac33985d90cc6177454284370986480c0c687dd195a4484423880b028a4a4415786df0a92175c22a4549950a448440586e10e5a19ac33182af0dbe114c37683450ea2031438285d90bb64ba44378b6f085e2ca20a2c6630ce6130c948880b0a920512405cd731c6a355c41094088a9319ac33a82bb0dc21bb41a286630e7e1cb42ed86f70a92279440c880b16da2c1463c8cb9072e163c6fd480b93f654f440594088a9317642ed8b4f16920b7415e41458cd619d415d86e10dd6150c39692650bb2176c0a292e9181a21bc2a4881905ba0d3c571486f849e1dcc32e414590420512423c6e10dda176c2ef821b043a0ad41a148219c7a43d471448199b6a2abc6ef480ba4c627ec28f83271c0515262a4880b0e3a378c28f8d3e901738b4a038d4c8fbb1bb42ec85df063207e436dc08d259d15266b78d730e3a358a26ec4dd18b6185c3098c56828b38f46b981451aad114e2ed880b0db60af430f8b02828b03ec8db409b8136009c2ec85dd19da4d8c0a2443f8bb2176c21f41458c9e365c40c8d75046200ec02880450bb6177c6c6846b028a46046c888211af212942a480e508a61f749cd8d3301fa451c04c951b108e08f498b48479aee497417e912088a7039442385d90bba114c2754821828a46046c88d8d1b2e014402286e10bb6177c2ee8a131aee208406f8ccd013200d407e8d33080a35f43968bd10e3a0ca45a791152a7d208640c8d75142635dc0a291811b222a146cb8d8d08d608c401d8051008a177c2ee8821199a026401a80f501fa34cc09f897506560ca46c183fb1af920866bb804d1ab6365c6c6846b1aea08c401d85d90bba0254410878b17de4dac21b4821a30236440a584051af905166cb8d8d08d634344378ccd01be20844528143028a35f4a698d90914b20646ba8a131aee01346cb8231007601142ec85dd0f162fbc4528d5b08a64d5a452ca131aee01442ef85dd0142317c01a8d3301ea25d419581a51b0520866c6886f199a037c6868d9708d620646ba823100760144022866b0cea198c25286df2a360a44463882118be34cc09c85d90bba114c4444821918e)) (q (ReplayFast.packedGroup 6 0x34dc69c8d4713f6063c0e6840b040e2db42c3815d0fc90a062ed85dd0581078e00083510bc6026406880cf0136014401f914714261b8437586ed0bb2176c39b81ad02620ee49158371018a078c6958d13084a34820f1c0990dc20344067922b018a1bb437583b90002178c14c8051007e451c07a8a130bb2176c0f18307050237f46db8df5084b2f8c2fb8c72850300042f18051007e02648a380f51426019403480d103260a0405f8495084a20bc41387eb0f6e044c28b8dc31c4607341034425800210a421285170816388a0f1c06500ce176408887ad0f661f143ef932103c6357c6e2800d17c605821a8c09b0132034406782af053208f4028803f228e03d450982a70bbe176492d806500ce355c6e38db11c1e1cdc696835102221eb43c99377080a24aa1a8cd2d0bbe176492d8db1060e4b0c1ff8dfe82bb000401e85d90bb607342f1877902ba31ca153c47f0c2908f604c80d1019e026c04c8051007e451c37586ed0242043415783d701ea026c509805100ca034496d81230a320dc411e832b0652380c6ef92a5048e054c6438e0a847b03d46dc8dbd064e4a946da8dc1048e006a087d4290245026e07080e30dd61bb41a886db1ba6014404c803f228e026c090810f1bae06240c7810c821f03840718dd30002043c2878dd508fa145c68a81550db60d4402892bb01a2026c01f8099228e03d433586750bb617740678451054e37642e481b10a0215bc6e682bb0c8a1c6c11e8ddb07a23722153cdd10b161bac33985871ac2048437085a70ae614842a385d5188d043e07086db06a2038c6e980d101360484028803f0132451c07a866b0dd619d4376810f1bb2069c0d88d61021a0e446e680cf057619d42ec8663031a046c6e5911306f636741478ac516d6077451b410f83861f343dc92db0a3214841b88dd08137014401f8099228e0a9c69d81a11ac2043c04d809e821f34ec0d086ed0dc21bac0d683b900a200fc04c9147054e043c00084190a2e53446eb84b50b9e018c16f85a4895f088c11a8237046212bc6e444eb8bb2176c48c449781b6027c9279356886f03e488743e988ba45c219bc46122e105167038117855e4a4204dc7af0f9e070a013d34f022d00060139181004e16c401381450bb21774981800080d717642ef92f524b64702000c001086e08ac1f48337013601ac1f48001086e08c419b8223046a12bc03384e5092d12be33a85d90cc6177c6ce95191919125e2ed85df04360a64a9a8323004e284c24b8d11199e34dc67794d521822bf224bc5d90bbe07e413d8c29247a4bbc22a406b80d6019c11185d90bbe344c66891c1191a07e417e8269092d10de1f4800100d6019c1118337013617642ef8d2d086e32340fc82fd04d2196c67384978c724d3221bc06b00ce026c8e0953506460ce48cd8d5687d3000419b8027028a12bc04d85d925f64ab48e081852a6a0ce41f4880b25f64704a9a833900ce088c11888191a6e46cc6ae43e99c7a08c46d64001866e009c0a284af24ca026c2ec85dd000238b471e80e307d24c0c21b8ce1030a12546b793570f42212c27586c3080a37521f4c00112b6388404d8027028a12bc71680e31c7a34246938039089225b2038d3810f1500060138001092a125a000c027028a12bc04d85d90bba244c0a28027095e499419b87dd12b600044b1809b02920d2c4ab83e90fd226043c5807117de212c9ab89751a4206146b54975895e27944ba818509d61b0c2028d6093cb348c68584cf099a33a40d38d2a87d30fa4013498192c6026c0a4834b0fd201c4425898092af051401384af24ca0cdc4ad89630136052401c895692db1f444b64981804e12bc66f84eb0d861014669496d8392026a000c963013605241a58027095e01142ec85dd259e10dc03c84b926121fa43c5807117de212c2718e1f19be4d5c6b680ad26f6000467f851f18be35223f4c039007600dc3f48cc692c71f5427292d692274c0c98447dd804e176c88a809b004e05142578e3501c605249328e29009e196c673803722e5196e013814507d317642ee9302866f009c0a285d90bba0fa419b865b2606339a3c8c0f90f21196e013814507d20cdc370872d0bb2177421b84b919c2335438e865a87d31b8433a86ed0bb2198c2ed85df04461f7411a8237046208ac6e48d9f1b6a07ec0fc827b10d2015450983e919511f7611185d90bb6177c6f78233045208bc6ed8dc71b62015410e8a1303f609ec4348bd107d30614489433781361f740138145095e499419b809b01b600dc01385d9255a4db47144337804e051425783370136036c01b87dd24ca0fa49b68de2866f026c06d80370dc21cb43ee8027028a17642ee896312da349c21b92ad092a3884224879b066d25f60278d2092eb348c0c28d6c92db1c7412780270bb217742cf843692c7026c05486e10e5a1f740138145095e49941f489630e3a4bbc12749639c4208dc04d80db006e009c02784490f3600dc3c587af0bb2177c2ee92cf086e023424a80ad1112002c134811103f253ba4adc3e9004d236e2ec85db11b62fca479c235045a08cc6d892fb1bdd236e922864c866f02b49bd80951a022a146b7423d8cd619d42ed85df047a086c10e90eb066e03c48fd48198bb6177c97d91c11b4e087428f83391a6d1fa666792fb19a91eae2ec85db0c3e185c4e9473780a6) (ReplayFast.packedGroup 6 0x102c0f181451aee54fc0e68b6d072e1dfa0f1c5d90bb6177c65281b3055654fa0a2c9f7080a2f42089c5df0bb2496c0008419054e54ac37681810cea06341c78d810cc6063c39f85db142601a4140953f02362db457d83971949044600880650302005c3768675031a0e3c3758673031e161c331873f1b26000437085d90bb635e406b80e519da3634034828102363624088850f1b22044c97d911325a60d1430e953b0dfa2d42089c6630e7e364c33a828f1aea54842ea8ede8223360433a866302220a3c6ba95211446293c1cb8a3682231b8437685d90bb64bec88992d3068a1874a9f8b2680cb004401f8017000201940c381891a1a364c28b81111af2035c676805106f9044600b8d811a1a004400084190dda17642ef925b028a35d418f820919d901960898011007e005c03280d10002106437586ed0bb2177c08680691a1a33b407b80d901ae36346bc847d24b60a9c0f18d752a5635dc13d81931b020c1c0889295264109ee0688011007e078c00b8d0d000217646c9851713062b248c4861c8227051400b8065000236446868ced0a2a03dc06c81131b1a1eb40ae83710f7208f69528d8884130c1c06c8ae11b1a0a9ca954145802200fc37586ed00a21524034c03f0bbe17744004011802e082406e8d79055e05140ae83710412034c00b8001083217642ed82a7047a004419189f71a6633b46c88d971aee54fc6c4832b0a3e360c62a8a6b034a09ec97d81948023082406980170022284c6764011855e0a9c0a2815d06e2005c032806900ce00041608d911aee54fc6c4840b0a3e111c94c883700224cb2160c0171a6508f615782a7028a05741b8801717a227dc11e86e10e5a35f42ed8d911b2e54fc38e8b4e847b2f444fb861c82bb1b84375815d0a850516104823d08fa051410480dd002e03446bc86dd0a01051610480dd01a6037c00b8001083219cc33185db028a0b0411e83710b9e17246998ced1af236246c98d95054e284c29084a32a7e13145d842c19b1a1b8437585c90502151a0a2c20901be005c37086eb028a150c1408d8c828b082400b8145055e0d446c882c11a650d4600084190ce6198c2e984c485830374069801700ca01a400085d90bb633b46bc8d89054e284c205851f2a7e111c5d88c5510661084428854e855f082411ec0df002e3632104c0171999057623892d4828b176c2ee8456813711cc228401780d2000406d80d5013605149848cc5054e284c6738cd10502337420585f7002e33241048ccb01f6057411e84470f2e4b6a11ec28119ba1464290851f19ca33842e4820788fa05542b3415d828a036c00b8cc900d24c2406a8cc50136284c66882a719ce0a0466e85f702ba0004205805101a21bb42ed8cc7040e147c670847d231221a466a831d17a2333c1828329157d0826000828119ba102c54281a7198e3394290820790a621e200bc0db028a026c98482a719ce03546628a1319a20a0466e85f702ba014462f801682bb00042ec85db008605744e74017828a036c04d80d5198a284c6689309054e339c1408cdd0bee19d437685db1996005c66b838f16da0dec0d58cd882bb178c6674017802e010439b814501b6026c06a8cc51426334498482a719ce0a0466e85f7000209ec66785e307ea1b8433586750dda17642ed8cd907222db40d680cd0ea60d54554401781b60514665809b01aa33145098cd126120a9c673828119ba17dc02880010dc219ac33a86ed0bb2176c0ca827b199e178c00b89cf0356451c66c839116da06b409787530f4a2d1200bc14501b6026c06a8cc51426334466781cd00024c241538ce7198e03e41408cdd0bee102c02d8069007a024400b877d10721f2c0d69337088e05842d48ce4828b026c07180d1000210642ec85df007e496c0ae879f16ba36a40288099142637dc6df8207041235b40a287371a460c1c88842098bbe176492d8da90002106433986632576348c957826929f202fa0a2c0e302ba35241eb80e302ba026c3cf8051007e02648a380f5142636fc032812306560512103c0e302ba00042ef809b0bb2496c6d4879f142636fc028803f0132451c07a841916ba01943ec87df0f6608246a487f7040e0ca470383f91bc908266fb803f0e6e2e3c691420780ca0cac3fb415d8bbe026c2ec925b01aa000437085db054e05746838cef0bc60a0467e82071a0208f402a89f705560c8c15784e50e5a33d4104871d17fa11040998c58855f340467e800119d6109c67492bb036508f606a815d040e0a0467e800101360a9c68385df0bb2496c67785e319e217dc20282099a02341c37085d90bb61cb467a871d1945081e06a815d050233f4000809b054e341c2ef85d924b633bc2f1803f01a2176c23e820719d6078c67885f713a646245e88cf506522d12103c47d000203540ae828119fa102c04d82a71a0e177c2ec925b19de178c01f806901a2176c02981512312023c67a823b19e217dc5fc8207105e50d424a92bf09fa4d043ae88371a0a03142d78446840f073403480670fd61f84415820926420d3c31541e380aa27dc8c48bd082bb0574028803f0132059c8a3415d80a200fc04c91470136284c15385df0bb2496c02d80d10dda176c11e80cf05320abc43d8351050205740f18d9b1aba369c6d185f716da0dec2018da082bb03d400086730dd61bb42ed8d31021a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1640478111022e16bc02180450be61a6449e41178b4e0fbc4a881138d324fc2088c059011e04440898117297a1bf44d34117803e113c44994bd092a169c1f78117142225bc4fc8593088227340a284fd1402137c2cb9096828b1a449f84117a97a16bc37e896a8227169c1f780a5136626642d78958814b044c2d580a4822726a42d68954822301640478111133a1bdc38189a5237a23f2088c5a707de016404781110b5e1c044af4111808200fc4d480a5136627342cb816d032d02962d4896e810b0ba41ad91d280cb0f04030405f8786017a030c2e928b1017e12b869f264d016602880530b4e0fb40dd402d809a01243bb8f371d3600b402c80611cba021405286930d32439c02f8f2f1ede04447a0826d118e230403285e31eca12c47ac411181d2519a052c02d0eee044434880a502263d940268f37010a00b4088869121ce3cbc0308e5d093a22e44a3826d0bc63d043688f6e8227013479b8085005a044434890e71e5e018472e877708e21b5436794011e823dbc7ac826d0bc62302088c0491d361ddc0888f6501d6440a088c0611cba1ddc0888f6f00ca252c08981168223044404280611cba016401680491d36013479b823f0bca179c7ac8f2f093a22e41368f4101d20b9a08bc0611cba1ddc4a5849d0d6e3d62088c08500c239740268f370eee439c02f8f2f1ede01944eb894b0bc6044ca008f58810b018472e802d009a3cdc3bb86a10d2a1a6c02f8f6f010a11c40898f6500ca252a042c02d0d361a5435080491d361ddca008f59010a3d9407584fc810b1ddc0268f37005a1a5434d805f1ede1a840308e5d00ca12744a5406180b201249488e9a80bf08fc23a86030c99016602c80611cb901660888269010a016419180491d36013479b82ad1e82001402f826d1e5e0bdc17e8311062e3d2c4788ed480c30444134808500923a6c016805b00c2017c0318193031a12ec7b58f251daa3d6428b933e8223021401680491d36045c72e80e701320a2c08880be822f012474d804d1e6e0ab47a082990006017c936411388e211bc7b2849d1eb102167a880851e4904460268f3700b2085c1f7802d009e1a844698c6d118902160268f3700923a6c1568f41010a00b40248e9b009a3cdc134826b04e23cbc72e90e70d32018a042c0491d36013479b82ad1e820a6402d805d00be0e2202cc0491d36013479b82b51eaa0ab47a0829900b20014001805b00ba018402f808521b63cbc088826902263d4414682cb2a0a1fe418387c51daa060478b837b02bd044e1db8111809a3cdc04290db1e5e012474d82ad1e8200b4002805b022209b41358e5d1ea2018c25d8193031a3d647b58f2527263b52088c111010a012474d804d1e6e0ad401686610eee2314463811311a61d4c38387111196437430b8f6e822701340278c6c8223013479b808521b63cbc0248e9b055a3d0414c802d0cce000c02d805f1aaa354c36093b10d26018c72e826d059902160268f3700923a6c1568f41005a199c3bb8d551aa6180c7b7808527621a4c34890e700c63cbc72e826d1182178c052cf59014711bca0040858eee013479b86031ede012474d82b50e4617d47aa82ad1e820a6401686690cc2000c02f8d551aa602143618f6501d611c427e817d0d421a6472e90e715823cba042c29900b6018402f8049008e013402789251406229c1e482d1126a1ff41e98bf7106a259c48589b10c5a1ac4244834f09b2201c198402d80923a6c01680cb00923a6c01680eb1eca039c72e80e91e8202140268f370eee028c10c821f1f76075430286031e5e0a447b786df04da019446340a387b63d540248e9b005a03ac7b280e9010a021c0268f370eee085410d86050c061c8c7b786df00ca23a450183cb22de24d2016c0491d36013479b87771aaa0444016400780b2002400380050006016c183877b253d019603286c31e8100b6067802d0056028c05290fb284e1142088c0491d36013479b87771aaa354c15982ad056a0adc9cc8f411eaa19f4241933108263dbc08881130dbe136c2389179089e084c19d8723022e22a493741178eee045c48d88a307924f540a2892e822f012402784d70d6220fc44e874282271ddc2098483008e229c4b38113022e42a444982130e46249401a8a03079224d40a2c17905f2224208bc049009a013c22583e113de280c356883c8227229c2099331218e113c109833b0e464f544928a03079206dc0bc89348223012474d804d1e6e1ddc004805d1aaa354c36086c31eca11c427e8501092a174c2ea8f6b1ed2044415982b70cfa43cc25585191eb2143c95541118226033c302848f014619f2032c04d1e6e012474d8d531aaa1ddc03286c1009a3cdc0248e9b055a08ec07482e7022210147a54111850a39740248e9b04d2000c02d805f25420442089c0eb08e24c942284111809a3cdc3bb80071aaa354c0328269050609fc7a88f2f05fe077a032c2ad25fa18141544011802e34cc00880170002106433986eb0cea1bb42ec86630bbe01940c0818f031a356c6c9873f0b0e36041c7811124b6044c6c684bd01b2126c6768069023605145b0837b022e360a0a2c145080a54520a2cad10b1e2b3a089c017002201942ef85d90222496c6ba81811ab603ec3768675031a0e3c6c08663031e1cfc02d80010832176c153952b022633b404b82811b12) (ReplayFast.packedGroup 6 0x42c9208342822f1bcc37e8c1882271bcc058c6ff22d5021623e8b2e810309cc058407f81b64d5a03ec46308d6423a03dc039006e3942036c22906520d5c94e812880c30a7c14e901280b33acc756829b1d81011609f813d20b1010e01d925080830a3414981d103f500fe1938afc803b094c3c491ca8033016437d8257022e006408991c5126d006608b8061003201f403d8041007e0074021804500fe0204104806d242e27ac04283b104f60864490832110ee0b141e3834b06de4ecc4ea93ff0d520a8c4e7406d8412016408b806100fa01ec021804500fe020403685f313d622fc04283991242472c40b88310226276c3ac89d50d520b1c0d741138de60162036c06d117e044c46486f71175044e08b8085008601142f8860f04ae016400c81cd0c6622ca036c06d022e471408941af80c201f403d807f01020a2c3ad89ea822701641cc8209022e006400e807f010a086410d887f022609fc1e386f3035e276a13fc9210d22248a089c06100fa01ec03f80810d821aa416386c70516183c4f589db27fe044a10dc059102a472c379892684130064030821b11dd01b602c8043008a19fc2f9806c835f010c02281170be2183c2f9869100b21bcc8e8865d102e46f4319886d124646644f64059822e010402191c70412016400c88ed00c2284408b893904fe24a41e381af05060ecc1f19022850701640308a11003223b4104827b119a0b1c3af89fe835f016402081170726010c190836f035d09fe04281168413082402c801900c2284403d807f0ebe0b9a104c059022e011490b820905c627fa104c059003223b408b8209058a0b1c46683b10c95082602c89e10d8201fc04082090ca6016400c88ed0d5201845088117003a01fc8e48085127208644948255078e4ffc89c89f48413471408bc2090ec21d6c08b421b8ec2238a109c67b098108260308059043628420efc6e5278d07561828f8680b31d5c02c41178c8e2702089c113022d016603080591399044e30f861313d901860308765022605f63b5824e82270184a5e86f50ed626d2030c2090082010c0308403080a0c8448781df0df2281a030c209050627fc0308113058e09ec466411384120a0c4ff806103be281c089887d112a457489e892907960752089c11304120a0c4ff80610d661b1c13f817c8227082414189ff0d0a1a1c4a788cd0c96084c089893884ff1b1c307827f129e45a44b541df8412077a145c043008a4fc42f8867f277d0a16250903885071dbc3b48209035d044e1c9948700c3082400c88ed0ed20a0c00c820911da0ed400c820911da0a0c14288ab11ce1a9408980410086018486288d92792237a142c04100860efc32584050641044e104801911da0104021839300c2431446c88df085e044c47542838032235c00c820911da52f438188e484ff010c02285ee84f70edc3254257874e010401f816b0329084e01f804304b60e948a742098412472410d420984ae082437f82130dfa24748e2842f1319095e042821b8dfe084e37e88f884131bf449841e3873249e20e6c04100860e4c45a88ae80bf134c940401980be1bf40e6801903bf1dc44e341dd8d4a1b1a0ead16f1271044e0208043022507363b2801880cb012c31d405f92ee1dc400cc0190de6006437e898c80b316840e64019835e00643b58c4e8033006402c898d123a10bc49883d311f252f4381897e8033075403288f900be22ec1f28931072a52f44bf81dd00fe01f403d808100320c8c020803f00860eec7f98ee7159253c479541d58dee52f438089da839b010401f83bb033906be50386f7132105f64f0861f13fd057e24385911009051644a91ce822f185c4e74113876a22d2052c2711fc5016602c875b132a02943828914814b471402cc059014a1d844e041118882148a052c6f70ec225da036c6890d1a22fa02cc9950dee283200fc09301a606bca6a40198032016404780a500da169c02c808f003e0fb408981330222010c022912908a2057c0a28b868227029400c8059011e254c2d78970814b006402c808f0b4e0fbc4ca401987da0164047801f0b4e0fbc05281330226044400c856f02be114489489cd022e26aa00cc5a7003e0fb4099801907de05f419f915f08a20ba4a3481b702da056c3b581d50e0a07320eac951127626cc46889e9070105f62d381110ab2007c1f6813303aa010c02283ef042e114489484ad008601142f8817c83ab1c641a1810b0dde085c2288546839b23dc2d688fe828b0cec333867b0be6399416e86528227016404781130b4e016404780a502220fbc0a285b50ab205f60be81cd13ce1bd450641cd8b5a257c37a896882fb1c044d741458b4e044409983ed003e15bc0af84510289057e19d82170e56042a0a2c71902660fb42d385470dde0d9489d41178b5a2572088c7190266150428386ef2831029602c808f008a169c1f78111028a045c0af80a502fa26cca8089cc82fb01142d789592a02257208bc059011e04440a285a707de045c0afc9510b5e24f208bc059011e044408b8145003e169c1f78893089e0294326815f02fa07342d789610c2225920e6ca010c2227e20bec041008a05f44b789f9136611044e68f0f211e165428b909c82fb169c2d7944d12b1057e4f585af12bd05162d383ef127e169c052944d1331045e0888059011e045c089893e822f)) (q (ReplayFast.packedGroup 6 0x88c9598778903308bc11b8fe49017118c8b9480784d618223efc03d22e5136e76d86c31dc9027e26d809f0d861f7a400ceef0d863bfa3d3cf990d863ec2180c3010f4d1ff6230877e80cb43c40328f208ff3013c0268f328fef3fac118905c8477015411d808e8fe301248d4479580724c12311c2370f2916c675c8ebf0b623a6209cc143028204e478e461b8c52188c30d8ca28d6f014435b47e98fd2036c0718e768fd3398406f8fa281ab03543f480df01b2392a3f4ce6701a63a8a06ac0db01c6035472747e595921f8680d832720610cde823833720791f7e7d18fa91e3611ac03247dd828e04ec76847d980a2039c04747cba4564a423dbd26b24ce3ac23dac1c101b6035472647b39df2395474a805f1de51ebe19392568f5b199433b84c28f4f050c47083588d231b043488a868f4b035c75147a186f6192a2face5b1e5a17d478a479f9f023a3c2fa8ffa85073c447728ed71dda3c3407282828f2f012474b465b84da196a1c0c04b07010096012808e866f013c19b40278282009a082c10502691e5623693228f272fbc00180aa853f0a7c507409f9dca019479340098282027c3c887b3001220b421147898d262be23c0c72527491dfe02580390f021ee42b3851910f115b60a8856c8efb198c33984c08ef7013c0268f908ef31de43bd8235044e402a3bdc779200208ac8104779845208dc11990048d2f051ca83453b846e50c21d7c48f090247f214bc22f052d0ea6a10837b0f6a208c1ce403f82720c9c5b3803e84b70ea412d83ae87530f541d4440d949a2cac54a942518690ea61d487690d2e1d94132816b0ad2004c9e59315080e4e8412485ec80270e2c1c680130dca19c4a154013a2ce432c206400d853a0032005d1b10a2a002c009853a813301440318099074a105c01a437f87320dfa3bbc5db0e2e3f0a0f1c25303c51d763b2824e8eb332243b28c4f18391cde12983990f051c76917915c8e0f08dc01c814308911b6e01c930688ff11fc94546d588b6102c26791a5088a20e43d045518a3e03dc2a846d18112524a367cff720a60c14785461d8b56230a30ac6150c391b1e7518f93053a3e8a35ec5c3036d187630e8a3e8d6f03a404745f380a60154085443180624f6c21885f28553051c154469fa79e227234ac1d303f919161aa86448d272bbc2d58aea84e71c043828b00814b029413582731cf502960528e6e8d232a8426f8a8a8c4b08dc0a386248d1b137c522468984e6196e2f186088ca703dc1e8464d810e0234173464b970a191e9e08b5e8c8b3fc41368e7e8c772cf41e48c928c3b285c1e68a2a8c2b185430e42d985b22e2c5a183c7154d0b6616c8a7f079a2c5216cc3cb079229d20ffc2f703fe0b6415d45f383a617ca31cc90929ce245a318cbe117d100c6018803305f518be0da94b3019d18b604680890acd18ae2f184670c5d187651983c7143918561e583c91429183694881b28c13182452f876b14a9182637e8a4a85df1244177417985f205e41c543af87aa0eba302d3e51139180ea1589f28c0316ac63745f584da4c7a23dc47b086b104421a41038b0e040c08f45ef81f25442141c283234d179609f845f0a3e049a24cc68510621264431453ba6b21274318416181f60582087c69b0bd9030e1748318801b089c29d87a70186002c006810e8b6b055430045b1864e04a22cac3cb24a515ce12083188873028c62984390a790bd611c9422813b027405f426387da04cc85582170d7a493422682f5019a098a2a7c2c727bd152605e93f524051506194932889e71c7c27944b9806e00ec01e80391dd6394c25c8ee886fb24041cb893284f30df41c983a707660edc2a082790dfe22b213cc03700761a3437f827911e915061dd89c484f3094c13c873a8a13121c40242798fe209e2283d1512292450a27ec0ed05cd0df63b8837c89e704049eb437d8ed6281437e898a85d70bac9e3401980320df226cc0190e6d135e00c8c868963006462f416f803205ba255c0191959128600c943c881b006420642ef80320bba247c01915e911be00c860c889f0064a39444b80325122223c019293910a600c8bf6884f0064a4b42f580320bd2212c0192771106e00c941e882700649ea43f5803242da1f7c01923b50fae00c84f287d300649db43e5803226121f0c01927750f5e00c93b487a700644334171803205c20bbc01902ed05ee00c817a8787006486a43c180322f321dfc0190a110ed600c9158876300648ee42e180320b821d2c01922990e4600c9146871300648704035803200d2047c019011d0e0609f841a850b0e041429045093a40ea142c4a305090e0673c8e77093639d21aac27104d639b21a8d4f7079a0f2c58b434f8e6251721a2c16b07d645821a1c01908fa45f219fc0e915450a8e02782a285070cac141420584520812198c03b23250c5e37b932e8087013c021430788fe236a16ec66f0c110b4616d9416859b03e457f400784e6001a160c7131e050ad63528a8e805b012c01642b3806631fa0ecc25f03b10abe0b6941a855b00f49a142ab937e0002154c23326210a8e07183e880ff127403f429b85aa53ea145c05700a614149c742838536089c29d427fa33a049a13dc27114c9095e00c8b82808711840214071806e01c210dc0d5086d08660a18795221508262f1851515c10736386872c835f) (ReplayFast.packedGroup 6 0x447c14e803303c91ea6739937b1d5d0a7e820901f2096013c11b846122e502be3dd87bf17de1ea405782c715b9024e82d8e91210e3b2c0a38093053d017e73c90491d66017c81f48619faa3c841e88fbc864f41747b6908904660c9a0b0c09702c11126844844920f9194e0c18ee31e4621847ec86531f5d0b2e7d2901d1cf240cc79f82cb01b60c9a498ca9f0b1e2a9240cca7315324f2453e46219d7620d473e432b84662332165c77905ee206200fca55003e0b2c31091e281af415c7b1832b01ad228e82280e3114524be75292811cd1228e80e88a31199244e52e82c7154d1b1e6878d351afe36143298d98878f235c363435186a2244c5cc83c716b5244e1a88ab68fbb1f74489492b980e24ac2d685ab17c924ae5f685af189124a689e914103b91f963f28ef4924f42048459034924b1a447bf49239d1a1b0c749434185ee42bc1a047a78f4e3eb2472cd171a4a1b0c69748c19dee1b0c7894863a05641e4361906e8e1f051c09d8f48864f0c9c46646919ef61b0c7c2468182823bf2323c6810d82192c34886471182218c38788e492333b049408e869027136c40987a681ef1e5c10290ff09b603dc7d68f211f7a0c9c48c40f7807243fc3cb820510f61e9c07b892111561b0c1938fcf08ba204a490cf9d07a23ea248ecd351b16343c3fe8d98923735447228e0d07a237b20f8cd8f1af61b0c6cc410f83e2043a48ccfcb1f5a136c7ea84610072204a48bcb7d0b222e2248acf730d911a0634086870c11228e81988a31e7d0096085934b05f60934012463b914e184431d8b6c92272af45e4490f973a2e7c2c78ba09217120494b864892133f5c7e684d31d49240623e84be8c8f191c12a8690901700048b9880b08b6387a47fcaa5153e164454348c7876e067243bc51720711d3e43b91730e9e231a404c2a922e608b47f447b78d2a07923d2ce6125023a723cdd51719d91b3e3508292854302ec0cd429d8cc25302102c7b70f49035e09e835710121ee457e812301f63b62006cec9208a035c00640619f4a3c8c7528f951f5e0a7410240598d222304030805905421b3a29dcfa91ee2398429d879b26ad212e1368f8a801b3d8c82b90151d9204f4006482d88c2425a109c669042520068c088f88fcf15fc2d2403f91f2063c3be4005837e1f4440687d306b2200441681c7000a4dd200ac7e90272136c87f807b10f61e9c3f3803f00291ebe09c922303ab43fc42584db10f61e9c0ea87af1f3923f642581d4820f041c923813491f3198c33984bc91ef198c33984c485430a84801410d8dda1bac08648f58eb61d842b2432981fa528a006c32900191f9e26d887b00961f9a478cbcf1b0514862ed8d951afa36246998d772a7e14841948b328f2f012c3cb474f90ee237c8b9406589b6027c03285171f923e7c3618fc6881f11e420746bf8d7e1d3ca284837810e020c2b5482f807a00dc417441188f210440f2482b905620dc7ef82312041027e04f8fd091df00046908d19028e0ab235bc2490d6d0186030805891db230c8518f6320ae237c193911a91d7051c88c42958cc619d414a48e98cc619d4149483d8cce487a3eec61f0c2e2f1209cc7dd0271007e735801f1d4d1b56000953f19da36346c486d5199917ce08582f70be51a9e35286a68be717cc98c808e8d7720f435d48e78d8641da41ec52f0e451f863f08f3c8d2b20f434a48e58e062cea471ca69072e28ea470c14122e5237e23384612119235e0a088d68bdf136c7c58f750bde3eb246bc14710011b1e0a081471df5031e46484db1faa1b1c7d68fcb1d46235c3d28f930072050c23085f7018d0cf675a904a84430cf40eb822091b70edc170840691b304cc44841d59db607547cc48d79fa63a8c2698fca91a71a0c3438fbe91a353749f38ca48f2305043c848cd828e4a9a464c04f009a012475548b5876e0e9c17b8695021620f62ec883c904f0edc20341e1a6c2078441347e98fd222d2463d09908b642423cbc04f0f2d20fe7708fbd1f5a3e2c7908f75046620fa09cc1391d9a04f476e48c586464ad419548c3809e012c7ad48c18d822b6245fc61f14c522ee111821f0ef1224e45d8892905720dc41548bb8276051c79c86c31e9920be4178e7491731b042ed864909491fa607087e8916b1fa407280dd1ccd22ce01c803b006e394a457d52b2a361822456c001051a334c6e58ddb0d123672455cfc50d863ef203ec45d00f91fde3fb822f046e3ffa454cee11f8e3f447ba8fcb02724cd2195c32b20a23d4c1949010914f322437f8af086570cac7a383251e690cae193832b200d228e193832b201122563349460912704ec0a38f46821b04341c848918bba473243fc0e3009604ec9ba91ba905b20b480c487b9e361b0c793409f9f4a1b0c7ec406589b643c487f809f00c921de07181c10fa21f4c3c782a300f9202e01e80e310151fe602587f88fcb1f9479e486781c2038c82347b781c21eda1c3c3a7070e066226dc4db1dc11e963d287b68fbb05043ee4853827651ec0df4851864e3bba425c2c50d86136c3d38f271f1a3ddc7e2883f864e17ba41ed34b0de11e9607287a490730edc0314837846a08b411988231fd920d6049910b141e1f3c16392c8905f3a2c3618e88905b1b0c82a400f807a1e3c3cd84a3268e003c8f8482b9046206234ac69503fa209e2ef86f09047))) (q (q (ReplayFast.packedGroup 6 0x452057c69b02e101c606d807081331c54225407b853e01ea021cc9f1786164c61340058802001200fc93115210016057818d077602bc360800501ee007c0cf87750e9a1f2a00fc0af01ee20e409480af01ee039c028855f0aba023c39280050776007c0b283f7036e04cc296853702620fdc38585192522484c1d983b7074e035c04c81a511ca07c40a080428133225404c820b0575010e11184bb034a19e447282bb0072070c11c91450f9a079445388330812038c0218e3108863892071c8dd0382184471b40d78cda0adc34a824c800b0eec057801f02ca1b0428c85c10a5214c429785330eea04e438d855d0abe1c941fb856100be039c94887d92426088c1d983b700c617cc24a80d7246a4f8c44a81ff09ce00140ea88a8800b1b043ba87250e36001449281a701e606fc460807d0fa61dfc1518f5c800b1b043ba871b01d6038c0028703114d03ae46180eb01c21d3a06bc3b3044604e425d80d70cda19e447281f1057600e411c914503a6070434880f91235070607188dd114e070430887d3054638aa0e9cd4b1bce36ac182878681af0e9c1d98223027222449f081e5228a22d407a806d03a6237445180d7034e1b0c193406d8f4e218443d806d12421b0c7cb41d383a6219c07080e30fc23cf49a9901a83a704e40df87cd0fa21f4c3dc92db035e07447a18f3b0bee3cc20e8c6c305063d8401c82a2835f3b4c7ad8f470e0e3d9a0d3c0e101c641120d2c8910f6d02be0d2801f02ca0eec5da8129015e05543c08c5d0d820fdc0d381a9876644820d3c1550f0206dc2e087750e360ecc9eb84f301ea246a07bc01f01ed069609480af097e1eb423c81550ade4b3c1d984f2833f1dd438885c107ee1d4a094c01f00631b0401880f787ee017a079cf6320fe428c82b80fb07a103ae77a88770fc9031e4bd89cb0b1e26b2057c01f032d024e85090490d86429a032c139107e06fc3e687cf0f722fbc96d85f480b301647de405f836614cc0dc4033849e0c5c5bf403181d632fa00fc01f0142069c01887112456033c3ad921480631b040d4801f034a1d9438f855f0e4a157438d819f030602840d380510a32059c0c3816d02d6236c00c83b3012600c4377852b077e44ec01987e90272104445984bf004a01945da805f05961f4419384490d8623b2019c7e90e3604e41c982f703a21de430587f90d4e00cc04f82cb04f20c9c8b986c3105900ce3fc87790fd22ed427b82bb053a04a401980af1de2214476740318fd20ecc2a380310de222d49ec92ad097e01945da82cb064e1b0c462832b20ad00c63d686c700622ed49ad8d51004a21fc70c40938d82007c02884b709ad007e0c1816d003d01667848e8520a208647fa401f87ee007a012c8231055007e00f85310a7206ea00fc0252372007c3608167030e05ac1d981a90e62170491583f10e4631940dd8753003204b429688d909ee0d3c2b793a527f64d2c1108459117620bc049805907762ed2049c8c9040a031c1e3917280631cbc5da8e30804b157c392855d003e059c0c3816b01e6009402981a3026614b400c808f006203dc398922b0d760d3c0498221061a093207bc13302d60ecc049872f0cda19e45da82bf05b23832049c16b11b2024a021ce411c621334712403182d6061c3d686f101260ecc01840258abe1c942ae871b237214640dd852907660edc01281390e3608143b280f7176a06fc16583270f9a1b0c49187b9106a16c2012c3b301e6200425f87ad0de2009402a808f044604e410280f7116a07940188323119a010a0d4c3bb0ee9024e03b816702d2006401a86f103ae074c126405f992a06fc0a38efc806700e40a082d922e640dc230902e803f11f43608519096e32fc2b084f91e0a01cc04180d10e4a1c7c02f93410b8214bc0d48139043e024c00f812907660edc0194129827243fc7d48f1b1db61ff47d040338e361254019871b037e1f3c5f787a905b20c8c1a0807a815f214c4668f3880670ae401982f7064601ee42980431e8608dc466401f843e14bc3cb81390352170438f87250e3614641c9816702d200641d983b7067a43fc03d891d220242bc05782b50e36125428c87651dbe0a741638323035e0bcc227801e815f43fc3cb849505324adc01985ed0646007e00f80af0252395c1368f18815f1f0440883571cc602bc74f433d8e360cf415a838506460d0414f4385872616ca19ec2b900660bdc191829f8656010e0df88530fa63d147a680431e51024e3608f050e3e1c9427c8cbf01a211f42b084b70125087e39a838502de4402049c1390e3612540b580930ca60c9c31081bf046a0cac3e8832300660b6474380370891017e360847d0ac213e410f84b71e0a32fc068816b07ee017a049ce791e7e3acc77b937b232a21e202fc71f0e4a12540dd91b9026600cc02f8909125d017e02f8093053e1d6c16c429f9d822464269907c843f1b0478284f908fa158425b821f07ee05ac38f8725092a06ec8dc813300660a7c19e45b387760a7219ece9d1f4e3e8426987a4843f1b0465f816b1e0a1c7c39284f9092a034423e8561096e0fdc0dd91b9026600cc10f829f8eb60e4c1db82b50eca0a7676f82c71262206210fc7250a321ecc01c8141053e1ed43e687cf0fa21f8c5f787a905b21d043aa86bb0b66087c46e88bb067a232430c878e80670ae48fe91e52246) (ReplayFast.packedGroup 6 0xcc3b7819b06ae123485f80b702061b8c286850b0116054c3968035029a06cc20381cd03b20ac4057427d8066066c9de835706de0bbc13e828905c90d8e07c83750e4250e21abc3570dfe082a1abc44b15bd082e612870515ed07c624993ee829b0f141ef847f03e2082ca3840ed8b860f6c227819b03320cac04e848d0926018c9f7840f0365027639983db033606642c386e30a1a142c3f9810306b6030ca4084070472073c0768035016e02743ba814d06ad0cae1ed819b033202d4269832b09620b5413e9291227e0d8a195c66705c61dbc195846e89a7161c286850b0fe600d425f8102898f226440a86fb06fe2e02261cc250e02322225fc35b03d2030a25dc6d1080d12e65be8b890b1e2da2245c3c9091512c620383650ee912a652d8b8904a62e2464f8c9716821a9444144a39712327c1e5848a892f43a4106848311fe0f2c37f848a84f3327c64b8c9104f21844644448b98de1964628448395ee2bbc2c88ad288ff120c23f839b235d120e57b8ac70732289223fca5b072a2e2223dc36f006511c63d8850f0a263c02237c113035d118662781af16d20e64524444f82da170a09cc1391849112e57b859315a511266128b69072e2b7a221d12127b910c60418500882300bc08f440f880e10261ad912087e33e0c8528f6b213603ec952434f869e101a1ebcfd71d220f46886923a869f067407f834e878f0f2c895438588ee13121b1d1210365053603193ef0366124c0a68103011e0bbc320939c86c3018c0d941cda52206cc20380fd029a03b40e6824905ce09f4177811e839b1ccc7c481cc85bb1c2416e425f833602ec85f86e30b321dd423f872c83b31b8c377847b2266435c0ec86d0815f12343998699015e19f408f825f0da10d5e2028f8905de1dd49c281f8869f06743e1828c867b052c31143378c9a140a19ac47708e2105a0f3c1e706310276366809c85df0c647dc86ef05de161a172c19b016a48247c7832b006a142c2c3409d85ca0272195d20907ad0c9e6228cc2864b0d8c1b0808e862f2d845ea842f16350c3610c8bb4860b1a948a542fb94921c0430442cb8d4a13fa15cca4917b61ac40f142b796d2164c5af40458e1e011479142b58a1600d2151c4f509de023a14fc2310c550a7612c8034839b0ca419a81cc813b1b4c04e429b98e2163c61342978c02327a145d2b9171507065c481c1193d0a0e182826d143d09e65a08c910e3a2a92112c3d5036d088600084a30936337a10fcc9718d616445de42198002106405e88f68427313c5b48c27290e2a42106c91716bd082e3a38899102a082c10686ff06fe2892106caf7274e296a105d499171107fe240847d0dbd07c652d8c9f151a2e249e48b4083cb31f459c8c8083af11e448041d58002119c22d8e2883a7127424b41d18266083408541c1885e2d020dfcc9714ae2e144438aa0835f313c61241a78df21bdc57341a592f626e42108944833f15fc14541758b3612820b2cc210dfa325a09cc6ff15bd04a65c48aa527062d02092d0b50b2900163b283b30ede001457986ff192d04565c983c916a903ce5c983cb156100c6000841925fe365c71a8ce726de355a00ac4c309165032002c403000a062c00a80310d82176c331800523020454252801725fe1004000803d0dc219cc37586ed01e614cc29792d711260ecc0129172822b1c9448540f38e7a0ee4036d4ff0b490056360806d000a1cf43ba801509024e9404493690ca101f612786f7174901ee1dd85a480db1c9400a4065a1ce0ef48894015802a067c0328015000a1b0439e87750b4a0fdc0c58a5880cb005400286c10e7a1dd41fb871100ca14cc0a887530cc219bca2794fe80cb1b0400a80050e7a1dd42e080150d82001439e87750e220fdc3a992150d7d016617e81fc802b1d6c00283a7076e0fdc1d9818b0326064401887290e1615741c9948f002a166c2829413220e16f40b281750cce120c33d866f0922103c0db94ab086200d401285372696075c30382bb0d4e191c02c4015800a0fdc0c5805f291e1cf41d383b7076600c40c987e903221ca42af870b0aba162c28c85a5092a0054332866d0cee19e437488e503e2130489d8c950f9a1f4c41987b9109221e403281ad0a6e181c03682d905a20aec04782f7228a079431d84091c6e39249bc8e2a80db249c70493491c0901966ac8d4b0d8634f200ac495074e0edc3f4870b0aba1c6c00a81b7295614b40998537034a1bc49a5882f0426131c01282fb03ae0aec02c807d00ca1e9c26d877b1026050c8b8853b101e22ac3618129064a3f72032c8d7037e45cc3e7804f009a000c5f780ad1ce1016641787e900b218540d383c7037e1f3c3e98bef066e1e7c16380f30c6e45c200ac05f074e1fa4385855d0e3614640d685290a5e440409c806d09720054191889103ca0094032807d03aa1ebc0df804f0096000c3e78e591eae2fbc9ac40658fd223143f080f500c9005609c87e900f643fc2f788fd002901b609c83b70e360bdc45a87790ff203d408a806d037e45cc3e687d10fa61ee409281af08d611740e89042806300140c58030834f399c4258fa2833f1b04782417189422ed20b2c5bd08dd04a60a18296822b1c6c13c410f8d0e153a07cc3b7053503de112929281e711ac46f40858baa0212075c643021d039e02884b081c71a1425440d78072)) (q (ReplayFast.packedGroup 6 0x1be045843080c31b84396403781ba08cc01b4043812e2c6201bc2710f3209ea016d0831fea417c742868920f5007e13880b2803b005c54292bb1a06092c671400d803a003400084190cc61cfc25580190332066c016801f11f23f6c1b8839109b2046c008847f1bf236046fa8d4105863592016c001007a176c2ef80b9061a02d46c98e391ae20e4426c80170292119408c8d4f04fe4ca49a2851f0646088c711821d071201aa00fc0630b8600da00ec4a1001b018400e800d003e15a40cc83290449007e0b5801d805a0274318801d0332046c006858507d2007c0514037837206d41ed8328805b00740068199033600b4037907520e63edc0a4809d05fa04740e187d1101a028c5da80bb006e1c6c1b7876f209e31d41ac8323044608cc194808f2056010c3264037806e1dd2051c19b033200349d593dd01da0ca204ec00d003a0664221819a80df00b400e8199001a11fc17e84610e360dbc0378fd7214a416c0a481c30f9a1f443dc880d18ea0d641918229046e0ca480b90a721ba0fc2037c00d003a066c016847f08c20dbc3b7806f176a3b7c25c80b70732327c6378c970d4a028c1bd85750e9652fc44e406f8b0a160c9d582ef092609847c480bf21ce0b74a57402d803a066c0cc800d016a02e4317832907b606e406780f9029a0ce416b401f883612fc23d401d82da18c400f82fd003a003404e802d20ea41cc7db877502921c6c1b7904f03861f44406885506b201bc2888554805b056c00e801f005a027417e816d001a118438d836f02d2028c7eb90a520b6070c0a487d1101a31d41ac8323045208dc1179017214e3ff486e90db23fe439a051c46106de3e3c76f84b90732327c051811d09162d041ed923f286e12c41a390e7039e0f0c22340a3a49212a204ec76f08c200de019821306b64332016c01f05fa00740b6800d176a41d47eb90a508c2052438d836f20b6070c3e8880d06b231d41148233046e08bc19190172092429c7fe90db1f7652c416d863d0475007e0b6801f0f1200b437f8c9e805b1bfc8d1401f803a11fc006907520e63edc0b381c30fa2215423f813908de143c28990671e0e047c890818102a600b47a88e83209e179401b80db272e41ac9479078803b05b431880a3003a05b4006809d097248a4006809d003e02f40ce811d07a61a840b3815b015e313c3b780e10b1e0a6c9c18b3507b612fca1b834f07864f12070c25518a2327c6378c9717ea32241e586b309121a7ca5a40af84aa309c9d48c1507961d1444e86b517b5028e00e816d001a2ed4318809d85fa3f5c85281490386040c3e8871b06de203407c905b06a60d641918229045e405c7dd8ffc803b059c134816d02b6003404e8495017a48a40ce811f026e007414580af01463ed41e88e808147007c25181390b1e521c638401d87ae00747db83d11d0500762248931003a128a04ec16d001a2ed405186f7013a02bc8388fb50292070c3e8885501c241a49ad80fb20ca44842328f4f0a3a049a070c51b08be154a057c7890516048c057409d989e2ed40ad80e10ede13e404e90a0814705b40ad800d014618c4070d0751f6e120c0708497043e0b5407c84f910c61c9c3ba40e183861f4c3ff82690d820b8c81580e1059e1bfc25140a3815e028c145878902470e5c14b40a382463f5c852814903861f4442a81610eea1c6c2aa91ab08da117c84a90a72136028c31990ba82c3070c3e987ff0fa221540a482690d820b8c82480e11e3e0b3c03784a30de61552091d0e9041a120c1cb8bc118de121c2be8785113e22145fa4103849e1bcc0d740fb88e2247a057cc5116f20e5c575409d8c962b641cb9462801b0034030c765270a514c12740458e062b7a006c00d0b85007637e8448801b00742d3857102ee02bc0b681990336059404e832901f6046c08e803306de01141778123092a123485f82a12952097c2858f89006a183c12290b1039607b40e7808f097a116431e867f001a53ec162810311aa327a006c0330e360b6494882e704f20bec00680610df6131c3eb91631915048e03181b307be3eec1fe84f9040a0034325946302460e647be8fb51e9e0734826412394821a3452b40fb88fe3df48388fb51e9e05240e180fb0f9a1ee43e2812302c6058475e81b120c20f248fc409d83360f6c04e84b1091a07c20b2c16d033606640bb80b502ca06fc08d803306de106c177858703d20ad20dfc16d033205949de819b015e05dc399801d00660d8c194929103660fec194820b252215c41fe81be839b150480741bf808a13e410281bf20da3dfc76490451fa2427c7b1800d08920df402486cb1f76152c40441bf8dfe2b620b2c16d0655053616a83d9096102be057816d029a027424680ec829b05dc3b7803281db066c031819907b602740d9849322424fbc1ad8406815f05dc0b6876f065600ca00ec01d02ee170a00ec01d0b85010e1ef86bc803b113c0cc80ed0652066c05485a700661dbc13e80af02360dbc1778043091a42fc05b825f0a163e2401a860f041e07b425e867f003a101c1628103193e1bf46134103a9221d0c44e883103ba059200ec3c507be0bec26184c70e721d1c5c58c99154e2d0c489801c8087010c03181b3078a0f7ca488749037e227444c8831102a040c15b82b906fe164c520410394b62fd45e08fef154902be13e81990652) (ReplayFast.packedGroup 6 0xbbc007814b00c21dc400084190cea1bb42ec86630bbe00fc0c7829323e60c6415b837d117a250c481950d2a4a0bfca8f420f8322003e007800b00c21bb418d92d3103e1dc40a9c5d915e21c0456f400f80161dc4166800b0e7a01841e78403001d02066c68e3b15b1003e00586ed063a0adc07282ef0ee20bec4e486ff1205002e00581530712003c04088a4841b35d4a9595210c110206007800b031a19d4376838f0ee2198c39f8727041a4bec04080010bb237e46fd8da11bfe143c6a1420d8cea063497d866321f9003e005800f031e4bec0c882950e4e10141a6836501fa04fc10640fd81fa083a106c15d056a0dc411d820c841f1b84375805306520ec4140820e81a7333c1b38cd081030dbc23f400f80164bec0a98771000210642ec86630bb6177c2ee800f030603fc9fe82fd06be4a6c06988f90e7e06040d284a1006a2ed40488e2f1b5e338c6fd8dc3093a0202069c00b030a003e0058771000210643398663001e1304069917503360c4c073d121027e0f0c0008d931c5e35c4671849d26e5034e3b2800b25f6003c39387710322031c00b82950cea1bb41c782ef06de0d343b7840508fe26ec1a98356818f0a5400085d9059d003e3b880010832031c6c88d8d001e23e495e8d92818f0bbc00592fb0ee2000401e84190bb2198c00b8727001e23e48ba818d0e7e2ed471c8daf1c86052411885e3136e45ca007c18f00170004172800b018e095c39382d71b22343416d8d931b2e119416e81a109ca039c6668d7719da4be411580d3001d0b760008d9108ca1c6c0ae8d3306e215446c442d784ae10040ce82570ee2031c39382d7048608641a742d78016031c17281a102ba0dc411d872712c6005c000803d069a47048b94257880a1c9c12b80c70312000420c86750bb2198c0c58293048622ba158c0010bb2335c6d0865b1bfd095e20282e50016031c00b818b0e4e0624000803d0cea17643318293048622b4158834d0782057415a8371047645ca06ec0171af20374666420da382000401e84190bb222bc0a7c01722e5031e00582e50ee21c6c18b82d7041a065c3b280ef22ea005c00084190bb62ed446e80c71fb604340a784e504ae01ac1408001007a258c11d92630a1e464216bc77105ba06541a68365074e0fccaa0875b05b20b5a18bc71b0656000216ec7710e3619d4376866303260e3c18b876506de323487e847e80171dc4000841905de002c47c839f069e0b741108ba507af143c28b8d26869f00042ec81a509421c6c331818715961cfc07a8bb5069e38e21e8c20d07871d945da400b8ee2002c1cf416f8fce062404e400b86de1d9400084190ce61764331818b031213040058545034a05bc23f406d80021064339866300d90e7e3b8871b0cea1bb41cf876506de0ffc1b283f9071e1d6c16b831705b20b5423f40b380024c740598d6c873f0bbc87680e50e4e0d3497a877113760bea121c0010832198c2ef824323c1039600b8d8d01ca35e21c4c36f27f90dfe00085d9128225cc210899e847708ec000437d800200f43c5917317de36346ad92d919990dde00084191b02547c66b93731ac90d8e2dc832886af000401e81c922e61f3c1138bef19a6374c03f8d6086a736040a48df880170bbc38d80011bf237dc66b800b1a350d3e8d88d288657364468692f11ab50c5e0008df91a364bc46b242fb85ca1c6c000803d22e245cc42b8d9105b646aa17acd77045235f215bc2b729c208b46cf413f886604fa0a5c14b09663642024c04f009233f2177c00108c6119471642e59a120e7a16ec71b000238e47178d290016338a16dc00108324b4216bc71b0002382c68e92f11acd01b639e806c859f35d46c08ccd0d12365a166c0610587491425b8306857312d4647414b829605246be42b7a9c2372209fcd91027e34ca15ac04d009634e2158d2f5046a08b4a9a8c291b61089e11682271b350a6e2b2800c852f17dc4d040c386b6030a145c24f1372184c4de42798cd6198c13c428980f201dc5f940f79aee34cc0088001007a4b5c3c687eb2a7e03da09ec2891afa04f469942898276051c69f427f85ea042a13ec6e505d20422094c12916e509e629981ff0ad909de22e8445240213a210ac08b011a0dda043c0870429098625a84f884bf12d495f421f843e40a2125c751080d08ee22d84651c4108ce18b8bd6843f239c836421d8f3635e2109c23704623f9a0a1c143028e1a020a1cfaf02863b8a093cab9024e2a0a107caed0a7908360008d291ae24bc471c41bb82660f6c0dd41bf809e01240df8ec51d523b0c4ee8ec68417138c234820a83ef1c640fb420b88c611ac84942058abe157404741f78266498489d402d805a191430a41f187f6017a0ecc2810139073637b8c3c837f013c0248eb6837b11a42a940418d4201020d7c989130e18fa0bfc60f256105de359825110bd04661ea811882cf190495884790e59059635794cc82c71a1c163825104ed058646893e8820b06ec08281b8829b053c08441378dfa1bcc5b84129988210bc596412794f210bc55a412596423012091c1f507cd04660bf81bd0851040e5d28bdb183e137c26a40e3890a038a07dd1f7256103b637f86fb15e103861ea83aa81b70f2c09291d0817f165485a83c6815f16a45f840a38252327a01cc03924320b3204ec00108321df204bc24303ed)))) (q (q (q (ReplayFast.packedGroup 6 0x175447b84950e3600f42ed85df0bba005c0738fdb0332068411e820100aa00d40ba80f511ba456c3558589113a119c43686390bfa23ac2708d18847b005c0008419004a0ad411e41a582ba01640058001083219d437686630bbe06942e784b50526018439282b9063247843b784b68573002c392805900c219d4331815d034a12d41498001083217642ef81fd004a031c15c912105860b36033828125ad0b0e14081d4857301640ae920b02ba069425a805901ba018400587250002106401285df0cea198c14985d903fa207c06380e70b9e08e411e429f8dc21bac2d38789177e006211ec001007a176456f949f15e106960ae80590002106437681a5047a00fc18d423d834a057404e800b0e5608f405e8242847b016400084190dda00fc18f41a582ba02742ec85df034a02f40fe41a580c201640ae823d103e482c0d2423d8002106401f41a580021064030800b0e4a0094331866b0dbe174438d823915e6000420c92ff01ca00f425288eb034908e62ec89110df6241a103c6750cc60a3c00084190bb237ec6eb8e431b5e4d74403415d8ee2081c02c866302ba1cfc00587290ee21c9438d8001007a106437685df01ca4bfc11c823d05fa0c6414f946523c24bd403b82b90942066c5da8a851b2637ac97c88ea8573000401e806309424be45da8d9311d637aa14fc0e504d223a40c09175176a364c6eb8deb18ba23cc1698147247108f611c800b0e4a000420c92ff0cc6039402c815d0e7e1ca43b8803d004a4484a4a84a1176a364c9a28d4e8473198c005872500b2057439f87290ee21bb42ec85df063608f40fe81fb23ae08e413488e900021064376831b004a4bfc072803d033212840d08bb5027a0ad46eb8c5d224d08f602c86ed00161ca418d8771103e0a7a0aec77102ba081e3b784f882bb1d940ae419f8dda176418c82b7115a448415883550d8600c20aec00b0e4a000420c80590e521dc433986750cc6177c0ae8185031e1694149819f23c2441c316419f8dda1bac37083b9259a000420c92ff01ca00f418c82b7018e448409e92d722e50636000803d0479057602c86ed00161ca418d87710dc21bac2ec85df0bba16940ae81fd03f6475c47480b50c5a05ec08685330771057600580590e521dc400084190e4a1bb418d802525fe198c33586df01ca19d4147818d0aba067c04080e702b9067e2d28059040e067c0ca415d81ca000401e85db0bba018c228815c853f00042ec8adf28ae2b4a0c6cc3b040e018c04080e7031908d6a908d74841f09ac1388cce840f177c2ee85a502f606520c3c019033105c6890832903560d1a02cc4030ee201640058005040d019e00b813d04ad0166033800b00b211f43b8820f000a30ec2b38151046a1d8c0c38170846b002c002877100b211f4107856702a230ec86881870051081e1038058830f000420c88f7030e3f6c0864067841e176c2ee800b000a536c000803d1b26388c00b804f08b61ca43928deb29b2390a02cc059041e1dc40058001083223e40028765187605c202cc0670002106497f80e5041e176c2ee800b000a536c38d803d0bb2177c6c98e231bae3174721804f046a1ca46f5814722e20a7c607880f1b5e09a402c8358841f064410740058ab20012107c403032603742ed85dd0016083c2e7800529b61c940ea847d00c2000420c85d90bbe07141db802503fa22bc073856702a24b5c12b42458002106437086eb0dce17642ef8c0103c108f6073917281031bb418e8080841f100c00084190ce6198ca7f819301ca019c2ed85dd001601842e8800529b617642ef81c5076e00940fe88af041e013c71494d72a62251a107c0e7037b000420c92ff0fbd06966f28dc90d8637ba0c6c5db0bba536c000803d02bb01248b940e78282051c68c40678e4a002a030c7290015003e24e8ce68017000420c85d90cc6177c2ee8771001601840a5800f01ce03fc5428067031a0c1c0ae873f11f206940c0817b072203545da80911b2638bc67191a126b106363768089048a0c649fe415d81ce061400740e7801e002c03087710dda019c18d92d3103e241400c4067801e002c3b8818b00c20b0c00084190bb223e40d28018801f003c3b8800b0599003e0079175001601843b880010832176433185df05de23e4073843f08ea037c033873f03362ed492d8d931bd636bc00b869681cf1dc400085d9001e106447c81a522ea002c0a5871b0cc60394033873f176a38e46c98e2f0eb6072400687d10a3221540de406780ce0ecc00787710002106447c819722ea039a033c771001e000420c88f922ea1c6c0c683d0801f002c0a58061000200f4376800f041e019c18382a705720224111823f048a037418c9121023e057415a80f506e208ec8b887bf04ae34cc11e8d9084af1f7c00040df8092284c3ea40678cea1bb4107838f001e002c0a580610ee217642ef818f00ce47cc18c876508fe0dda033c7710016003c1078257031e018436c92c10296151408d83b11426037c03382f5142609a433a86ed071e07243e7875b07fa0b545f7927305b202cc66c40df8016018412b843f08ea1b64960800f041e063c2a2811b0762284c3ea826905de052c00082cf1b1a333406f930a859f002c0308257087e11d436c92c1001e083c0c7854502360ec450987d50002052c01e80171015095e005820f01ca) (ReplayFast.packedGroup 6 0x198c36f877500920c7c121889729890126001800b0cc619ac03486df0eea007c255819507f619d4646828f298a01dc41482bb25220122034c01f0006002c37684eb02de01a418d92d300ff207c43740698016176c2ec86490006007c255875f00d20d6c0194069803e065400585db0bb2000c25588650cea198c9698215051e01fc0318069025e01da03fc6750cc60a3c024c47f01d1007e0018001083217642ef801f0326037403f8281076e0ecc20081fd115e000420c8025010a4b5c0d68048810b08ec0c6407f8e7a002c33586630dbe01b4039c5bf0ee9007e001800b09d60bbc036857f03260f3c3f482e508020adc0058c4f12f20df2001c5d30ba2167c177800b000217642ed8073000606440c2801f00e2101403f8d8d199a031c6ad8d97093a4dc404a87dd04d2492a03fc14b00e20bbc376801703921f3c1fe8bef103a0ddc03f9371063244840d98a13028602ac1be407f84d2151405982fd199633641bd839c80e3002c3de403788120d8a016c0c7000210642ec951f06a602144a38070803f000c0c884ab030a01cc2cf85a100161764496801f005a33346c08d5b117235e401b8d7c805b052c33a86630526039417781c90f9e2fbc03f802d28ca1de41be804d19a236cc13d8d5e805b052c331866b0dbe19d414980e505de002c00084190bb2176c2ef912103fa0094018813106fa0584229819f072e22da00fc6630cd624b436f86750526000420c85d925f622b445780b70b8e1d841fd81b709ca448415d82fd018600b40e187cf17de1f6c00f80d282630bbc00585d9027e00c41be82ab13ad03d6113864f1b39000e039800301dd003e0078e348007100c00140ab801600042ec804d1b8e36d46cd89dd1b81000e0c582e500e60bbc00084190bb2177c07283b3076e07f4200892d0ee60adc45780d501ea072400194d11ff21f3c5f780ad015609b4a9240f58002029c71a8d2d19ce074c6b940a7801617642ed92e9014d01ce00580010dda17642ed85df0326063c039922524b60c7c3b98405103e114c71e8d971a5a005c28a802680e716842cf8193031e06242e384ab00161bb42ec85df125a1dcc039806301d203d418d81fd103e114ca37849e81eb0fec0dc407381ca063c172818903260bbc33a866304d202d41478391021a4cac07a806b00e604c40d584068263063c0c983fb191a0bf409881470f3a34340a7c3a91b05051e000803d22e6071c0268d12826336040e38d1a80e7039417282ef000200f403992f922e503de121831a81d300046c08df91a36359467b851504350356000803d029d02de04e800b000210642ec85db2a3e02146ff87dd178d029e00585d90bb630ca039c21d05ca0bbc00585d911720b6c0d78d7880cf19cc33a806189b206b40534059850e0dfa028c49d06f628d2023c6ed0636151404e80010832372c68d8da119ae547c1418ddc803b143c1c0401b87ae0002005c00b0036007403980470dba175465f4047803601843768059016e0c649b882690bb2177c92d800b0e4a007402a814300ae0754023805300a2019c36a40b7803601840058725003a01540a1805700a604f493b80b703aa050c09e8d7d01ee35d205bc05703aa000401e804700a600448b94085800236842f18dfe803b002c392806100360164000803d083219cc37685d90cc6177c3b8808502aa02dc39f80e90632496c1209371098a0d0c13492ff0942066c5da8a851b26390c6f58d03003a03540a382370fe103a60058771003604c400d80b7010a002c250927700b2198c39f87710e4a0184000841911f24bfc01e9121176a00446c98d4f0fee4d1205bc00b010a05543b8872500c2006c02c871b0002106433a86ed030a0e3c0c780b706323e3c120937107620d0c50980e925fe0814247817101be2f443ad83fd05aa0b64478415da2e6050e0a18237045636d20a1cdef0452371a05bc0850016448400d8771031e02dc098c0f10dba32fa038c0011bfe335c6b2846700e102de00d806117a227dc15a927700161c948e0813d002201640de80c680ff00046fb8cd700fe3592042c059030e006c0058059016e021425a80ef8032065205bc061003621a402c881f0dda1dc400587250002106437086750cc6176c2ef92ff016e1cfc47c84a103320fbc0ce830d034209a46548daf0286370c0088330816f000420c86730cc603bc2608061003621a402c881f0dda0c743b8875b016e166c03b839101ea04c406286930b8636546958017038d03be3b2800b0e4a000420c92ff00c2006c4348059103e1dc438d86e10dd61bb42ef85dd0b4a05ec1dc92cd01be1dbc376831d000200f456c80811bca36a400b822f11d501de05b81890219006e02c86ed02ba0694030801b06360c6400084190bb2177c10c8fdb023607e403b8390803705740d285d90bbe08f40d280010832057447b8175030245d4005872511f2175402c86630e7e19d414782071dbe08d40308175034a0574000841911f223dc077800b0cc601647ed84d90e4a081c0c09175004a175439f85db27ae237400d824d0402101c3ad83c5018a162423382cc82eb06940ae85d90bbe05d411ec21903f905d6000841900c2002c392802500b2069438d820702ea34346be8d810a2e0c020bac05902ba0694331873f00c2000420c800b0e4a00943ad80c5080e0f1440f820711f2)) (q (ReplayFast.packedGroup 6 0xc005803d0cd6176c2ef83fb0ea61dd42d18063010a0afc97993d3108e258c4708bfe80130064001802508020adc0c9802d003e000420c85d9115e03740c586730dd6516c005807b092a07640ea8c4f01ce000447782ad0166222c0048e5e804b177c00f85d903fa0bf4016806525ea0914200819301ba062c33980190dd6516c001873d001616949108495029607640ea87d5004a356c6868d9105b6035a012c00b189e1e54477401f8802064c0c5867300321baca2d8663005a000c39e800108321b8433a86e70bb209a41de829103c2444c01280dd0016000420c85a5244212540a581d903aa1f544448ff9003d00b600c8003001617642ed85df0bba1924275802d095601840ca817b0ed21bb42ef85d90cea198c14991f3063e065400585db0c921b04000803d007e011c40f82b70ebe0a7c6ca8dd91c66029411c80e708c6303a030c02d0032000c37086eb0cea1bb42ec85df03120ee403091f300cf0b7c44b85a480c3002c2ed85d90c921da401686ed063e0064255800b09d6000c01f881f0006054a01fc6750cc60a3c072800b000200f420c85d90bb612b443282e5010211d4627897910164bb2016c00b09d6006400186730dd6516c0364019803200b4153828103aa037c001800b00ee00fc588818f030a052c36e806126e209a416a84f92a1e019c24a81430022222412b8ccc80c30064001802d00ee00fc0c782a70322031c00b86ed0632002c588814b0502075406f8001007a44845e88090807f01dc00c802d054e0a040ea80df0016071443484030dba207c2298d971bde36c400b822f031900b600c800300161bb403084ab005a0b7c9b8807706321d5c03f912117a200ca016c0610032000c0058001083201dc03f803f005a4dc417180730b4900b600084190006006403084ab00ee01fc01f8185031e01c4005843d007a031c00b802d259a159406f853317a204f4048c9f702b900b614a86ed063211fc6ff8213005900e66ff8d971bde36c46968d73002e039c117803880ff002c3768869063601fa03bc405003101862018018803f33346658cc7002e1e4200cc0030032007c0c78191030a168c03080ab09560b7c2ec85df00a2101c01881fd023606c41d840318cc619ac36f86ed0bb222b405b8319056e083c890804900610146331866b0dbe00042ec92fb115a02dc10783fb0092383c71a8ce700a235ca030c069003d012600585d90bb6182415e88bf14c1007e00c80030016000420c866b0ce6198c0c2801f1622159498d803f03fe16942dd8774803f00640c780dd003e19d43318293030a12ac001800b000200f42ec85df0bba018403b82810476034c0a580490d8203a40fe81f921ce0bf408d808d04461f5401a83b10f16024427d8bef092a02b46708ce7067a3352074c6750cc60a4c000803d0832176445682b70562083c3049127009e4032069c0030032007c0c784ab030a018403b80dd0bb24bec01488ad11e60a044b1823b030a063c12b813f081203f203bc00b000210643358663007e1b7c02486630cd61b7c33a82930016176497d8029115a02dc479820f0eea1d440698077029235bc71687a11c15034e00588cf0de6232a030c00b0bb2176c32486d70cea198c0c782930bbe17648f9800b0bb6192430781850dda01840a58319056e01dc02684070ebe0f14062858904721c0c4e840618016176c2ec86630cea063c14981850ce6219423a8963010201dc030813e8103177c2ec91f301ea0ccc1ad8081045a11fc6e5408188fe368203bc2ef01ba0df2014c6750cc60a3c00084190bb2083200fc1910033007c3b480030016006400f807729ca0b7c2ef85d9244207e490a85650b4600a407792cd0016176c2ec864903aa4b5c008818900c607c415b818d010101de1dd801e80871bb42ec85df01ee07f200fc019000601dc331866b003e1b7c0ff804304be03ba03bc019003e010c001800b0092034c00580030032010c024815701d201dc0b7819481d311f42b740778cea198c021828f0032002c00187750ea253940c4807706c1034e12188e9016a0624a72810c808717642ef8043076e27f2021c01f000600642008193259a07540058001083219ac33a85d90cc60adc14888af00861b7c13c82cc80870fdc0058001083219cc331877500863c14a7f40b3a5be063421b897c8087002c3358565250601ea00fc00300160064240922117e5006600f800b00021bb42ec85db0bbe0b9402182df00320c6c0fe881f056e1da4324809508a6005c71e8d2d08ca145447d87948033010c2d18003003202ae3b484f88033007c02182df00d2168c335866305de1b7c1fd809500320216121866b0cea176c2ef819500c60afc9e9884725f2021204ac2db014e365a034c00b0bb2176c8da40438032198c33580690016000c00f804300921b7c140823b00021064376831b004a17642ef8195096a025403181fd037e207c0558d911a1a365c1048d748157005c0c640958006002c00f804300920654331866b00d21b7c376831b0bb2177c89881fb011a097a024c24b0ee9010e00c806905ca007c001819507f6012414084b50476258c27c80430486323413480b505fa4cac97a80851b0234340a78d5a80871b0433a8663051e018c8c38847010a35e46ad8d83008633b2042c2e501a90126001801f00d2002c33586750dda) (ReplayFast.packedGroup 6 0x2e7201bc03f0b1600dc37e86a502be454c3b88bd920c6044a023c3bf04220d2201bc58b0b3e171c01e803f0dfa00da021c6330d3617aa01bd1530ee200dc58e842f17b900fe3b8801a807b05ac11283a707aa434c070944280730ca418d403796ea454c5b1403195262012016c6fd0df630b2000c00104f900a6000814c804f000408440258002041a011c00106110086000830a803f0004080401d80021bc200dc6f30dfa310a00cc6a50d5632d200bc1cd0cb9004642c8cbc801f500c32e400b86b6490a004c3ed03a1000e0458002800f1bcc0d34003811a0eba000c00100160e0c127400180161b84375800f003200042e4801a8003002c144805700a600042ec83a3003e000c278801706fe2084003859308421d9c4f140078046008400585d907ca263c30989828007007c001800b0512015c02a805300021064370866b0012001c47b806b0022029c3d5850f24c6180a008c1d50022000401e8e3d1aae0074714401f8746002c144805700aa014c00185db1c86370c7118415052d0066005800f0dc21bac00c85cb00372efc61140198006000420c88f900160a2402b81d500a6004402a803d07460dfc20a80170442126c0358e2d1c3e00746a4401780ae014c005828907460dfc41080550bb625344a480190a9a498a007c76b001e175400785db0bba026c0018001083223e400b892d0036007c33986eb0b021dcc012401f8ce61bac00185810002106447c8e351c52391c24d84cd121d006e2e5800e802f000c00785db0bba364c00b801b0b96026c0018e3f1c86000471784630cd6198c711840b099a007c36086df09d209dc42185f70f46370ca878a1305320324681401f800638bc2668e430002106447c800b0bb2176c0b0801f0fba4ba421086f317f9007e000840b0016176432e82770c262fea00dc001000638bc231800b007a17642ed95290902375c4328bf31bd608fc6e1804d0551003e3b9800e8033002c2ec85db174d003e00d82810036173400c800f0006000420c86730bb2198c2ee801f27e63f6c0c084d927b9007e33986eb0006160400585db0bb2192400080251c7a143c00f401b8032002c2ed85d90c92000c000841911f2006c01380251c7a38d4287849b175a1bcc5d54027800619cc2ed85dd21ca115a00dc0030002106447c80190016176c2ec8649094200946cb8e3d1c6a38a400d850f0292126c20585192555009600585d90bb6058405382ab0b26163c5db401b8002106497f800311f2176c6cb8e3d1c6a38a400b850f0936102c5d48ba30846110441288450415006600c85cd0502000c71f800b0bb617643248e431c721b84375853d1c46146c26e40198006002c2ed85d90c92390c3b080c51b2638e40a4800108ca003c20c88f90bae0aac2d3801b1a9e0064025843b01aa186c1158c6d1941006e001912105fa005c01b8deb190a189200cc0030016176c2ec86491c861b843758543082a4c02007c00b0bb61764324800105ca003c00d80a71c7a00642e68e47050238a400f840b0a361254955401f9c8e19cc37580030b0238f4370853d1c52146c5d18c090b22304a00cc00b0bb617643248003001e006c0538d2d012a005c000841911f238d424d8bab0df2009a007c00b0bb617643248003000238e47218d290a2a029a004c05300ae002c14483a306fe20842ec8009000d000e001800f001601d403c856f0006003c005828900ae014c2ec85db0746266c1458820801f000c02b805300161b84375859f0b8e2efc611805880131eac15589de800f0e8c005828900ae014c2ec85db134627644f882bd1041000e00586ed0bb2176c0018019000e007c0c78191030a002416f85a326e2489400784050dba0c6419b91212185003e3b4800b00021154007807c80130064370801f0006002c3358009000e063c01240098dba002200fc01f05be001c001800b0052168c0c78191030a12ac0168b110ed2002c00085d9049e1bdc22a8c2100fa29244bc8c1d1bb6365c71e82c9083a052406a402d81ba002c00084190cd6176433185df0dbe4bfc028803123c2439c1119221029626ec1be402980d2007e00f80070032000c0058001007a106437086eb0cea176433185df01ba06440c28293004a2c44014802d25f647840fe90e7080e052c111811b07620a040ea853d0faa06ac3c7927b0fa20724290402d8cea198c149800b0bb222b4158820f049e1bdc5244029803e009400584ea804b1bb437580190dc2001c0c283b9000602742d2401f831e001e00f80ef0806001a00fc003000e17642ef925b0326007c40f86ed063e054a00fc405000d002690d8774800f000401e86750bb2198c0168009003e0a4c06e8043005222b4158820f0c12001c23384af0092178c3608ccf1a220b4c0a087fb0f26303a003c20f000236c46968ce724b208b400381410db6107c2ff401f801200b400c80030dc21bac33a86ed003e010c16f8189112e0ee42d2401f805a007c37680090032000c370866b0dd6198c0c483b9004a207c33a8663051e1bb418d800b000210642f484531bb637fc6d8803904d622c200fc009005a006400186e10dd619d437681890772007c0338042803f1bb437580190dc206241dc802d000619ac331801f004b1b7c25a87690b49007e0018261005a000420c85e9001200a400b86750cc60a3c00c86e10312))) (q (q (ReplayFast.packedGroup 6 0x2a920e6c04518c107260228b54838f011465541c5808a300a0dfc045156106f60228cc0836301145c941af808a31ea0d6c045196906ae0228b12834f011451341a5808a2e820d0c0451511067e0228bba832b011458d4193808a2b520c8c04516c1063e0228a42831b011452d418b808a28f20c4c04514cd061e0228bca830b01145c64183808a31020c0c045165905fe0228c2e82fb011461e417b808a30da0bac045182505ce0228ae682e30114527416f808a2dca0b4c04517bd05860228a310dfa28b2027c3290365012e027804b0a4d009e0a8802682bb09443f7849902c5055612887f50d16132c152407f8b5e01fa0a2c5ad0289054e2ab855b0109053e1ad82e90e2e0f64a05414da9fa33020a5c16927f1051e9fb86a1017a027406480ac81433e3c050413b830604ea077c0ef0c110516a22889d22ed00e617681e68003000401c414382862d2c37e8b2482871dac59d414186da0dac042413f848e15ca037c6c100dd04f61799478827706140064049827201242c6812882731644098c59301a904a60948326825f023c20341238aee223c39d86550cae201206ec0dd146d04662858416821302f40844013a45a004a069c3dd01a500063748000804b1cd4012411581de32ca086ca2f07362aea084c6a1010e0e149014011802232e2024c04901a9041e35486a31559040e05e828d0a92511c23b808c820303fc0cd407987960b1c03c40fda2e6052409d852481ef011464f40f5808a2f5a077c7030bc209cc57440038d82000a074c5752165039e13381730719039620c817e81bf29fc06f86f314fe1dc454040df8ed62a0a064c25927d9007e00f811e80871c2402140c78192031c5d540c981921bcc5d640dd945a10bc52640d58192035206bc7730061035660d80c7022d034e389948081931dac01940c78ee200ca018c5c70ba61744001c003006100de0018036818b000c13140478006011a028c00300a10036001800c816f000c15140b380060c92056c003278902ae00188da814f000c22340a580061092050c00307e9027600183ea8137000c1f0409580060f4a048c003077d023e00183b4811b000c170408780060e9201ac00300690216001808e81030484197407f8d4a245203cc6052279000e03c800300f71bf4019400380f201ec4e5875700f21c6c6278003132d01ee03d80790eb901ee4e5807980f61dc403c407d876e1f2203dc76b0de61bdc4c94079931e1dac37e8a08808b1dac02240778766030a03acb9316160e54533407382fa45ac58740318062175a038c7c726990016002862c80db01b460b859318ed01b62c8918a806f171401b406b823e0662034c24f009b1bdc019404580661bdc3ae403380060134613400380d604e40018b6902d600cc8698a48806701a40198a9100d6000c5b4916516460f34359874b113a096c0228c1c80d7000c1758b6880d3169c039800302322da2022c033152209440018b6912f6109c60a93a9299a2e942d1869d008900ce001916d16d1000e1bc807115be01d461080031646013461380330d4a1d946128737149201a4347806c80d30134001837900661d946128a9100da013461380751842000c591865f113a21b4352837900661d946128737149201c456f8f5f0246183c9d1404d8eb601a4127400380e22b7c174807518424ea41ad948507b60ecc20382c500060134435875b0402309c0ee892911020f2c89b8a910bf601da026cc0b18424ea44bd806b184e0a6c3ba86a503ba167443e81451829000e0388adf06b60ba4a4283b307b6101c03a8c2112f6183c03c8003049e01ac30b861f05361dd460f8c1d0b461cbc19d91ed0eee1934903400380f2183c0388adf06b60ba4a4283b301860f6c203824106ba01346058075184221ac38694370eb6439c86885b50ace309c17392350006040a03cc07115be0d6c174948507660f6c20382c5181601d461080f924622a4460e82550c3e093c435875b0402309c5ed83cb28fd01de10b8c1e80eb1dbc40d86f3049d01ce60a85ad17b501c635c87650df2093a036c6fb183901ae12786f700d31d5ca6140678d0a4a22023c559008d01965d780650ed62eca032c6fd1745018638b827e80b350542cb850d0fe6047ca52405785d2461202ac2ed2839014e8e785ab219d014612e829c809b0ecc00540378ee600c63b080370062165c2d08c1b0ee2012637b8c7c806301342d08037006230f402490630e0a2c2a024c04d0b4200dc0188c3d00922e4c2cf8bd3198231842d5861d10ba1e14426889f0b2a2ac43b8800f180604442919455196901362d08031006e162c6608049022a2282018c0370b2e16842cf858b00a21a940298031008e013402a8bb317222e8202acbe7060900c602983db006216e40dd836902661c64a0880a10dde0efc29f8349010e033a018c05307b6014402480370b2e167c2d0858b0ee200c402a8b6115122ecc5ea83cb0b5615342e3908480ab1a94243805517ce45ea02ac6a5100a2dec1e58a9c80632eb460984870061014e0288049006e16842cf80530ee208cc09285ad0609014e2d087710251014601b85a10ee20c9a026cbad0a12304a023c5b9008e0da201bc0370099011e377871902660fb4a568046809b165c3b881168093167c2e3803c806f00dc01fc6f30ee2197201bc03f006e162c2cf86fd22a6) (ReplayFast.packedGroup 6 0x13442658176819702e41ed83d507be0f8c1e280cb007f037c01f81270ee2074201fc6a503c60584217803f0ee22862065c3d5058e032c0c586fd146d032e05c83db058e05841ef842f01d21dc40c680e9017f1dc403d40b987c602e43b8807b01ed02e600d823c816f4f240fe401f803e065a00cc6c10031014e3608052801f079400740618d820182059c6c1297102be05b800e81571b0411d40818d821b4203ac6c10c9901663b7800e809f1db4007403d8ee6003a012c75f004900de1ea943f07aa05ac8b793c7074e039c1c6805900ea00dc2cf82a1070e033c0274037874e0e349e3916f219600f401b838703360ca41b04075a2de0e9c1ea816b00b2039c2dc8771034606e202cc1d10dfe29b201fc06b14350096a1981f3004900a61db81028027090c009401789220462007c017007e003a012c1df07c61d6c398916f02d643248b693c7074e0e3437782670346512c01280290975005e00b8032808b0f6c85e4031825a0562010c3db00ea16dc0b681b700420164a3a835b055d00860b683b7035205e2004c3db0b7206ec00481f70196054a00cc3d50e6a0bac9e390c922da05ac1d386e5071a00c40108407070e1b4400f40178dfa003e1058761037a1dc432e8045047e0f6c0e28761037a1dc432e8045047e006400b81af001e1224442889910b64a1ca0840458ec206f400c8771008a1d1c44d8803074e197401882eb22de45b41ea816b03da081404081c8808b1d840de916f22da07241e681be8033082c00b81af0ec206f42d681c4802f082ca50800f839a005c0de8019037e01140e4823922de06c4079859511322054007815b2255003e0e6820b008a07241ed8017037a08e400c81bf001e08048b781b1111a030403a81af0b2a226c4269125058a227407981b90366048419c81c50a4e209ca6f94f5099e062417b85cd04de3fd203ac5b7039d003e07081cd047201d40e68019037e01140e4819905d606c40be813f0b2a003c44d884d022101d63a08019037e01140e481ad0e2e0f6ca40820522de06c406d80bf072601d40ad805301561c0c0e340ab8c6a03eca07405380a60d9405980b901ae066a029c3db021604ac0554019808a07240e6819906b6053c0d6822d0cba05f42a680af037a087400c82af035e014c22081c4815f07340cc80450392053c0d6871305821d84a7580d3038a02bc09082010431038600b81bc808b01140b580e10333066410242398b5e0712022c323002e011432e822d8ee2082a088c1110389005e3ad801684331104356884e841f1d843ad806883db18340cd41e58ede1dcc03441cf82da06e2078c0f1039d076e36084fc81e303c403941cf845a01ca028c0510d9d01c6360821c80bb1b0406b405b80b60174038910883470cfc06741998e0a05f20c8c1f901ee0f240fe410d821a07f20bcc5970af650120b1c1cf0ede18cc32085e7279a023c11c415d8b7206da002c0052441055637e8a4c827f0ba443541238b56048a074c06b042e1bf4526806b83da01ac1638ab70d4a077409f8a770e6e037c16281550d82035c1ea8021080d01ae0aa81ed0d8201ac1fd80e901ae00860bc873502d64f1c0cc86e50dde0082074c15500d610140f6813f06a20914352816304a21b040aa8687043a035ca3a903302ba078410681e501d2220a0aec6a503c6057458b416383ba078c06f4155827e0e4c1d3824507661a9403986ff03c24f24106406b8d8207b413480d702aa0f5420386d107aa05e40b582eb00d5055609f81ed06a20914352815503c2078c58b4155848a1a940f6813f06a21b0406b8687227a227449487ef0fea20c430786c902ba0774106825110e250943c18883072a08040f3815b00e6066c054827503b63ee4305821127b2055410c415d8d4a1cdc09b40d781ae087209fc26903da083c8b782450d520b1c34386c100c201cc07881a302c604fc1e58191274e036c43e881702ba1b243fa8b3f24bd04fe8b7813e83471fb40c8813f8dfe0832078c39b072a0832030c3db06b60ba483183b300ee0d74203813f043a035c32684fd010a15ac0cd80f10bae068c03094e8848b07b400d81d8841f077437e8a9483e70e9c1a241ed8ec2093a0c8c3cb0d6649f20a8c20f0dfa3042061c0c70dfa0642005c69900160d74061811b03da07cc04e94a7014d0006194831b00020544a16424385e20e2a120c411014902be63580af189904c6a798131177104ee2da813a829b0c4418a4045808a0532094c045025101260228048802301140084107808a041a08ac0450229005e022801680eb011403a406d808a01b2092c045024908fe02294fc8033011400c400f808a003a119c0450465079602281e4824f011409340a3808a028a11ec045064d070602281c084770114a314239808a12c211bc04508fd001e022800681e701140794235808a2342117c04511a508b602288e2845701149d74229808a2ed2113c0450ac5089602291d8844701145f34221808a243210ec0450ee9086e0228a6e843301146574217808a29a2109c04517a908460228c04841f0114631420d808a2e5a105c045192d08260228c6e840f011463e4205808a2c2a0ffc045152d07f60228b4083f7011464841f9808a2e220f8c04518a1079e0228cb883c301145ac41dd808a2ad20ecc045198507560228bc083a701145fa41d1808a)) (q (ReplayFast.packedGroup 6 0x1b2002c00d0b16001411483bd017a1a840648017023a046c01480ad03de00fc0574017817a231a002c00d0b1608a405e88c7077a0dbc02a8f8f0212001435080bd010e131421a811d0052023418788970cf200740cd870b0055003601383bd0b160114a2f816d001a046c08e83bd0b6a159c010819b08e6015405a8017006901162c583bd2949004610780108087083c02e403f841e01c2019c20f00c100ae107813a804b083c094401f841e0122006c20f0019004e1078350800300043808032800301ec000400586de0ecc0fa8f5f01d60c84320811d010a02344e14001841e03dc3ac8005000202547af92310d1e01a4021860f03fa074438e81fa8003083c0c68001000a01a402c868700ee0ecc1ae82e906b603dc01f906328ee21ac0f882c502c644742b381d323de02ac03f4001841e063400283b301ee07f417581f903220704129824f00b20dbc3528687227a220c44e815b0fea20c401f8407058a24a4364860f002600040d980c129da074406680a10155004e420805f0abe1574060808f29da0742002c20f01ee00140fe80470d4a007c0c6802b004a45b489e81d1113a1fd4a1281fb074e0f540b580128057083c07b81f9046e013a00fc20f000a07f407b80470d4a1a6c0e990c9003e07e40ad865f0146227401583b7244d007e107800503fa011c07b90c903f2197c44e83b70d4a074c015819b0b16011400f915304110116418883b005e02ac3428067090a0394253402b906220ec34d80a9017a00bc05580e2800b083c02683d922de07e407b80470d4a01a41b2870d270e04f40fd80450e862274436883128da06343438253297e014c30780050d3200bc2bc81d2800b447438683650bda00ac002834080a7083c07b86a50bf21b1426481d2808b083c07b8225008a089a026c1d1041e45bc0fc804d049e1c341b280f70796011c352913d290e227444c8393046e1fd440a8167078e056ca3b913500a5011e02c8068807b086c16381a68043008401e930c804323d4010872900b90086394804702ae4d7c2b5847900b60d6c91a806500c6008403a842f0456050a03ac02d0dea0612010c06500422dc437e820c8043011c0ab856b03ae11e402d806500c64d7c91a835b017a0084304870101b900860238157273e016c031835b0766159447a935f0b960fec20280211256249c43183c907320782032c05b0766011c0ab939f0ad611e444a83fb21f1018e9af81570ad611e491a88f5005a08f202dc8f50226016c0ec86f90355016e089815726be4e7c023856b042a45bc0eb80bd0aca016c01084050802088c431800701e1016e2e58564808f23d40ab935f0e5215949cf856b08f2172c2028021008e016c0498113044600da023c35b05fa0084200840507f600bc02381050092027c10f81c30f9e2074031814d050a0a342f8892304e2182437d83a080c70bf403182691ebe00b41d0405b800e02fa02bc3bd0302015c0bf404f816e0632023c3ad007e50fa00fc53521ae11dc05e859b0e6605b4013920d0dc610d40378095003d00de10780f70ee208f2017c03703aa00bc01b876101e900be01780378dfa031a017c1d5006e00bc0ca877104261be40c992310dea061a01bc1a5004e067c244803d008e030c0c78253006e0194117917e808f00bc8b78194806f00bc0ca916f018600dc0d083cb007a00bc0ca813307b60574a44815b0077226440a912a806f00dc0178195008e001c1094037805e418c0ca402f864607543b88741042608cc37c82eb032500968b783a7001e0f14132816b21960eac012802b812e4f0a012c03b005e0f14012916d02d60eac01b838d0cd200ac2f68115079a07f201dc02522da05ac1e290cb075600ac01d84070e4e01c201dc08100ea013a017c3c504ca45b40b590cb07560e34334802b005e020403a93a10076013e35b82490366076ca35403b8bda03b2017c3c504ca00948b6816b21960eac01b838d0cd200ac203807106e60dd404b87270e5217b40178161079a03ba017c3c507160e341328097006e099c17c80350cf61bbc1bc82c7005e0e6c08683cd15f100be7cd90271ef23f84816805b029200ec118846d244645cc81280d1066a0212015c0190079009e2db8021a9420084052802b004e00bc9c6942e805f009c052802b0b2e00842eb816d036e06d494880cf0336065c04188370482013c1de803e804f00840b694b280431ccca268597282a1b8c01380210bad009e017809a80430084013402f805e008401e80b30269006e1cc8a4c80230d4400d80db03b200440f0810703ba083489e871d0406095444d860f046a1e0c4018f5f065a0c0c039401b81960d4400d8683227a227406b86fd16e230d454a86ff04aa059403980d3018d035e37e80d481a744f444e87f5186a103454a871d012a4ba2065c6fd165500b6379802c814f07ac05340bf8262081c109858d030502e61ef812e807f0f8c1e283df07aa0f6c05c80cb007e035c069888701be10bc05f815481a71a0c352913d113a20c4364803f0fea038451c94ed01a62d92070c771026d037e352816103c62c543b886f300d5035e1ed80d703fa06043b886f703c1035e1ea80d702de07e43b886f70419035e1e280b907c60f7c1ea83db019600fc21780db0ee2035a06dc06b042d035e352913d113a1fd492f8831031a1a1c36481d301a7) (q (ReplayFast.packedGroup 5 0x140ee83cb04aa08442448875296d00160018007000a085c0008027040e00443529229042200bc2d6914b03050016003806b00020064001820d04a600140f08009004e081c0088211091205140f380c522fe0542002c001004e000c00382070032083400886a50cbe2274002821704221224a5f40058022000400c8003000e083432f889910b60c8c0138207001601cc002912d0249002e00180070e0a060a004c001004e000c003820700221a14343802f042e00348a98210800f001c00c80030dee0092003c6f7000e0d2c191800300121be40bd817300161bd402b40098c2e0024008800302ea141c0b44009800e0d2c0008003002e00240ff40078026000400c80270022000c00a86f7000e05bc06a8171029e1a1c129817b028a05a200ac0f906b6001a009c001004e1bdc00980170036005406a401787b6000400c8011000650440b7815b0796005a00dc6f7000605d200ac6f70006005437a817f0df248c40b9401580261bdc1ed8019000600cc0b780030022523444d86f9079616ac426804b113a20c43fa86a50442069c01e868700f2043ca7686270c52036407e90df1f55004e37b800303fd004601b80038de6000a005c14f0065000e12280b1000605440008027003a1a9400586fd022e057c1658123005e056ca1d801a8017002c0008027003a1a94002802102a9002e00080270226010c1d986fd005a045c5ee800b29e6454a001c0030766044a001c0b10002009c00e86a520c6008400180290086052a001c6a5003a00040139063004216e41bc8043000600bc09c801f002a10141fd94ab00221a3c0164011a0c60bf4009801120663f0470681c30f9e1f6c01181cb03d221cc7fb40238e2a024404c80232721005683185b9004e3e3c00a80f900aa004401a80910826026438a82b30ce210e4215808d1f65008639b8b2b166e47d458f4003800200740108003002b04740184003803a00040108f8f20c616e40138379002a000c04e84ed007202e401a80910022113493840158086000401385d50aae02e400a806b0053293452991f5148d008602190630b7210141b6836b013a000c03e855702820a8405d815b05a201ac50d938302c1007e5299155148d007600c86fd16e1006600c803e802f00ec89e400d817a0edc2c5800d02020672006c0bd076e162c0ce800f001a001408f808b00de005635080bd0029003691486a1017a0edc002858b27d6066c89080ff27fa022c044800d07fa53242e68015802a1524a5380a6801b1a8405e80050b1620f4028842d008100162c583bd000a00349fb80170052046c0f78146801b00143b890c9001a00bc00f92310456) (ReplayFast.packedGroup 0 0x780030ee20002001c00300221a9400080270032001c10682070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31185 : (runProg 6 (evenMask 217) (s31185,get4 s31185 0) p31185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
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
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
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
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h48 h58 h64 h78 h79 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u96 (R u79 (R u78 Z787 78) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have good : Claims4 f s31185 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,Z7567,(R u1 Z4 1)⟩,⟨Z917,Z4718,Z917,Z917⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5746 u103 103),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2647,Z6570,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z167 68),Z3828,Z7784,(R u68 Z167 68)⟩,⟨Z1116,Z5232,Z1116,Z1116⟩,⟨(R u68 Z1864 68),Z5837,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2754 53),Z6844,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4285 u48 48),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1300,Z5407,Z1300,Z1300⟩,⟨(R Z2081 u103 103),Z6082,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u58 (R u57 Z2954 57) 58),Z7129,(R u58 (R u57 Z2954 57) 58),(R u58 (R u57 Z2954 57) 58)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4567 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1472 u25 25) u61 61),(R Z5566 u48 48),(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,⟨Z2342,(R Z6310 u80 80),Z2342,Z2342⟩,⟨Z3327,Z7386,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3602,Z7641,(R u65 Z24 65)⟩,⟨Z969,(R Z5077 u103 103),Z969,Z969⟩,⟨Z1729,(R (R Z5770 u48 48) u106 106),Z1729,Z1729⟩,⟨Z2678,Z6634,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z212 65),Z3886,Z7837,(R u65 Z212 65)⟩,⟨Z1146,(R Z5294 u48 48),Z1146,Z1146⟩,⟨Z1939,Z5853,Z1939,Z1939⟩,⟨(R u117 Z2789 117),(R Z6937 u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z493,Z4346,Z493,Z493⟩,⟨(R Z1340 u122 122),(R Z5462 u103 103),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2207,Z6142,Z2207,Z2207⟩,⟨(R u128 Z3085 128),(R Z7196 u80 80),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u79 Z743 79),Z4604,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5661 u103 103),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u78 Z2390 78),Z6362,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3380,(R Z7427 u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3688,Z7670,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R Z5131 u48 48),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1782,(R Z5786 u106 106),Z1782,Z1782⟩,⟨Z2706,Z6692,Z2706,Z2706⟩⟩,⟨⟨Z281,Z4167,Z281,Z281⟩,⟨Z1180,Z5326,Z1180,Z1180⟩,⟨Z1973,Z5871,Z1973,Z1973⟩,⟨Z2859,Z7005,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z557 4),Z4480,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1389,(R Z5492 u48 48),Z1389,Z1389⟩,⟨Z2238,Z6194,Z2238,Z2238⟩,⟨Z3211,Z7235,Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4662 u48 48),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u78 Z1545 78),(R Z5691 u48 48),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u79 Z2446 79),Z6430,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3428,(R Z7457 u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3741,Z7737,(R u4 Z147 4)⟩,⟨(R u117 Z1064 117),Z5183,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1828 4),Z5812,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2737 117),(R Z6781 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4199,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1222 96),(R Z5376 u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2051 u48 48),Z6010,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2936 121),(R Z7076 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4534 u103 103),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1425 96),Z5530,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2285,Z6246,Z2285,Z2285⟩,⟨(R u128 (R u96 Z3300 96) 128),Z7276,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨Z887,Z4686,Z887,Z887⟩,⟨(R u96 Z1588 96),(R (R Z5718 u48 48) u103 103),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2560,Z6502,Z2560,Z2560⟩,⟨Z3495,Z7502,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3581,Z7584,(R u1 Z11 1)⟩,⟨Z941,Z4724,Z941,Z941⟩,⟨Z1659,(R Z5753 u106 106),Z1659,Z1659⟩,⟨Z2661,Z6580,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z171 68),Z3861,Z7792,(R u68 Z171 68)⟩,⟨Z1121,Z5256,Z1121,Z1121⟩,⟨(R u53 Z1885 53),(R Z5841 u48 48),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2758 53),Z6857,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4295,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1316,Z5412,Z1316,Z1316⟩,⟨(R u121 Z2125 121),Z6102,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3027 121),Z7139,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4575 u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1495,(R Z5570 u48 48),Z1495,Z1495⟩,⟨Z2347,(R Z6322 u80 80),Z2347,Z2347⟩,⟨Z3341,(R Z7402 u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,Z7648,(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z5087,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1738,(R Z5774 u106 106),Z1738,Z1738⟩,⟨Z2684,Z6646,Z2684,Z2684⟩⟩,⟨⟨Z228,Z3971,Z228,Z228⟩,⟨Z1158,Z5298,Z1158,Z1158⟩,⟨Z1947,Z5857,Z1947,Z1947⟩,⟨(R u53 Z2810 53),Z6952,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z518 u15 15),Z4362,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1349,(R Z5469 u106 106),Z1349,Z1349⟩,⟨Z2216,Z6154,Z2216,Z2216⟩,⟨(R u128 Z3097 128),Z7204,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u79 Z747 79),Z4618,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 Z1530 96),(R Z5667 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2412,Z6378,Z2412,Z2412⟩,⟨Z3386,(R Z7432 u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3692,Z7682,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5150 u48 48) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1791,Z5793,Z1791,Z1791⟩,⟨Z2713,Z6704,Z2713,Z2713⟩⟩,⟨⟨(R Z306 u15 15),Z4178,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1195,Z5334,Z1195,Z1195⟩,⟨Z1978,Z5962,Z1978,Z1978⟩,⟨(R Z2883 u64 64),Z7023,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4496,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1393,Z5496,Z1393,Z1393⟩,⟨Z2242,Z6210,Z2242,Z2242⟩,⟨(R (R Z3235 u61 61) u64 64),Z7244,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4667 u48 48),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1566,Z5695,Z1566,Z1566⟩,⟨Z2485,Z6450,Z2485,Z2485⟩,⟨Z3445,(R Z7466 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3786,Z7750,(R u4 Z154 4)⟩,⟨Z1076,Z5190,Z1076,Z1076⟩,⟨(R u4 Z1836 4),(R Z5818 u48 48),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2741 117),(R Z6789 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4239,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1265 121),(R Z5381 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2055 u48 48),Z6030,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2941 121),Z7087,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4542 u103 103),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1430,(R (R Z5544 u48 48) u106 106),Z1430,Z1430⟩,⟨(R Z2291 u106 106),Z6262,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7284,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z895,Z4691,Z895,Z895⟩,⟨(R u79 Z1593 79),(R (R Z5725 u48 48) u103 103),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2602,Z6514,Z2602,Z2602⟩,⟨Z3503,Z7516,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3586,Z7599,(R u1 Z15 1)⟩,⟨Z954,Z4730,Z954,Z954⟩,⟨(R u65 Z1694 65),(R Z5758 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,Z6602,Z2667,Z2667⟩⟩,⟨⟨Z175,Z3875,Z7806,Z175⟩,⟨Z1125,(R (R Z5270 u48 48) u106 106),Z1125,Z1125⟩,⟨(R u117 Z1914 117),(R Z5845 u48 48),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2780 117),Z6878,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4307,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1325,Z5416,Z1325,Z1325⟩,⟨(R u58 Z2148 58),Z6114,(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u121 Z3037 121),Z7161,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4582 u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1499,Z5579,Z1499,Z1499⟩,⟨Z2356,(R Z6330 u80 80),Z2356,Z2356⟩,⟨Z3355,(R Z7416 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,Z7654,(R u65 Z32 65)⟩,⟨(R u4 Z986 4),Z5100,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1760 u106 106),(R Z5778 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2693,Z6660,Z2693,Z2693⟩⟩,⟨⟨(R Z253 u14 14),Z4127,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1165,Z5308,Z1165,Z1165⟩,⟨Z1962,Z5861,Z1962,Z1962⟩,⟨(R u53 Z2820 53),Z6976,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4382 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R Z1365 u25 25) u59 59),(R Z5474 u48 48),(R (R Z1365 u25 25) u59 59),(R (R Z1365 u25 25) u59 59)⟩,⟨Z2221,Z6170,Z2221,Z2221⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7215,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z751 79),Z4635,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u96 Z1537 96),Z5675,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2425 u15 15) u48 48),Z6394,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3415,(R Z7442 u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3725,Z7699,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5165 u48 48),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1814 u103 103),(R Z5800 u48 48),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2717,(R Z6733 u80 80),Z2717,Z2717⟩⟩,⟨⟨Z334,Z4186,Z334,Z334⟩,⟨(R Z1207 u32 32),Z5355,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1986,Z5978,Z1986,Z1986⟩,⟨Z2898,Z7042,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z581 68),Z4510,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1415 u32 32),Z5501,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2266,Z6220,Z2266,Z2266⟩,⟨(R u128 Z3247 128),Z7254,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4675,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1580 96),Z5702,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u128 Z2492 128),Z6466,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3471,(R Z7475 u80 80),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3795,Z7759,(R u4 Z158 4)⟩,⟨Z1090,Z5207,Z1090,Z1090⟩,⟨(R u68 Z1851 68),(R Z5822 u48 48),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2745 117),Z6811,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4251,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1274 121),(R Z5397 u48 48),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2070,Z6050,Z2070,Z2070⟩,⟨(R (R u121 Z2945 121) u122 122),Z7109,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4554 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1435,(R Z5548 u106 106),Z1435,Z1435⟩,⟨Z2295,Z6278,Z2295,Z2295⟩,⟨(R u128 (R u96 Z3309 96) 128),(R Z7295 u80 80),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨Z903,Z4696,Z903,Z903⟩,⟨(R u79 Z1598 79),(R (R Z5734 u48 48) u103 103),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2610 u122 122),Z6534,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3534,Z7525,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,Z7635,(R u65 Z20 65)⟩,⟨Z964,(R Z5066 u48 48),Z964,Z964⟩,⟨Z1712,(R Z5765 u106 106),Z1712,Z1712⟩,⟨Z2672,Z6616,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z202 65),Z3882,Z7821,(R u65 Z202 65)⟩,⟨Z1129,(R Z5276 u106 106),Z1129,Z1129⟩,⟨Z1928,(R Z5849 u48 48),Z1928,Z1928⟩,⟨(R u117 Z2785 117),Z6911,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z467 78),Z4312,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1336 u122 122),Z5430,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2189,Z6126,Z2189,Z2189⟩,⟨(R u121 Z3041 121),(R Z7188 u80 80),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4590,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1509,Z5585,Z1509,Z1509⟩,⟨Z2382,(R Z6344 u80 80),Z2382,Z2382⟩,⟨Z3373,(R Z7423 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,Z7661,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R Z5108 u48 48),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1764 u106 106),(R Z5782 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2697,Z6674,Z2697,Z2697⟩⟩,⟨⟨(R u78 Z268 78),Z4143,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1176,Z5312,Z1176,Z1176⟩,⟨Z1968,Z5866,Z1968,Z1968⟩,⟨(R u117 Z2836 117),Z6986,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4414,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1375,Z5486,Z1375,Z1375⟩,⟨Z2225,Z6182,Z2225,Z2225⟩,⟨(R u58 Z3177 58),Z7227,(R u58 Z3177 58),(R u58 Z3177 58)⟩⟩,⟨⟨(R (R u79 Z755 79) u80 80),(R Z4652 u48 48),(R (R u79 Z755 79) u80 80),(R (R u79 Z755 79) u80 80)⟩,⟨(R u96 Z1541 96),Z5684,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u79 Z2434 79),Z6414,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3422,(R Z7453 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3733,Z7723,(R u4 Z143 4)⟩,⟨(R u117 Z1056 117),(R Z5175 u48 48),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1818,Z5804,Z1818,Z1818⟩,⟨(R u53 Z2728 53),Z6757,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4194,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1213 96),(R (R Z5366 u48 48) u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2003,Z5994,Z2003,Z2003⟩,⟨(R u128 Z2903 128),Z7062,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4522 u103 103),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1420 u32 32),Z5506,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2274,Z6228,Z2274,Z2274⟩,⟨(R u128 Z3295 128),Z7269,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z859,Z4680,Z859,Z859⟩,⟨(R u96 Z1584 96),(R (R Z5708 u103 103) u106 106),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6482,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3488,(R Z7484 u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3808,Z7766,(R u68 Z163 68)⟩,⟨Z1101,Z5220,Z1101,Z1101⟩,⟨(R u68 Z1859 68),Z5829,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2750 117),Z6825,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4274 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z5402 u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2077 u103 103),Z6066,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u58 (R u57 Z2950 57) 58),Z7115,(R u58 (R u57 Z2950 57) 58),(R u58 (R u57 Z2950 57) 58)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4563 u48 48) u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1447,(R Z5552 u48 48),Z1447,Z1447⟩,⟨(R (R Z2318 u41 41) u61 61),(R Z6302 u80 80),(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,⟨Z3319,Z7333,Z3319,Z3319⟩⟩,⟨⟨Z913,Z4706,Z913,Z913⟩,⟨(R u96 Z1637 96),(R Z5738 u103 103),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2634 u49 49) u59 59),Z6550,(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,⟨Z3545,Z7536,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,Z7574,(R u1 Z8 1)⟩,⟨Z935,Z4719,Z935,Z935⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5748 u103 103),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2649,Z6574,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z168 68),Z3829,Z7785,(R u68 Z168 68)⟩,⟨Z1117,Z5233,Z1117,Z1117⟩,⟨Z1871,(R Z5838 u48 48),Z1871,Z1871⟩,⟨(R u53 Z2755 53),Z6845,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4287 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u58 Z1301 58),Z5408,(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨Z2082,Z6086,Z2082,Z2082⟩,⟨(R u58 (R u57 Z2955 57) 58),Z7132,(R u58 (R u57 Z2955 57) 58),(R u58 (R u57 Z2955 57) 58)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4568 u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1473 u25 25) u61 61),(R Z5567 u48 48),(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,⟨Z2344,(R Z6314 u80 80),Z2344,Z2344⟩,⟨Z3331,Z7392,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3603,Z7643,(R u65 Z25 65)⟩,⟨Z970,(R Z5078 u106 106),Z970,Z970⟩,⟨Z1734,(R (R Z5771 u48 48) u106 106),Z1734,Z1734⟩,⟨Z2679,Z6638,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z213 65),(R Z3931 u103 103),Z7838,(R u65 Z213 65)⟩,⟨Z1151,(R Z5295 u48 48),Z1151,Z1151⟩,⟨Z1942,Z5854,Z1942,Z1942⟩,⟨(R u53 Z2807 53),(R Z6940 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z514 u15 15),Z4354,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1341,(R (R Z5466 u48 48) u106 106),Z1341,Z1341⟩,⟨(R (R Z2210 u41 41) u59 59),Z6146,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3086,(R Z7198 u80 80),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z744 79),Z4608,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 Z1527 96),(R Z5663 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u78 Z2394 78),Z6366,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3382,(R Z7428 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3689,Z7671,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),Z5136,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1787,(R Z5787 u106 106),Z1787,Z1787⟩,⟨Z2707,Z6694,Z2707,Z2707⟩⟩,⟨⟨(R Z302 u15 15),Z4170,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1181,(R Z5329 u103 103),Z1181,Z1181⟩,⟨Z1974,Z5872,Z1974,Z1974⟩,⟨Z2878,Z7009,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z560 4),(R Z4487 u48 48),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1390,(R Z5493 u48 48),Z1390,Z1390⟩,⟨Z2239,Z6198,Z2239,Z2239⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),Z7236,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z4664 u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨(R u78 Z1546 78),(R Z5692 u48 48),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2448 u103 103),Z6434,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3430,(R Z7458 u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3750,Z7743,(R u4 Z151 4)⟩,⟨(R u117 Z1065 117),Z5184,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1831 4),Z5814,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2738 117),(R Z6782 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4226 u48 48),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1223 96),(R Z5378 u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2052 u48 48),Z6014,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2937 121),(R Z7078 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4536 u103 103),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 Z1426 96),(R (R Z5532 u103 103) u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2287,Z6250,Z2287,Z2287⟩,⟨(R u128 Z3301 128),Z7279,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨Z888,Z4688,Z888,Z888⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5719 u103 103),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2576,Z6506,Z2576,Z2576⟩,⟨Z3498,Z7509,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3582,Z7586,(R u1 Z12 1)⟩,⟨Z944,Z4725,Z944,Z944⟩,⟨(R u1 Z1663 1),(R (R Z5754 u48 48) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,Z6582,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z172 68),Z3866,Z7794,(R u68 Z172 68)⟩,⟨Z1122,(R (R Z5261 u48 48) u103 103),Z1122,Z1122⟩,⟨(R u117 Z1903 117),(R Z5842 u48 48),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2760 53),Z6861,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4299,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1317,Z5413,Z1317,Z1317⟩,⟨(R u121 Z2126 121),Z6106,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3028 121),Z7141,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4577 u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1496,(R Z5571 u48 48),Z1496,Z1496⟩,⟨Z2348,(R Z6324 u80 80),Z2348,Z2348⟩,⟨Z3351,(R Z7405 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,Z7649,(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z5088,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1741,(R Z5775 u106 106),Z1741,Z1741⟩,⟨Z2690,Z6648,Z2690,Z2690⟩⟩,⟨⟨(R Z249 u14 14),Z4122,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1160,Z5302,Z1160,Z1160⟩,⟨Z1951,Z5858,Z1951,Z1951⟩,⟨(R u53 Z2817 53),Z6964,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z525 79),Z4366,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1358,(R Z5470 u106 106),Z1358,Z1358⟩,⟨Z2217,Z6158,Z2217,Z2217⟩,⟨Z3098,Z7205,Z3098,Z3098⟩⟩,⟨⟨(R u79 Z748 79),(R Z4622 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u78 Z1532 78),(R Z5669 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2413,Z6380,Z2413,Z2413⟩,⟨Z3388,(R Z7435 u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3696,Z7685,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5151 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1799,Z5794,Z1799,Z1799⟩,⟨Z2714,(R Z6716 u80 80),Z2714,Z2714⟩⟩,⟨⟨(R u79 Z315 79),Z4179,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R Z1203 u32 32),Z5339,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1981,Z5966,Z1981,Z1981⟩,⟨Z2891,Z7031,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z566 4),Z4499,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1394,Z5497,Z1394,Z1394⟩,⟨Z2244,Z6212,Z2244,Z2244⟩,⟨(R (R Z3237 u59 59) u61 61),Z7245,(R (R Z3237 u59 59) u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨Z811,(R Z4668 u48 48),Z811,Z811⟩,⟨Z1568,Z5696,Z1568,Z1568⟩,⟨(R u128 Z2486 128),Z6454,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3446,(R Z7468 u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3787,Z7751,(R u4 Z155 4)⟩,⟨Z1087,Z5192,Z1087,Z1087⟩,⟨(R u4 Z1837 4),(R Z5819 u48 48),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),(R Z6791 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4242,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1268 121),(R Z5383 u48 48),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2056 u48 48),Z6034,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u121 Z2942 121),Z7091,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4546 u103 103),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u96 Z1431 96),(R Z5545 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2292 u106 106),Z6266,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 (R u96 Z3306 96) 128),Z7287,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z897,Z4692,Z897,Z897⟩,⟨(R u79 Z1595 79),(R Z5727 u103 103),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2607 u122 122),Z6518,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3505,Z7518,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,Z7601,(R u1 Z16 1)⟩,⟨Z956,Z4732,Z956,Z956⟩,⟨(R u65 Z1698 65),(R Z5759 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,Z6606,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z176 1),Z3879,Z7810,(R u1 Z176 1)⟩,⟨Z1126,(R Z5273 u106 106),Z1126,Z1126⟩,⟨(R u117 Z1917 117),(R Z5846 u48 48),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2782 117),Z6879,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4309,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1326,Z5417,Z1326,Z1326⟩,⟨Z2149,Z6118,Z2149,Z2149⟩,⟨(R u121 Z3038 121),Z7168,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4584 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1500,Z5582,Z1500,Z1500⟩,⟨Z2365,(R Z6334 u80 80),Z2365,Z2365⟩,⟨Z3357,(R Z7417 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,Z7656,(R u65 Z33 65)⟩,⟨(R u4 Z987 4),Z5101,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1761,(R Z5779 u106 106),Z1761,Z1761⟩,⟨Z2694,Z6662,Z2694,Z2694⟩⟩,⟨⟨(R Z254 u14 14),Z4130,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1167,Z5309,Z1167,Z1167⟩,⟨Z1963,Z5862,Z1963,Z1963⟩,⟨(R u53 Z2821 53),Z6978,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4393 u48 48),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1367 u25 25) u59 59),Z5476,(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,⟨Z2222,(R Z6174 u80 80),Z2222,Z2222⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7220,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u80 80),Z4646,(R (R u79 Z752 79) u80 80),(R (R u79 Z752 79) u80 80)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5678,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6402,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3417,(R Z7444 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3726,Z7701,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),Z5169,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1815,(R Z5801 u48 48),Z1815,Z1815⟩,⟨Z2718,Z6734,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z335 4),Z4187,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1208 u32 32),(R Z5356 u48 48),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1995,Z5982,Z1995,Z1995⟩,⟨(R u128 Z2900 128),Z7047,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4514 u103 103) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1417 u32 32),Z5502,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2267 u48 48),Z6222,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3263,Z7259,Z3263,Z3263⟩⟩,⟨⟨(R u65 Z845 65),Z4676,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1581 96),Z5703,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u128 Z2494 128),Z6470,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3472,(R Z7476 u80 80),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3799,Z7760,(R u68 Z160 68)⟩,⟨Z1093,(R Z5212 u106 106),Z1093,Z1093⟩,⟨(R u68 Z1853 68),Z5823,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),Z6820,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z384 u80 80),Z4252,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u121 Z1276 121),(R Z5399 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2071,Z6054,Z2071,Z2071⟩,⟨(R u58 (R u57 Z2947 57) 58),Z7111,(R u58 (R u57 Z2947 57) 58),(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4556 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u96 Z1438 96),(R Z5549 u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2299,Z6286,Z2299,Z2299⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7298 u80 80),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨Z905,Z4700,Z905,Z905⟩,⟨(R u96 Z1633 96),(R (R Z5735 u48 48) u103 103),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R Z2611 u122 122),Z6538,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3539,Z7528,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,Z7637,(R u65 Z21 65)⟩,⟨Z966,Z5070,Z966,Z966⟩,⟨Z1715,(R Z5766 u106 106),Z1715,Z1715⟩,⟨Z2673,Z6618,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z206 65),Z3883,Z7827,(R u65 Z206 65)⟩,⟨Z1134,Z5277,Z1134,Z1134⟩,⟨Z1935,(R Z5850 u48 48),Z1935,Z1935⟩,⟨(R u117 Z2786 117),Z6914,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4327 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1337 u122 122),Z5452,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2194,Z6130,Z2194,Z2194⟩,⟨Z3052,(R Z7190 u80 80),Z3052,Z3052⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4596 u48 48),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1518,Z5586,Z1518,Z1518⟩,⟨(R u78 Z2383 78),Z6350,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3375,(R Z7424 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3675,Z7663,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),Z5112,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1765,(R Z5783 u106 106),Z1765,Z1765⟩,⟨Z2699,Z6678,Z2699,Z2699⟩⟩,⟨⟨(R u78 Z269 78),(R Z4150 u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1177,(R Z5320 u48 48),Z1177,Z1177⟩,⟨Z1969,Z5867,Z1969,Z1969⟩,⟨(R u117 Z2843 117),Z6988,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4418,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1377,(R Z5488 u48 48),Z1377,Z1377⟩,⟨Z2233,Z6186,Z2233,Z2233⟩,⟨(R (R Z3182 u61 61) u64 64),Z7231,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R u79 Z756 79) u80 80),(R Z4655 u48 48),(R (R u79 Z756 79) u80 80),(R (R u79 Z756 79) u80 80)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5685,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2439,Z6418,Z2439,Z2439⟩,⟨Z3424,(R Z7454 u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3735,Z7727,(R u4 Z144 4)⟩,⟨(R u117 Z1058 117),(R Z5176 u48 48),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1822 4),Z5807,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2729 53),Z6758,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4195,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1216 96),(R Z5371 u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨Z2904,(R Z7070 u80 80),Z2904,Z2904⟩⟩,⟨⟨Z599,(R Z4524 u103 103),Z599,Z599⟩,⟨(R u96 Z1421 96),Z5507,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2275,(R Z6234 u80 80),Z2275,Z2275⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7272,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨Z864,Z4682,Z864,Z864⟩,⟨(R u96 (R u79 Z1585 79) 96),(R (R (R Z5710 u48 48) u103 103) u106 106),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6486,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3489,Z7492,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,Z7770,(R u68 Z164 68)⟩,⟨Z1113,Z5221,Z1113,Z1113⟩,⟨(R u68 Z1860 68),Z5833,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),Z6826,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4275 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1282,Z5403,Z1282,Z1282⟩,⟨(R Z2078 u103 103),Z6070,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u58 (R u57 Z2951 57) 58),Z7122,(R u58 (R u57 Z2951 57) 58),(R u58 (R u57 Z2951 57) 58)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4564 u48 48) u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1450,Z5557,Z1450,Z1450⟩,⟨(R (R Z2320 u41 41) u61 61),(R Z6304 u80 80),(R (R Z2320 u41 41) u61 61),(R (R Z2320 u41 41) u61 61)⟩,⟨Z3321,Z7339,Z3321,Z3321⟩⟩,⟨⟨Z914,Z4707,Z914,Z914⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5739 u103 103),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R (R Z2635 u49 49) u59 59),Z6554,(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,⟨Z3546,Z7555,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3577,Z7576,(R u1 Z9 1)⟩,⟨Z938,Z4721,Z938,Z938⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5750 u103 103),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2658,Z6576,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z169 68),Z3830,Z7788,(R u68 Z169 68)⟩,⟨Z1118,Z5234,Z1118,Z1118⟩,⟨(R u53 Z1874 53),(R Z5839 u48 48),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),Z6850,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4288 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1302,Z5409,Z1302,Z1302⟩,⟨(R u121 Z2121 121),Z6090,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u58 (R u57 Z2956 57) 58),Z7133,(R u58 (R u57 Z2956 57) 58),(R u58 (R u57 Z2956 57) 58)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4572 u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1479,(R Z5568 u48 48),Z1479,Z1479⟩,⟨Z2345,(R Z6316 u80 80),Z2345,Z2345⟩,⟨Z3337,Z7393,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3606,Z7646,(R u65 Z26 65)⟩,⟨(R u4 Z973 4),(R Z5081 u48 48),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1735,(R (R Z5772 u48 48) u106 106),Z1735,Z1735⟩,⟨Z2680,Z6640,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z214 65),Z3954,Z7843,(R u65 Z214 65)⟩,⟨Z1153,(R Z5296 u48 48),Z1153,Z1153⟩,⟨Z1943,Z5855,Z1943,Z1943⟩,⟨(R u53 Z2808 53),(R Z6942 u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z515 u15 15),Z4355,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1346,(R Z5467 u106 106),Z1346,Z1346⟩,⟨(R (R Z2212 u41 41) u59 59),Z6148,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨(R u128 Z3095 128),(R Z7199 u80 80),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u79 Z745 79),Z4610,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u96 Z1528 96),(R (R Z5665 u48 48) u106 106),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2395 u106 106),Z6370,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3384,(R Z7430 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3690,Z7674,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5141 u48 48) u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1788,(R Z5788 u106 106),Z1788,Z1788⟩,⟨Z2709,Z6696,Z2709,Z2709⟩⟩,⟨⟨(R Z303 u15 15),Z4171,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1182,(R Z5330 u106 106),Z1182,Z1182⟩,⟨Z1975,Z5954,Z1975,Z1975⟩,⟨(R Z2880 u64 64),Z7017,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4488 u48 48),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1391,Z5494,Z1391,Z1391⟩,⟨Z2240,Z6202,Z2240,Z2240⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z7241,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z4665 u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1553,Z5693,Z1553,Z1553⟩,⟨Z2481,Z6438,Z2481,Z2481⟩,⟨Z3441,(R Z7459 u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3754,Z7744,(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),Z5186,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1833 4),Z5815,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2739 117),(R Z6784 u80 80),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4230,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1228 96),(R Z5379 u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2053,Z6018,Z2053,Z2053⟩,⟨(R u121 Z2938 121),(R Z7080 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4538 u103 103),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u96 Z1427 96),(R (R Z5535 u48 48) u103 103),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2289 u106 106),Z6254,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u128 (R u96 Z3303 96) 128),Z7280,(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨Z890,Z4689,Z890,Z890⟩,⟨Z1590,(R Z5722 u103 103),Z1590,Z1590⟩,⟨Z2598,Z6510,Z2598,Z2598⟩,⟨Z3500,Z7510,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3583,Z7588,(R u1 Z13 1)⟩,⟨Z948,Z4726,Z948,Z948⟩,⟨(R u65 Z1689 65),(R Z5755 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z6588,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z173 68),Z3868,Z7797,(R u68 Z173 68)⟩,⟨Z1123,(R Z5266 u103 103),Z1123,Z1123⟩,⟨(R u117 Z1905 117),(R Z5843 u48 48),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2762 53),Z6870,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z436,Z4305,Z436,Z436⟩,⟨Z1319,Z5414,Z1319,Z1319⟩,⟨(R u121 Z2128 121),(R Z6110 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3029 121),Z7143,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4578 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1497,Z5575,Z1497,Z1497⟩,⟨Z2353,(R Z6326 u80 80),Z2353,Z2353⟩,⟨Z3352,(R Z7409 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,Z7650,(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R Z5092 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1744,(R Z5776 u106 106),Z1744,Z1744⟩,⟨Z2691,Z6654,Z2691,Z2691⟩⟩,⟨⟨(R Z250 u14 14),Z4125,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1161,Z5305,Z1161,Z1161⟩,⟨Z1954,Z5859,Z1954,Z1954⟩,⟨(R u53 Z2818 53),Z6967,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z526 79),Z4368,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1363 u25 25) u59 59),(R Z5471 u106 106),(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩,⟨Z2219,Z6162,Z2219,Z2219⟩,⟨(R Z3102 u122 122),Z7209,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4624 u48 48),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u78 Z1534 78),(R Z5670 u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2415,Z6382,Z2415,Z2415⟩,⟨Z3412,(R Z7438 u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3719,Z7693,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1018,(R Z5154 u106 106),Z1018,Z1018⟩,⟨Z1805,(R Z5798 u48 48),Z1805,Z1805⟩,⟨Z2715,Z6719,Z2715,Z2715⟩⟩,⟨⟨(R u79 Z321 79),Z4182,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1205,(R Z5352 u103 103),Z1205,Z1205⟩,⟨Z1982,(R Z5970 u80 80),Z1982,Z1982⟩,⟨(R u128 Z2894 128),(R Z7038 u80 80),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4504,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1397,Z5498,Z1397,Z1397⟩,⟨Z2245,Z6214,Z2245,Z2245⟩,⟨(R u128 Z3242 128),Z7246,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4670 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1571,Z5698,Z1571,Z1571⟩,⟨(R u128 Z2488 128),Z6458,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3469,(R Z7470 u80 80),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3789,Z7755,(R u4 Z156 4)⟩,⟨Z1088,(R Z5201 u48 48),Z1088,Z1088⟩,⟨(R u4 Z1838 4),(R Z5820 u48 48),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),Z6800,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4246,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),Z5389,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2067,(R Z6042 u80 80),Z2067,Z2067⟩,⟨(R u121 Z2943 121),Z7105,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4548 u103 103),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u96 Z1432 96),(R Z5546 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2293,Z6270,Z2293,Z2293⟩,⟨(R u128 Z3307 128),Z7288,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z899,Z4694,Z899,Z899⟩,⟨(R u79 Z1596 79),(R Z5729 u103 103),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R Z2608 u122 122),Z6520,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3527,Z7520,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3591,Z7619,(R u1 Z17 1)⟩,⟨Z958,Z5058,Z958,Z958⟩,⟨(R u65 Z1700 65),(R (R Z5761 u48 48) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,Z6610,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z180 1),Z3880,Z7812,(R u1 Z180 1)⟩,⟨Z1127,(R Z5274 u106 106),Z1127,Z1127⟩,⟨Z1924,(R Z5847 u48 48),Z1924,Z1924⟩,⟨(R u117 Z2783 117),Z6889,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z464,Z4310,Z464,Z464⟩,⟨Z1328,(R Z5424 u48 48),Z1328,Z1328⟩,⟨Z2151,Z6122,Z2151,Z2151⟩,⟨(R u121 Z3039 121),Z7182,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z4586 u106 106),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1505,Z5583,Z1505,Z1505⟩,⟨Z2376,(R Z6338 u80 80),Z2376,Z2376⟩,⟨Z3359,(R Z7419 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z7657,(R u65 Z34 65)⟩,⟨(R u4 Z989 4),Z5103,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1762 u106 106),(R Z5780 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2695,Z6666,Z2695,Z2695⟩⟩,⟨⟨(R u78 Z262 78),Z4134,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1172,Z5310,Z1172,Z1172⟩,⟨Z1965,Z5864,Z1965,Z1965⟩,⟨(R u53 Z2822 53),Z6980,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z543,Z4407,Z543,Z543⟩,⟨Z1370,(R Z5481 u48 48),Z1370,Z1370⟩,⟨Z2223,(R Z6176 u80 80),Z2223,Z2223⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7221,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R u79 Z753 79) u80 80),(R Z4650 u48 48),(R (R u79 Z753 79) u80 80),(R (R u79 Z753 79) u80 80)⟩,⟨(R u96 Z1539 96),(R Z5680 u48 48),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2428,Z6406,Z2428,Z2428⟩,⟨Z3418,(R Z7449 u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3727,Z7710,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5172 u48 48),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1816 u103 103),Z5802,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2721 53),Z6736,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4188,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1210 96),Z5361,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1998,Z5986,Z1998,Z1998⟩,⟨Z2901,Z7050,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z587 68),(R Z4518 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1418,Z5504,Z1418,Z1418⟩,⟨(R Z2268 u48 48),Z6224,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u128 Z3291 128),Z7262,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4678,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5705,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u128 Z2497 128),Z6474,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3473,(R Z7477 u80 80),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3803,Z7763,(R u68 Z161 68)⟩,⟨Z1099,(R Z5215 u48 48),Z1099,Z1099⟩,⟨(R u68 Z1854 68),Z5825,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),Z6821,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z387,Z4257,Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z5400 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2072,Z6058,Z2072,Z2072⟩,⟨(R u58 (R u57 Z2948 57) 58),Z7112,(R u58 (R u57 Z2948 57) 58),(R u58 (R u57 Z2948 57) 58)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4558 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1439 96),(R Z5550 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2304,(R Z6294 u80 80),Z2304,Z2304⟩,⟨(R u128 Z3311 128),(R Z7301 u80 80),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨Z908,Z4702,Z908,Z908⟩,⟨(R u96 Z1634 96),(R (R Z5736 u48 48) u103 103),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2613,Z6542,Z2613,Z2613⟩,⟨Z3540,Z7533,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3599,Z7639,(R u65 Z22 65)⟩,⟨Z967,Z5072,Z967,Z967⟩,⟨Z1724,(R (R Z5768 u48 48) u106 106),Z1724,Z1724⟩,⟨Z2674,Z6622,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z207 65),Z3884,Z7828,(R u65 Z207 65)⟩,⟨Z1135,Z5283,Z1135,Z1135⟩,⟨Z1937,(R Z5851 u48 48),Z1937,Z1937⟩,⟨(R u117 Z2787 117),(R Z6934 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4330 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1338 u122 122),(R (R Z5454 u103 103) u106 106),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2196,Z6134,Z2196,Z2196⟩,⟨Z3072,(R Z7191 u80 80),Z3072,Z3072⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4598,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5653 u103 103) u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u78 Z2384 78),Z6354,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3376,(R Z7425 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3683,Z7667,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),Z5113,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1770,(R Z5784 u106 106),Z1770,Z1770⟩,⟨Z2700,Z6682,Z2700,Z2700⟩⟩,⟨⟨(R u78 Z274 78),(R Z4163 u48 48),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1178,Z5321,Z1178,Z1178⟩,⟨Z1971,Z5868,Z1971,Z1971⟩,⟨(R u117 Z2845 117),Z6997,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4470 u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1381,(R Z5489 u48 48),Z1381,Z1381⟩,⟨Z2236,Z6188,Z2236,Z2236⟩,⟨(R u128 Z3200 128),Z7232,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4656 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u78 Z1543 78),(R Z5689 u48 48),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u79 Z2440 79),Z6422,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3425,(R Z7455 u80 80),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3737,Z7728,(R u4 Z145 4)⟩,⟨(R u117 Z1059 117),(R Z5177 u48 48),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1825 4),Z5808,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2735 53),Z6761,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4196,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1217 96),(R Z5372 u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2031,Z6002,Z2031,Z2031⟩,⟨(R u128 Z2905 128),(R Z7071 u80 80),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z619,(R (R Z4526 u48 48) u103 103),Z619,Z619⟩,⟨Z1423,Z5508,Z1423,Z1423⟩,⟨Z2276,Z6238,Z2276,Z2276⟩,⟨(R u128 Z3298 128),Z7274,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z882,Z4683,Z882,Z882⟩,⟨(R u96 Z1586 96),(R (R Z5714 u103 103) u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6494,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3491,Z7499,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,Z7778,(R u68 Z165 68)⟩,⟨Z1114,(R Z5225 u106 106),Z1114,Z1114⟩,⟨(R u68 Z1862 68),Z5835,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2752 117),Z6835,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4278,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,Z5404,Z1288,Z1288⟩,⟨(R Z2079 u103 103),Z6074,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u58 (R u57 Z2952 57) 58),Z7124,(R u58 (R u57 Z2952 57) 58),(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4565 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1455,(R Z5559 u48 48),Z1455,Z1455⟩,⟨(R (R Z2321 u41 41) u61 61),(R Z6306 u80 80),(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,⟨Z3323,Z7358,Z3323,Z3323⟩⟩,⟨⟨Z915,Z4708,Z915,Z915⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5740 u103 103),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R Z2639 u49 49) u59 59),Z6558,(R (R Z2639 u49 49) u59 59),(R (R Z2639 u49 49) u59 59)⟩,⟨Z3547,Z7561,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3579,Z7582,(R u1 Z10 1)⟩,⟨Z940,Z4722,Z940,Z940⟩,⟨(R u96 (R Z1653 u80 80) 96),(R Z5751 u103 103),(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2660,Z6578,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z170 68),Z3854,Z7791,(R u68 Z170 68)⟩,⟨Z1119,(R Z5251 u48 48),Z1119,Z1119⟩,⟨(R u53 Z1879 53),(R Z5840 u48 48),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),Z6852,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4291,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1305,Z5411,Z1305,Z1305⟩,⟨(R u121 Z2123 121),Z6094,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3026 121),Z7134,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4573 u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1490,(R Z5569 u48 48),Z1490,Z1490⟩,⟨Z2346,(R Z6318 u80 80),Z2346,Z2346⟩,⟨Z3339,(R Z7399 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,Z7647,(R u65 Z27 65)⟩,⟨(R u4 Z976 4),Z5086,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1736,(R (R Z5773 u48 48) u106 106),Z1736,Z1736⟩,⟨Z2683,Z6642,Z2683,Z2683⟩⟩,⟨⟨Z225,Z3959,Z7849,Z225⟩,⟨Z1155,(R Z5297 u48 48),Z1155,Z1155⟩,⟨Z1945,Z5856,Z1945,Z1945⟩,⟨(R u53 Z2809 53),(R Z6944 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z517,Z4358,Z517,Z517⟩,⟨Z1347,(R Z5468 u106 106),Z1347,Z1347⟩,⟨(R (R Z2215 u41 41) u59 59),Z6150,(R (R Z2215 u41 41) u59 59),(R (R Z2215 u41 41) u59 59)⟩,⟨(R u128 Z3096 128),(R Z7200 u80 80),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u79 Z746 79),Z4614,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5666 u106 106),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2401,Z6374,Z2401,Z2401⟩,⟨Z3385,(R Z7431 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3691,Z7676,Z88⟩,⟨(R u68 Z1013 68),(R Z5145 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1789,(R Z5789 u48 48),Z1789,Z1789⟩,⟨Z2710,Z6702,Z2710,Z2710⟩⟩,⟨⟨Z304,Z4175,Z304,Z304⟩,⟨Z1186,(R Z5333 u48 48),Z1186,Z1186⟩,⟨Z1976,Z5958,Z1976,Z1976⟩,⟨(R Z2881 u64 64),Z7020,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4491,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1392,Z5495,Z1392,Z1392⟩,⟨Z2241,Z6206,Z2241,Z2241⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z7242,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4666 u48 48),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1564,Z5694,Z1564,Z1564⟩,⟨(R u128 Z2483 128),Z6442,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3443,(R Z7462 u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3756,Z7745,(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),Z5188,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1834 4),(R Z5817 u48 48),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2740 117),(R Z6787 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4238,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1231,(R Z5380 u106 106),Z1231,Z1231⟩,⟨(R Z2054 u48 48),Z6022,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2939 121),Z7085,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4539 u103 103),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1429,(R Z5540 u103 103),Z1429,Z1429⟩,⟨(R Z2290 u106 106),Z6258,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u128 Z3304 128),Z7281,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z892,Z4690,Z892,Z892⟩,⟨(R u79 Z1591 79),(R Z5723 u103 103),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2599,Z6512,Z2599,Z2599⟩,⟨Z3501,Z7512,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3585,Z7593,(R u1 Z14 1)⟩,⟨Z950,Z4727,Z950,Z950⟩,⟨(R u65 Z1692 65),(R Z5756 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,Z6594,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z174 68),Z3873,Z7801,(R u68 Z174 68)⟩,⟨Z1124,(R Z5267 u103 103),Z1124,Z1124⟩,⟨(R u117 Z1907 117),(R Z5844 u48 48),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2763 53),Z6872,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,Z4306,Z440,Z440⟩,⟨Z1322,Z5415,Z1322,Z1322⟩,⟨Z2147,(R Z6112 u80 80),Z2147,Z2147⟩,⟨(R u121 Z3036 121),Z7156,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4580 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1498,Z5576,Z1498,Z1498⟩,⟨Z2354,(R Z6328 u80 80),Z2354,Z2354⟩,⟨Z3353,(R Z7414 u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,Z7653,(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R Z5095 u48 48),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1750,(R Z5777 u106 106),Z1750,Z1750⟩,⟨Z2692,Z6658,Z2692,Z2692⟩⟩,⟨⟨Z251,Z4126,Z251,Z251⟩,⟨Z1163,Z5306,Z1163,Z1163⟩,⟨Z1961,Z5860,Z1961,Z1961⟩,⟨(R u53 Z2819 53),Z6973,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4379 u103 103),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R (R Z1364 u25 25) u59 59),(R Z5472 u106 106),(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩,⟨Z2220,Z6164,Z2220,Z2220⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7212,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z750 79),Z4626,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u78 Z1536 78),(R Z5673 u48 48),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2418,Z6386,Z2418,Z2418⟩,⟨Z3413,(R Z7440 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3721,Z7694,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R Z5155 u106 106),Z1023,Z1023⟩,⟨(R Z1813 u103 103),(R Z5799 u48 48),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2716,Z6725,Z2716,Z2716⟩⟩,⟨⟨(R Z330 u103 103),Z4183,(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R Z1206 u32 32),(R Z5353 u106 106),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1984,Z5974,Z1984,Z1984⟩,⟨Z2897,Z7041,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z580 68),Z4506,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1398,Z5500,Z1398,Z1398⟩,⟨(R Z2264 u48 48),Z6218,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u128 Z3246 128),Z7253,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4674,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5699,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2491,Z6462,Z2491,Z2491⟩,⟨Z3470,(R Z7472 u80 80),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3792,Z7756,(R u4 Z157 4)⟩,⟨Z1089,Z5206,Z1089,Z1089⟩,⟨(R u68 Z1848 68),(R Z5821 u48 48),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),Z6803,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4250,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),(R Z5390 u48 48),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2068,Z6046,Z2068,Z2068⟩,⟨(R u121 Z2944 121),Z7107,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4550 u103 103),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1433 96),(R Z5547 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2294 u106 106),Z6274,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7290,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨Z901,Z4695,Z901,Z901⟩,⟨Z1597,(R Z5730 u103 103),Z1597,Z1597⟩,⟨Z2609,Z6526,Z2609,Z2609⟩,⟨Z3531,Z7522,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,Z7627,(R u1 Z18 1)⟩,⟨Z961,Z5059,Z961,Z961⟩,⟨Z1706,(R Z5762 u106 106),Z1706,Z1706⟩,⟨Z2671,Z6614,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z186 1),Z3881,Z7819,(R u1 Z186 1)⟩,⟨Z1128,(R Z5275 u106 106),Z1128,Z1128⟩,⟨Z1926,(R Z5848 u48 48),Z1926,Z1926⟩,⟨(R u117 Z2784 117),Z6910,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z466 u14 14),Z4311,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1331,Z5428,Z1331,Z1331⟩,⟨Z2154,Z6124,Z2154,Z2154⟩,⟨(R u121 Z3040 121),Z7185,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4588 u106 106),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1507,Z5584,Z1507,Z1507⟩,⟨(R u78 Z2378 78),(R Z6342 u80 80),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3372,(R Z7421 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3649,Z7658,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R Z5105 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1763 u106 106),(R Z5781 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2696,Z6668,Z2696,Z2696⟩⟩,⟨⟨(R u78 Z263 78),Z4135,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1174,Z5311,Z1174,Z1174⟩,⟨Z1966,Z5865,Z1966,Z1966⟩,⟨(R u117 Z2833 117),Z6985,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z546,Z4410,Z546,Z546⟩,⟨Z1372,Z5485,Z1372,Z1372⟩,⟨Z2224,Z6178,Z2224,Z2224⟩,⟨Z3158,Z7224,Z3158,Z3158⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),(R Z4651 u48 48),(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5681,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u79 Z2431 79),Z6410,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3420,(R Z7450 u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,Z7719,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1053 117),(R Z5174 u48 48),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1817 u103 103),Z5803,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2724 53),(R Z6749 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4190,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1212,(R Z5365 u103 103),Z1212,Z1212⟩,⟨Z1999,Z5990,Z1999,Z1999⟩,⟨(R u128 Z2902 128),Z7051,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4520 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1419 u32 32),Z5505,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2273,Z6226,Z2273,Z2273⟩,⟨(R u128 (R u96 Z3294 96) 128),Z7265,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4679,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1583 96),Z5707,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2502 u80 80),Z6478,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3475,(R Z7483 u80 80),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3806,Z7764,(R u68 Z162 68)⟩,⟨Z1100,Z5219,Z1100,Z1100⟩,⟨(R u68 Z1857 68),Z5826,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2749 117),Z6823,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4270 u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z5401 u48 48),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2076,Z6062,Z2076,Z2076⟩,⟨(R u58 (R u57 Z2949 57) 58),Z7114,(R u58 (R u57 Z2949 57) 58),(R u58 (R u57 Z2949 57) 58)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4562 u48 48) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1444,Z5551,Z1444,Z1444⟩,⟨(R (R Z2316 u41 41) u61 61),(R Z6298 u80 80),(R (R Z2316 u41 41) u61 61),(R (R Z2316 u41 41) u61 61)⟩,⟨Z3317,(R Z7305 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z911,Z4705,Z911,Z911⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5737 u48 48) u103 103),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2623,Z6546,Z2623,Z2623⟩,⟨Z3543,Z7535,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,Z7640,(R u65 Z23 65)⟩,⟨Z968,Z5076,Z968,Z968⟩,⟨Z1726,(R (R Z5769 u48 48) u106 106),Z1726,Z1726⟩,⟨Z2677,Z6630,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z208 65),Z3885,Z7833,(R u65 Z208 65)⟩,⟨Z1137,(R Z5285 u48 48),Z1137,Z1137⟩,⟨Z1938,(R Z5852 u48 48),Z1938,Z1938⟩,⟨(R u117 Z2788 117),(R Z6935 u80 80),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4344 u48 48),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1339 u122 122),(R Z5461 u103 103),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2198,Z6138,Z2198,Z2198⟩,⟨(R u128 Z3084 128),(R Z7193 u80 80),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u79 Z742 79),Z4600,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5655 u103 103),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u78 Z2389 78),Z6358,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3378,(R Z7426 u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3684,Z7669,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),Z5114,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1773,(R Z5785 u106 106),Z1773,Z1773⟩,⟨Z2701,Z6690,Z2701,Z2701⟩⟩,⟨⟨Z277,Z4166,Z277,Z277⟩,⟨Z1179,Z5322,Z1179,Z1179⟩,⟨Z1972,Z5869,Z1972,Z1972⟩,⟨(R u117 Z2847 117),Z7003,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4478,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1388,(R Z5491 u48 48),Z1388,Z1388⟩,⟨Z2237,Z6190,Z2237,Z2237⟩,⟨(R Z3209 u122 122),Z7234,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4659 u48 48),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1544,(R Z5690 u48 48),Z1544,Z1544⟩,⟨(R u79 Z2443 79),Z6426,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3427,(R Z7456 u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3739,Z7735,(R u4 Z146 4)⟩,⟨(R u117 Z1062 117),Z5181,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1827 4),Z5811,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R u53 (R Z2736 u49 49) 53) u61 61),Z6772,(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩⟩,⟨⟨(R u4 Z347 4),Z4198,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1219 96),(R (R Z5375 u48 48) u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2033,Z6006,Z2033,Z2033⟩,⟨Z2908,(R Z7073 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4530 u103 103),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1424,(R Z5525 u48 48),Z1424,Z1424⟩,⟨Z2278,Z6242,Z2278,Z2278⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7275,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨Z885,Z4684,Z885,Z885⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5715 u103 103) u106 106),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6498,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3493,Z7501,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,Z7783,(R u68 Z166 68)⟩,⟨Z1115,(R Z5228 u48 48),Z1115,Z1115⟩,⟨(R u68 Z1863 68),Z5836,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2753,Z6842,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z418 65),Z4282,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1299,Z5405,Z1299,Z1299⟩,⟨(R Z2080 u103 103),Z6078,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u58 (R u57 Z2953 57) 58),Z7126,(R u58 (R u57 Z2953 57) 58),(R u58 (R u57 Z2953 57) 58)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4566 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1469 u25 25) u61 61),Z5564,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨Z2325,(R Z6308 u80 80),Z2325,Z2325⟩,⟨Z3325,Z7384,Z3325,Z3325⟩⟩,⟨⟨Z916,Z4714,Z916,Z916⟩,⟨(R u96 Z1643 96),(R Z5743 u103 103),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2645,Z6562,Z2645,Z2645⟩,⟨Z3548,Z7562,Z3548,Z3548⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31185 ok31185)
