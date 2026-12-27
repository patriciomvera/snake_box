import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s28914 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 53328528793629) (lf 8043744273325080887326) (lf 53328528793629) (lf 53328528793629)) (node (lf 55531042086981) (lf 9372081016405773746266) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241481) (lf 990874387702579222) (lf 15638241481) (lf 15638241481))) (node (node (lf 1138699) (lf 12482723845) (lf 1138699) (lf 1138699)) (node (lf 8560118009301034123428) (lf 136351119769646) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480325) (lf 7010483400919983849484) (lf 15906480325) (lf 15906480325)) (node (lf 811091) (lf 990879885260718112) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 1144039658604183652) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010555477762724118670) (lf 1144016568389894202) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103972048137830297584173128) (lf 7969669057857863204878) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3514795)) (node (node (lf 18143888236557) (lf 1008923970718318620) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576115755) (lf 139653412798566) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701915) (lf 8560009907512451268628) (lf 69825498701915) (lf 69825498701915)) (lf 3522871))) (node (node (node (lf 1597575) (lf 3473785) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 6715398563727063498796) (lf 11476983971) (lf 11476983971)) (node (lf 7896134315035445444742) (lf 5460875833932270125068) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 109412288176133264657432618) (lf 8117396139432208695322) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 42334217805837) (lf 15033171973) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 117659958689846) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 7969741114352389636108) (lf 113813078204559) (lf 113813078204559)) (node (lf 2089143) (lf 8117414160427787976742) (lf 2089143) (lf 2089143))) (node (node (lf 100615985488019) (lf 1008906378532012060) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879686313) (lf 119860458373196) (lf 11879686313) (lf 11879686313)) (node (lf 9150593986187843141784) (lf 8117306060842591354894) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3244303)) (node (node (lf 51129237020685) (lf 94568603549726) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064438813) (lf 9298140910026889052236) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364418591) (lf 8117423157731438084116) (lf 69825364418591) (lf 69825364418591)) (lf 3260741))) (node (node (node (lf 122887) (lf 3539327) (lf 122887) (lf 122887)) (node (lf 88859811120685952419553286) (lf 138550008840236) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1646789) (lf 6936642381429482881036) (lf 1646789) (lf 1646789)) (node (lf 2072813) (lf 6789149504627947126816) (lf 2072813) (lf 2072813))) (node (node (lf 113811198828687) (lf 17046757502) (lf 113811198828687) (lf 113811198828687)) (node (lf 130304007577741) (lf 9150548930943806783542) (lf 130304007577741) (lf 130304007577741)) (node (lf 1843345) (lf 7010609501709550452748) (lf 1843345) (lf 1843345)) (node (lf 1024123) (lf 7969849224932702535736) (lf 1024123) (lf 1024123))) (node (node (lf 3825475609) (lf 688156) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930791) (lf 14362001492) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810525) (lf 8117423154432903200782) (lf 1810525) (lf 1810525)) (lf 3490077)) (node (node (lf 52229017165839) (lf 7896044219945569435678) (lf 52229017165839) (lf 52229017165839)) (node (lf 34638307647519) (lf 9150566958536455831630) (lf 34638307647519) (lf 34638307647519)) (node (lf 123709890961569) (lf 6789122477532624715798) (lf 123709890961569) (lf 123709890961569)) (lf 3473749))) (node (node (node (lf 1106053) (lf 1008893187010068510) (lf 1106053) (lf 1106053)) (node (lf 3288670245) (lf 100067235512366) (lf 3288670245) (lf 3288670245)) (node (lf 14698537163) (lf 675616916227932172) (lf 14698537163) (lf 14698537163)) (node (lf 2089199) (lf 7969840204539308245024) (lf 2089199) (lf 2089199))) (node (node (lf 1187983) (lf 1144027563976278094) (lf 1187983) (lf 1187983)) (node (lf 91277957943850287122169894) (lf 125356808634426) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232775720983) (lf 990868890144440332) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523735103) (lf 8117450202418946539582) (lf 8523735103) (lf 8523735103))) (node (node (lf 50029859676187) (lf 1144026463994478620) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515577) (lf 125358956118106) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 6789095454835348815892) (lf 68725987057693) (lf 68725987057693)) (lf 3375405)) (node (node (lf 105014166282395) (lf 918821191039942686) (lf 105014166282395) (lf 105014166282395)) (node (lf 1144019321196298398) (lf 1144040757645852756) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 13208364209916567371846) (lf 8117396137233185439766) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3440987)))) (node (node (node (node (lf 286731) (lf 3506539) (lf 286731) (lf 286731)) (node (lf 123705863954577) (lf 9150548917749667250206) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412634141899923931268) (lf 972854491970469900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150634525732254580904) (lf 6493974574551758274586) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9597722763) (lf 13690830853) (lf 9597722763) (lf 9597722763)) (node (lf 3959808043) (lf 9298086850338686091310) (lf 3959808043) (lf 3959808043)) (node (lf 15906480269) (lf 8117288045344570212364) (lf 15906480269) (lf 15906480269)) (node (lf 8389599349) (lf 8117315080136474017828) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268876947) (lf 10603446300) (lf 10268876947) (lf 10268876947)) (node (lf 8781505959783715618958) (lf 9298140900131284402234) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103972048137830297584074776) (lf 5903651735997144842254) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3211529)) (node (node (lf 33537051025429) (lf 1008926169741606940) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178115550791936065562) (lf 8265069198701746569292) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690001951) (lf 7010510426915794632724) (lf 53332690001951) (lf 53332690001951)) (lf 3277113))) (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 102266124582956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 6493893502061884063756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958091) (lf 8117423161029972967450) (lf 1958091) (lf 1958091))) (node (node (lf 112711552868493) (lf 15301640197) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238057828838834188) (lf 126456051843126) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15101190349) (lf 6789194529629104635916) (lf 15101190349) (lf 15101190349)) (node (lf 1144050660230742198) (lf 855775194974240806) (lf 1144050660230742198) (lf 1144050660230742198))) (node (node (lf 7895918115861830975622) (lf 1135007169977434140) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959840803) (lf 136353133035596) (lf 3959840803) (lf 3959840803)) (node (lf 52232909905947) (lf 6936768483318561112078) (lf 52232909905947) (lf 52232909905947)) (lf 3277077)) (node (node (lf 85837127663781805736280076) (lf 95668115193886) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 9298276018015710412876) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 8117459186528457113620) (lf 1843297) (lf 1843297)) (lf 3375437))) (node (node (node (lf 1171591) (lf 1089564) (lf 1171591) (lf 1171591)) (node (lf 127005338427555) (lf 963864884029325356) (lf 127005338427555) (lf 127005338427555)) (node (lf 1908937) (lf 7969660049559096819724) (lf 1908937) (lf 1908937)) (node (lf 15906676941) (lf 747685505382268960) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574581174406) (lf 1008918475643289676) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 130304812884109) (lf 9298140897932261146678) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107619411) (lf 7231979437793722482700) (lf 6107619411) (lf 6107619411)) (node (lf 2072701) (lf 990893079400251448) (lf 2072701) (lf 2072701))) (node (node (lf 10805780631) (lf 15301640220) (lf 10805780631) (lf 10805780631)) (node (lf 34638307581975) (lf 15435874388) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332555816989) (lf 990869989656068110) (lf 53332555816989) (lf 53332555816989)) (lf 3211553)) (node (node (lf 52228882915351) (lf 112160789856286) (lf 52228882915351) (lf 52228882915351)) (node (lf 11732696719070832541726) (lf 9371954909019137376334) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 827491) (lf 7969714098252183502870) (lf 827491) (lf 827491)) (lf 3424599))) (node (node (node (lf 1646727) (lf 1144001175831429150) (lf 1646727) (lf 1646727)) (node (lf 7046832169) (lf 9371765740242601426990) (lf 7046832169) (lf 7046832169)) (node (lf 8043708269824413548682) (lf 6493947545257412608012) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718415) (lf 7305766425083811184672) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879587985) (lf 139646903238740) (lf 11879587985) (lf 11879587985)) (node (lf 97318524510351) (lf 139650460008506) (lf 97318524510351) (lf 97318524510351)) (node (lf 12617996333166656897046) (lf 5903624714399380570126) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 17114710206) (lf 8117540274411494113342) (lf 17114710206) (lf 17114710206))) (node (node (lf 120407194820755) (lf 1008919572671741980) (lf 120407194820755) (lf 120407194820755)) (node (lf 11511308765289750265880) (lf 139652607492186) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718491165) (lf 8117261028144852451348) (lf 68725718491165) (lf 68725718491165)) (lf 3522861)) (node (node (lf 87421577519247) (lf 7896134291938117009438) (lf 87421577519247) (lf 87421577519247)) (node (lf 4765294659) (lf 8265123247394833252438) (lf 4765294659) (lf 4765294659)) (node (lf 15638257863) (lf 7969840199041750106134) (lf 15638257863) (lf 15638257863)) (lf 3162463)))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (node (lf 123156108132496) (lf 9150566932148176764958) (lf 123156108132496) (lf 123156108132496)) (node (lf 1630279) (lf 87967574769696) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 7969714100451206758426) (lf 893003) (lf 893003))) (node (node (lf 10403045515) (lf 13825531982) (lf 10403045515) (lf 10403045515)) (node (lf 11611234443) (lf 102266795671606) (lf 11611234443) (lf 11611234443)) (node (lf 52232104501263) (lf 7010501415318493364236) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389566549) (lf 8117423166527531106340) (lf 8389566549) (lf 8389566549))) (node (node (lf 84022336846697872777953286) (lf 1144001175226662940) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11215841098488869093392) (lf 9150611983537613340730) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709622509721) (lf 6493974567954688507918) (lf 123709622509721) (lf 123709622509721)) (lf 3326217)) (node (node (lf 51131384569883) (lf 1144037459110920220) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916399583387) (lf 1008918473160163404) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232909938767) (lf 7010591491709087449108) (lf 52232909938767) (lf 52232909938767)) (lf 3391803))) (node (node (node (lf 106501) (lf 3506557) (lf 106501) (lf 106501)) (node (lf 15369281699) (lf 113261241024556) (lf 15369281699) (lf 15369281699)) (node (lf 7047028807) (lf 8117206980551277395980) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 8117540254620284813338) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 16643981317) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390292621) (lf 9371864823832450269238) (lf 97318390292621) (lf 97318390292621)) (node (lf 1843407) (lf 7969786150348663422988) (lf 1843407) (lf 1843407)) (node (lf 8120901689) (lf 8117414165925346115632) (lf 8120901689) (lf 8120901689))) (node (node (lf 1253401) (lf 927843783054671900) (lf 1253401) (lf 1253401)) (node (lf 12416491669) (lf 117661569302606) (lf 12416491669) (lf 12416491669)) (node (lf 104576584816600607743361050) (lf 792711606051405838) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211543)) (node (node (lf 18144022454295) (lf 9371729702649489375262) (lf 18144022454295) (lf 18144022454295)) (node (lf 138551150198956) (lf 1135020364117213262) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510338137) (lf 990873288190951444) (lf 6510338137) (lf 6510338137)) (lf 3539277))) (node (node (node (lf 598023) (lf 10604290078) (lf 598023) (lf 598023)) (node (lf 8486322021408760414342) (lf 8043744281021662281772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107537483) (lf 5682272791614206427148) (lf 6107537483) (lf 6107537483)) (node (lf 15906480301) (lf 7969786161343779700768) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731791) (lf 963883578881130574) (lf 2214731791) (lf 2214731791)) (node (lf 8707709976289488486540) (lf 9371981917422762115126) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132995510293) (lf 8560145011103226118156) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852565098911132447113276) (lf 8117450201319434911804) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12416393365) (lf 17046683676) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091735) (lf 119861129461846) (lf 105015777091735) (lf 105015777091735)) (node (lf 68725718605901) (lf 6789077440436839301140) (lf 68725718605901) (lf 68725718605901)) (lf 3195173)) (node (node (lf 34636696838159) (lf 119857371365406) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015911243935) (lf 1144031961552699476) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076773038304280644) (lf 738672808569372694) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178841))) (node (node (node (lf 1646725) (lf 963864887183458348) (lf 1646725) (lf 1646725)) (node (lf 12416524455) (lf 9371783754641110941742) (lf 12416524455) (lf 12416524455)) (node (lf 12249124504285601153036) (lf 7969687071156861091852) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1958065) (lf 8560145022098342395936) (lf 1958065) (lf 1958065))) (node (node (lf 1543675923) (lf 1026938371710943318) (lf 1543675923) (lf 1543675923)) (node (lf 131404458762415) (lf 9371864826031473524794) (lf 131404458762415) (lf 131404458762415)) (node (lf 14564384919) (lf 8117234003248553295886) (lf 14564384919) (lf 14564384919)) (node (lf 8389599329) (lf 8560262135479863541828) (lf 8389599329) (lf 8389599329))) (node (node (lf 120409073868947) (lf 1144027563506122780) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639129) (lf 138553498501216) (lf 12416639129) (lf 12416639129)) (node (lf 139103322218701) (lf 6493974571253223391252) (lf 139103322218701) (lf 139103322218701)) (lf 3178801)) (node (node (lf 720663361889681550) (lf 9298086841542593069086) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 111063963566275) (lf 9298167937122211463254) (lf 111063963566275) (lf 111063963566275)) (node (lf 1908841) (lf 8117423158830949711894) (lf 1908841) (lf 1908841)) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 9150620975343705309214) (lf 2617548835) (lf 2617548835)) (node (lf 113812943986883) (lf 104460249186366) (lf 113812943986883) (lf 113812943986883)) (node (lf 909355) (lf 8117306067439661121562) (lf 909355) (lf 909355))) (node (node (lf 13624369291) (lf 14362386518) (lf 13624369291) (lf 13624369291)) (node (lf 12550758563) (lf 9371783759039157452854) (lf 12550758563) (lf 12550758563)) (node (lf 13893198023) (lf 6789149493632830849036) (lf 13893198023) (lf 13893198023)) (node (lf 2040023) (lf 792724800190939174) (lf 2040023) (lf 2040023))) (node (node (lf 84023517546408279781031942) (lf 12214255644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97318524526737) (lf 9372080998813587701818) (lf 97318524526737) (lf 97318524526737)) (node (lf 1117015867454570696) (lf 7969714093854136991758) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3260685)) (node (node (lf 33537319477261) (lf 1144040757645852700) (lf 33537319477261) (lf 33537319477261)) (node (lf 855787295844155546) (lf 8043744298613848326220) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232909873183) (lf 8117414150532183326740) (lf 52232909873183) (lf 52232909873183)) (lf 3522875))) (node (node (node (lf 1155205) (lf 3408255) (lf 1155205) (lf 1155205)) (node (lf 8412490009117514285188) (lf 123156845821996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 5903624713299868942348) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 6125057710773940551712) (lf 8389501005) (lf 8389501005))) (node (node (lf 81604190059559036492267526) (lf 16912449541) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511141) (lf 963870381587464246) (lf 103915728511141) (lf 103915728511141)) (node (lf 1843405) (lf 7969822179145682452492) (lf 1843405) (lf 1843405)) (node (lf 16712016057) (lf 972874282844225584) (lf 16712016057) (lf 16712016057))) (node (node (lf 5972893719) (lf 1116994970222805020) (lf 5972893719) (lf 5972893719)) (node (lf 12617973908) (lf 126457662455886) (lf 12617973908) (lf 12617973908)) (node (lf 14765744282) (lf 828740403070435342) (lf 14765744282) (lf 14765744282)) (lf 3326231)) (node (node (lf 18144022421519) (lf 8264961087021922041886) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216705591) (lf 9150548944137946316878) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332555800609) (lf 7305604289999667413014) (lf 53332555800609) (lf 53332555800609)) (lf 3490127))) (node (node (node (lf 598033) (lf 963857190602063902) (lf 598033) (lf 598033)) (node (lf 2751782949) (lf 9371927868729675431980) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 7010438364923710062604) (lf 13758980291) (lf 13758980291)) (node (lf 8523735119) (lf 7969822190140798730272) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288604689) (lf 1026933973664432206) (lf 3288604689) (lf 3288604689)) (node (lf 34637904994343) (lf 12482936890) (lf 34637904994343) (lf 34637904994343)) (node (lf 102762974726246480931749908) (lf 891789698342109196) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980345020) (lf 972880879913992252) (lf 16980345020) (lf 16980345020))) (node (node (lf 14564139161) (lf 981896874993221660) (lf 14564139161) (lf 14564139161)) (node (lf 12819292327) (lf 136353804124246) (lf 12819292327) (lf 12819292327)) (node (lf 68725987057749) (lf 675621314274443284) (lf 68725987057749) (lf 68725987057749)) (lf 3162407)) (node (node (lf 86441664369572614550765582) (lf 136350046027806) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 140200551833759) (lf 1135030259721961556) (lf 140200551833759) (lf 140200551833759)) (node (lf 129757943210180) (lf 8117360108436166410262) (lf 129757943210180) (lf 129757943210180)) (lf 3293529))) (node (node (node (lf 1384601) (lf 11678031918) (lf 1384601) (lf 1384601)) (node (lf 15637749925) (lf 117659421818926) (lf 15637749925) (lf 15637749925)) (node (lf 14832738507) (lf 6125039685380314759180) (lf 14832738507) (lf 14832738507)) (node (lf 130857723297968) (lf 891800693458386976) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10403094675) (lf 1008926172224684122) (lf 10403094675) (lf 10403094675)) (node (lf 105015105904783) (lf 9371873833230728282170) (lf 105015105904783) (lf 105015105904783)) (node (lf 53332287348821) (lf 6493929531958414721038) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293443) (lf 990900775981645894) (lf 3293443) (lf 3293443))) (node (node (lf 981886983952621714) (lf 136347495596060) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622825) (lf 138553766936676) (lf 16711622825) (lf 16711622825)) (node (lf 138553297944780) (lf 7305631310497920057364) (lf 138553297944780) (lf 138553297944780)) (lf 3309873)) (node (node (lf 855771350710796430) (lf 1026907583170641950) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 55531042021443) (lf 9372081014206750490710) (lf 55531042021443) (lf 55531042021443)) (node (lf 16712016103) (lf 8117459187627968741398) (lf 16712016103) (lf 16712016103)) (lf 3506533))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 286725) (lf 286725)) (node (lf 10625756950164884652056) (lf 8265105202209998159902) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 97926681079912863791333380) (lf 9372081019704308629600) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241449) (lf 8560280124589605617686) (lf 15638241449) (lf 15638241449))) (node (node (lf 1006739467) (lf 12483338298) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 138550143057966) (lf 1400875) (lf 1400875)) (node (lf 13758931085) (lf 7231844329804901122060) (lf 13758931085) (lf 13758931085)) (node (lf 811059) (lf 1044923081460269088) (lf 811059) (lf 811059))) (node (node (lf 10182728842672787832836) (lf 1144040758115811430) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8781505959783715651750) (lf 9371909862027747311674) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103971162662587912732344344) (lf 8117243010447808053262) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3547567)) (node (node (lf 33537319477275) (lf 1117010363385823260) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550665770) (lf 138555109113976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034719) (lf 7010501419716539875348) (lf 53332690034719) (lf 53332690034719)) (lf 3178809))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 93469629776035) (lf 95669054717996) (lf 93469629776035) (lf 93469629776035)) (node (lf 8486430125394151096454) (lf 5534662810227242549260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958125) (lf 7010609509406131847194) (lf 1958125) (lf 1958125))) (node (node (lf 80999653353768227677749252) (lf 15033475168) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 119858981978166) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405532684431) (lf 8117315066942334484492) (lf 131405532684431) (lf 131405532684431)) (node (lf 1892567) (lf 7231979452087373643814) (lf 1892567) (lf 1892567))) (node (node (lf 118208171532435) (lf 1026920777309929500) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879686289) (lf 123158993305676) (lf 11879686289) (lf 11879686289)) (node (lf 1117015867454455960) (lf 7305658328797149446158) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3260687)) (node (node (lf 51131384569877) (lf 774706002963824670) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860077) (lf 9371927886321861476428) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364353055) (lf 855765299369590804) (lf 69825364353055) (lf 69825364353055)) (lf 3162439))) (node (node (node (lf 188423) (lf 3342721) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 139649520484396) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564270277) (lf 7010429357724455305228) (lf 14564270277) (lf 14564270277)) (node (lf 1941709) (lf 7010510433512864399392) (lf 1941709) (lf 1941709))) (node (node (lf 6420178585566483398790) (lf 927853682350473292) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915460010125) (lf 9298122883533751631926) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008919579920498832) (lf 7231970430594467725324) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1040507) (lf 8117423177522647384120) (lf 1040507) (lf 1040507))) (node (node (lf 5972959257) (lf 14362001436) (lf 5972959257) (lf 5972959257)) (node (lf 34638441930775) (lf 14630469716) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332555817045) (lf 855762000834707470) (lf 53332555817045) (lf 53332555817045)) (lf 3522845)) (node (node (lf 52231030448159) (lf 8264979101420431556638) (lf 52231030448159) (lf 52231030448159)) (node (lf 69823216672815) (lf 9298140911126400680014) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101304993) (lf 6936696430122569564182) (lf 15101304993) (lf 15101304993)) (lf 3490133))) (node (node (node (lf 1187975) (lf 1035914784774340638) (lf 1187975) (lf 1187975)) (node (lf 3825541157) (lf 819750795330633774) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 8559964867118130970636) (lf 13893197963) (lf 13893197963)) (node (lf 1958095) (lf 8117414157129253093408) (lf 1958095) (lf 1958095))) (node (node (lf 10805715085) (lf 117656670355540) (lf 10805715085) (lf 10805715085)) (node (lf 91277957943849737030778894) (lf 126456320278586) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106488855) (lf 8560280119092047478796) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523604031) (lf 882809986878046270) (lf 8523604031) (lf 8523604031))) (node (node (lf 50031738724379) (lf 113255335444508) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279136297) (lf 126458467762266) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556749) (lf 6936669407425293664276) (lf 68725718556749) (lf 68725718556749)) (lf 3440941)) (node (node (lf 88521357582479) (lf 7896125284738862252062) (lf 88521357582479) (lf 88521357582479)) (node (lf 1144019321196232862) (lf 1135043453861691476) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13208364209916567371814) (lf 828744801116946454) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3473755)))) (node (node (node (node (lf 548875) (lf 3539307) (lf 548875) (lf 548875)) (node (lf 88521290481808) (lf 9298122870339612098590) (lf 88521290481808) (lf 88521290481808)) (node (lf 1026930679425286276) (lf 972859989528608790) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909421) (lf 6789122479731647971354) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 13691297868) (lf 10403029131) (lf 10403029131)) (node (lf 11745468587) (lf 9150548926545760272430) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 720652912501719052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121131109) (lf 8117360116132747804708) (lf 8121131109) (lf 8121131109))) (node (node (lf 83572884127876) (lf 86867055984668) (lf 83572884127876) (lf 83572884127876)) (node (lf 8781505959233624260750) (lf 9371927876426256826426) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103972048137830297449857048) (lf 7010456380421731205134) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3227913)) (node (node (lf 51129237069845) (lf 1135026961187029020) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124557991190806554) (lf 9371873843126332932172) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701903) (lf 8117315071340380995604) (lf 69825498701903) (lf 69825498701903)) (lf 3309881))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 10773348921001831055364) (lf 9150422824656682041388) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 6936615359831718608908) (lf 1646665) (lf 1646665)) (node (lf 1958059) (lf 855768597904474138) (lf 1958059) (lf 1958059))) (node (node (lf 774698310208405636) (lf 15301910628) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90673421238059478307602444) (lf 136351656640566) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695949) (lf 6936768482219049484300) (lf 1695949) (lf 1695949)) (node (lf 2039929) (lf 972868785286086694) (lf 2039929) (lf 2039929))) (node (node (lf 7896026202252887867526) (lf 1144014369366392860) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3959840787) (lf 138552156323916) (lf 3959840787) (lf 3959840787)) (node (lf 104576584825608357357961290) (lf 7010555459613533536270) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3293461)) (node (node (lf 85837127663780156267462668) (lf 783713202218582046) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091067) (lf 963883575726997582) (lf 16980091067) (lf 16980091067)) (node (lf 53332690051161) (lf 891794096388620308) (lf 53332690051161) (lf 53332690051161)) (lf 3440973))) (node (node (node (lf 1237127) (lf 1105948) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 1116987273641623596) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638143177) (lf 8117234002149041668108) (lf 15638143177) (lf 15638143177)) (node (lf 15906676909) (lf 8560036935707285307424) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842271574514024582) (lf 1117004866834595916) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 6936768500368374268044) (lf 9371927874227233570870) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51133264076869) (lf 7969849200743446724620) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566525) (lf 1044936275599802424) (lf 8389566525) (lf 8389566525))) (node (node (lf 12416393367) (lf 15435874332) (lf 12416393367) (lf 12416393367)) (node (lf 11437260579666835947558) (lf 16643981396) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 51133398294605) (lf 1044913185855619086) (lf 51133398294605) (lf 51133398294605)) (lf 3244321)) (node (node (lf 34636696870927) (lf 113260301500446) (lf 34636696870927) (lf 34636696870927)) (node (lf 105015911309487) (lf 9150621001731984375886) (lf 105015911309487) (lf 105015911309487)) (node (lf 843875) (lf 8117288050842128351254) (lf 843875) (lf 843875)) (lf 3473751))) (node (node (node (lf 1187973) (lf 11543085061) (lf 1187973) (lf 1187973)) (node (lf 7046897705) (lf 102266258800686) (lf 7046897705) (lf 7046897705)) (node (lf 1679437) (lf 6789095450437302304780) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 7969849211738563002400) (lf 17114718383) (lf 17114718383))) (node (node (lf 1319057) (lf 981902375437156438) (lf 1319057) (lf 1319057)) (node (lf 105015240155303) (lf 7600977394952135344186) (lf 105015240155303) (lf 105015240155303)) (node (lf 12617996332616565440534) (lf 6124985643284297842702) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8523849849) (lf 972881979425620030) (lf 8523849849) (lf 8523849849))) (node (node (lf 102815008776331) (lf 1026933971449659420) (lf 102815008776331) (lf 102815008776331)) (node (lf 11511308765289750265880) (lf 125359358771296) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123709890977997) (lf 693635712783958036) (lf 123709890977997) (lf 123709890977997)) (lf 3408175)) (node (node (lf 105014032031895) (lf 8043708244528061857822) (lf 105014032031895) (lf 105014032031895)) (node (lf 13356277955) (lf 9150566962934502342742) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 8117414151631694954518) (lf 128108608413863) (lf 128108608413863)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008894837821472912) (lf 9298140884738121613342) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 56630687948871) (lf 103360737558588) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 8117288053041151606810) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 688133) (lf 11476787339) (lf 11476787339)) (node (lf 11745452195) (lf 837769591886659638) (lf 11745452195) (lf 11745452195)) (node (lf 12322920488879339946054) (lf 8117306059743079727116) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852564565) (lf 990882084283973668) (lf 7852564565) (lf 7852564565))) (node (node (lf 84023517438318590189256710) (lf 11543085084) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1369121227842846736) (lf 9371972912422530613306) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 136903762043033) (lf 6789122473134578204686) (lf 136903762043033) (lf 136903762043033)) (lf 3178765)) (node (node (lf 18143888187405) (lf 1035953265466703900) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911211163) (lf 1117004865827668044) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451415) (lf 7969822183543728963604) (lf 69825364451415) (lf 69825364451415)) (lf 3440955))) (node (node (node (lf 172037) (lf 3539325) (lf 172037) (lf 172037)) (node (lf 11611218085) (lf 11543412780) (lf 11611218085) (lf 11611218085)) (node (lf 5973286981) (lf 639588119208902668) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 972862188216320026) (lf 8389501029) (lf 8389501029))) (node (node (lf 918828891648401540) (lf 16644087928) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460059301) (lf 927841584434233398) (lf 103915460059301) (lf 103915460059301)) (node (lf 15101190289) (lf 8117360102938608271372) (lf 15101190289) (lf 15101190289)) (node (lf 66527500640313) (lf 7969849220534656024624) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1677910037) (lf 102260219002908) (lf 1677910037) (lf 1677910037)) (node (lf 12684927125) (lf 119860592590926) (lf 12684927125) (lf 12684927125)) (node (lf 104576584825607806998102042) (lf 7010591488410552565774) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227927)) (node (node (lf 18144022454287) (lf 6863008537417445982238) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564735) (lf 1144027563506171982) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 5903651740395191353366) (lf 53332690018337) (lf 53332690018337)) (lf 3408207))) (node (node (node (lf 598021) (lf 10604306462) (lf 598021) (lf 598021)) (node (lf 8486322024707362447494) (lf 8265105209906579554348) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 6107553867) (lf 5903633720499123699724) (lf 6107553867) (lf 6107553867)) (node (lf 8523735143) (lf 8117360113933724549152) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473615) (lf 963883579015348302) (lf 3288473615) (lf 3288473615)) (node (lf 8707709974640019669132) (lf 9372080996614564446262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327135043605) (lf 7305793435686459179020) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127525053) (lf 7969885255928744820796) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14563877013) (lf 927853678659469340) (lf 14563877013) (lf 14563877013)) (node (lf 12819308727) (lf 123159664394326) (lf 12819308727) (lf 12819308727)) (node (lf 51133398229021) (lf 7010438369321756573716) (lf 51133398229021) (lf 51133398229021)) (lf 3227941)) (node (node (lf 52228882882575) (lf 123155906297886) (lf 52228882882575) (lf 52228882882575)) (node (lf 140200551866543) (lf 1008926169741606996) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 6936723451720333836310) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211609))) (node (node (node (lf 1253521) (lf 1026915279751708679) (lf 1253521) (lf 1253521)) (node (lf 15637749927) (lf 112161863598126) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939107644646129676) (lf 8117261023746805940236) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941737) (lf 7305793446681575456800) (lf 1941737) (lf 1941737))) (node (node (lf 1812111379) (lf 1035945570965700694) (lf 1812111379) (lf 1812111379)) (node (lf 131403519221903) (lf 927843783457488954) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430036119) (lf 666610816484802574) (lf 14430036119) (lf 14430036119)) (node (lf 211114689232992) (lf 990899676470018116) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 120409073868939) (lf 117653516222492) (lf 120409073868939) (lf 120409073868939)) (node (lf 16711622839) (lf 139653010145376) (lf 16711622839) (lf 16711622839)) (node (lf 123160135155916) (lf 6789122476433113088020) (lf 123160135155916) (lf 123160135155916)) (lf 3211569)) (node (node (lf 855771900802187414) (lf 9371873817837565493278) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1613893) (lf 9371954913417183887446) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 855766398881218582) (lf 66527500755045) (lf 66527500755045)) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (node (lf 3422855203) (lf 9298275992726942973982) (lf 3422855203) (lf 3422855203)) (node (lf 118211393151171) (lf 990910671921840216) (lf 118211393151171) (lf 118211393151171)) (node (lf 811083) (lf 8117315074638915878938) (lf 811083) (lf 811083))) (node (node (lf 7453250302387237781643) (lf 14362402902) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 112162400469046) (lf 12550758539) (lf 12550758539)) (node (lf 13893197967) (lf 6936723446222775697420) (lf 13893197967) (lf 13893197967)) (node (lf 2039991) (lf 6936804525309719674918) (lf 2039991) (lf 2039991))) (node (node (lf 87421443301523) (lf 918834384642424860) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702701) (lf 113263388508236) (lf 11879702701) (lf 11879702701)) (node (lf 1008925627905540248) (lf 8117288046444081840142) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3293453)) (node (node (lf 51129505521677) (lf 1135043453861691420) (lf 51129505521677) (lf 51129505521677)) (node (lf 103366643761306) (lf 8265105227498765598796) (lf 103366643761306) (lf 103366643761306)) (node (lf 69825364451359) (lf 846758100114833428) (lf 69825364451359) (lf 69825364451359)) (lf 3309887))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 125355869110316) (lf 1368103) (lf 1368103)) (node (lf 1646791) (lf 6124985642184786214924) (lf 1646791) (lf 1646791)) (node (lf 8389500973) (lf 7010501426313609642016) (lf 8389500973) (lf 8389500973))) (node (node (lf 81605370651179753903570950) (lf 16912523388) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318390243469) (lf 1008906378532257846) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101173905) (lf 8117396131735627300876) (lf 15101173905) (lf 15101173905)) (node (lf 16711884985) (lf 990888681353740336) (lf 16711884985) (lf 16711884985))) (node (node (lf 2214797333) (lf 1144016568389681180) (lf 2214797333) (lf 2214797333)) (node (lf 12349374612) (lf 136353267253326) (lf 12349374612) (lf 12349374612)) (node (lf 120960977551514) (lf 8117414147233648443406) (lf 120960977551514) (lf 120960977551514)) (lf 3375389)) (node (node (lf 34636831121431) (lf 9150404802561591132190) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638576082975) (lf 9298122896727891165262) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321697) (lf 8117261029244364079126) (lf 6510321697) (lf 6510321697)) (lf 3375445))) (node (node (node (lf 598041) (lf 963857190736281630) (lf 598041) (lf 598041)) (node (lf 3288670247) (lf 9371954890327439704108) (lf 3288670247) (lf 3288670247)) (node (lf 14698520779) (lf 7305586270103599759372) (lf 14698520779) (lf 14698520779)) (node (lf 8523735087) (lf 8117396142730743578656) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956877) (lf 1035941172919189582) (lf 9731956877) (lf 9731956877)) (node (lf 26941189316623) (lf 117660227125306) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400518164) (lf 8117540246923703418892) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104060407996) (lf 990895278423507004) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 7969822190145161576596) (lf 1035940071326973980) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819292311) (lf 138552827412566) (lf 12819292311) (lf 12819292311)) (node (lf 53332555767837) (lf 5903651739295679725588) (lf 53332555767837) (lf 53332555767837)) (lf 3227943)) (node (node (lf 86441664369572064459407374) (lf 138549069316126) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551768223) (lf 1144037459110920276) (lf 140200551768223) (lf 140200551768223)) (node (lf 129757943210148) (lf 792716004097916950) (lf 129757943210148) (lf 129757943210148)) (lf 3342681))) (node (node (node (lf 1646745) (lf 1008901983103090734) (lf 1646745) (lf 1646745)) (node (lf 12416589993) (lf 119858445107246) (lf 12416589993) (lf 12416589993)) (node (lf 13758980237) (lf 6493974566855176880140) (lf 13758980237) (lf 13758980237)) (node (lf 958563) (lf 8560181050895361425440) (lf 958563) (lf 958563))) (node (node (lf 10403111059) (lf 1008926172358901850) (lf 10403111059) (lf 10403111059)) (node (lf 105015105872015) (lf 963872580610719802) (lf 105015105872015) (lf 105015105872015)) (node (lf 66526426882133) (lf 6789077437138304417806) (lf 66526426882133) (lf 66526426882133)) (node (lf 3416479) (lf 990910671586295896) (lf 3416479) (lf 3416479))) (node (node (lf 981886983952621706) (lf 138546787287068) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16711622809) (lf 139653278580836) (lf 16711622809) (lf 16711622809)) (node (lf 138553499295948) (lf 7969714097152671875092) (lf 138553499295948) (lf 138553499295948)) (lf 3408183)) (node (node (lf 1318945) (lf 1116979577060229150) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 9298167939321234718810) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257865) (lf 891795195900248086) (lf 15638257865) (lf 15638257865)) (lf 3359079))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 548869) (lf 548869)) (node (lf 10625756950164884619280) (lf 8412679154799943008286) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907840311491) (lf 9298276031209849946212) (lf 125907840311491) (lf 125907840311491)) (node (lf 16712016073) (lf 1044917583902130198) (lf 16712016073) (lf 16712016073))) (node (node (lf 1812045835) (lf 963872583764852794) (lf 1812045835) (lf 1812045835)) (node (lf 3154485291) (lf 139649654702126) (lf 3154485291) (lf 3154485291)) (node (lf 15906611405) (lf 7305631306099873546252) (lf 15906611405) (lf 15906611405)) (node (lf 679987) (lf 7010510435711887654948) (lf 679987) (lf 679987))) (node (node (lf 83418980732527781374738436) (lf 819741997224149020) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781442908838841073806) (lf 8265123232001670463546) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103972048137830297584173080) (lf 675618015739559950) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 3383707)) (node (node (lf 51129505521691) (lf 1135024762163740700) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550665754) (lf 139654620758136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001999) (lf 6494001592850987663380) (lf 53332690001999) (lf 53332690001999)) (lf 3211577))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 100067101294636) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 5903597691702104670220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 8117414153830718210074) (lf 1941707) (lf 1941707))) (node (node (lf 81000833945388945089052676) (lf 15033171975) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90671650296583557193433100) (lf 123157516910646) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1071970524325265550) (lf 747674510265991180) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1892535) (lf 7969849215037097885734) (lf 1892535) (lf 1892535))) (node (node (lf 118209782210711) (lf 1035927976698888220) (lf 118209782210711) (lf 118209782210711)) (node (lf 797232803100295312) (lf 125358016593996) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1794139) (lf 8117315068041846112270) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 51131384569869) (lf 6715398556030482104350) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 9298167931624653324364) (lf 68723570860061) (lf 68723570860061)) (node (lf 105784551419033653416149022) (lf 8560145015501272629268) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260743))) (node (node (node (lf 319495) (lf 1105925) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 918828887621337132) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638012101) (lf 7231790286609372577804) (lf 15638012101) (lf 15638012101)) (node (lf 1941677) (lf 7969741125347505913888) (lf 1941677) (lf 1941677))) (node (node (lf 7600770206283894702214) (lf 112159246417996) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130304812884133) (lf 9371909859828724056118) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 8117414146134136815628) (lf 5839167571) (lf 5839167571)) (node (lf 1007707) (lf 855785090578890808) (lf 1007707) (lf 1007707))) (node (node (lf 5973155865) (lf 14630469660) (lf 5973155865) (lf 5973155865)) (node (lf 31339772698647) (lf 15033172052) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555817037) (lf 891790797853736974) (lf 53332555817037) (lf 53332555817037)) (lf 3522847)) (node (node (lf 17044242358287) (lf 9150422816960100646942) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216672799) (lf 9371927887421373104206) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101272225) (lf 7010483406417541988374) (lf 15101272225) (lf 15101272225)) (lf 3539285))) (node (node (node (lf 1253511) (lf 1116979578067157022) (lf 1253511) (lf 1253511)) (node (lf 7046766629) (lf 7896026214343152943150) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 5903651734897633214476) (lf 14698504387) (lf 14698504387)) (node (lf 1958063) (lf 846764697184600096) (lf 1958063) (lf 1958063))) (node (node (lf 11879456909) (lf 123154228576340) (lf 11879456909) (lf 11879456909)) (node (lf 97318524510375) (lf 136351925076026) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232641372183) (lf 1044912086343991308) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544365527102) (lf 8117459209618201296958) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50031738740763) (lf 963883575726948380) (lf 50031738740763) (lf 50031738740763)) (node (lf 1405154423445192728) (lf 136354072559706) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 51132995575837) (lf 7010456383720266088468) (lf 51132995575837) (lf 51132995575837)) (lf 3457325)) (node (node (lf 105014166282391) (lf 9150503881753393463326) (lf 105014166282391) (lf 105014166282391)) (node (lf 1144019320927797406) (lf 1144050653250650196) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 13208337187768711561254) (lf 7010609507207108591638) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 1008894837821472912) (lf 9371909846634584522782) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1026932878448541828) (lf 972862188551864346) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893027) (lf 6936696432321592819738) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 13825064965) (lf 11476770955) (lf 11476770955)) (node (lf 11611234467) (lf 9298140893534214635566) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 8560009903114404757516) (lf 1695823) (lf 1695823)) (node (lf 8121131093) (lf 8117396144929766834212) (lf 8121131093) (lf 8121131093))) (node (node (lf 1237015) (lf 1116979577059786780) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 9298167921729048674362) (lf 1450033) (lf 1450033)) (node (lf 123709622509769) (lf 8117261024846317568014) (lf 123709622509769) (lf 123709622509769)) (lf 3260681)) (node (node (lf 33537051025421) (lf 1144034160575987740) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559979) (lf 963882476215369804) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332689936415) (lf 7010555462912068419604) (lf 53332689936415) (lf 53332689936415)) (lf 3326265))) (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (node (lf 10773348923201055662084) (lf 9371783753541599313964) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4899528773) (lf 7010402336126691033100) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 8117450182627737239578) (lf 1663147) (lf 1663147))) (node (node (lf 918813498284261508) (lf 15436128358) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390292645) (lf 138550679928886) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214353) (lf 7010555458514021908492) (lf 13893214353) (lf 13893214353)) (node (lf 8121032793) (lf 990883183795601446) (lf 8121032793) (lf 8121032793))) (node (node (lf 7896026205551489900678) (lf 12482723868) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685090981) (lf 139651667968076) (lf 12685090981) (lf 12685090981)) (node (lf 104576584825608357357961242) (lf 7969786151448175050766) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326229)) (node (node (lf 85837127663781805736230924) (lf 7895990176750040891422) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139100906021037) (lf 981897974504915022) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338141) (lf 8117540251321749930004) (lf 6510338141) (lf 6510338141)) (lf 3457357))) (node (node (node (lf 1368199) (lf 139646903238684) (lf 1368199) (lf 1368199)) (node (lf 6715398561535624495238) (lf 1135001672419541036) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 666609716973174796) (lf 1663051) (lf 1663051)) (node (lf 16980484301) (lf 6789194540624220913696) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 1144026464464650316) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 9298167919530025418806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51133264076821) (lf 8117423153333391573004) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389500989) (lf 8117423179721670639676) (lf 8389500989) (lf 8389500989))) (node (node (lf 14563877015) (lf 16643981340) (lf 14563877015) (lf 14563877015)) (node (lf 11437260579116744491030) (lf 16912449620) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 68725718605909) (lf 5903633724897170210836) (lf 68725718605909) (lf 68725718605909)) (lf 3277089)) (node (node (lf 52228882915343) (lf 10603888670) (lf 52228882915343) (lf 52228882915343)) (node (lf 105015911309471) (lf 9298276019115222040654) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876069) (lf 720658410059857942) (lf 1876069) (lf 1876069)) (lf 3490135))) (node (node (node (lf 1253509) (lf 11543814188) (lf 1253509) (lf 1253509)) (node (lf 11342766245) (lf 837765193840148526) (lf 11342766245) (lf 11342766245)) (node (lf 12249124504285601153092) (lf 6936669403027247153164) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040714415) (lf 8117423164328507850784) (lf 16040714415) (lf 16040714415))) (node (node (lf 1450129) (lf 1008923973201428566) (lf 1450129) (lf 1450129)) (node (lf 97318524477583) (lf 918836584202731578) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564384967) (lf 6493920524759159963662) (lf 14564384967) (lf 14564384967)) (node (lf 8523849825) (lf 990896377935134782) (lf 8523849825) (lf 8523849825))) (node (node (lf 120407194820747) (lf 1117005965339246620) (lf 120407194820747) (lf 120407194820747)) (node (lf 1405189058262794264) (lf 126458870415456) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 139103322218715) (lf 8559982885914686996500) (lf 139103322218715) (lf 139103322218715)) (lf 3457327)) (node (node (lf 105014032031887) (lf 8265069173412979130398) (lf 105014032031887) (lf 105014032031887)) (node (lf 13624713411) (lf 9298140915524447191126) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 846759199626461206) (lf 131407143297191) (lf 131407143297191)) (lf 3342687)))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 123156108083344) (lf 9371927861033094037534) (lf 123156108083344) (lf 123156108083344)) (node (lf 98530627489893313900199942) (lf 972881979761164350) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909411) (lf 720660609083113498) (lf 909411) (lf 909411))) (node (node (lf 13624270987) (lf 1089620) (lf 13624270987) (lf 13624270987)) (node (lf 12550791339) (lf 8264979114614571089974) (lf 12550791339) (lf 12550791339)) (node (lf 12322920488879339945998) (lf 8560027917512914272268) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2089209) (lf 7231916401692590342182) (lf 2089209) (lf 2089209))) (node (node (lf 84023517546404981246148614) (lf 1144008871808172060) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1369121227708629008) (lf 9298276008120105762874) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 136904298930377) (lf 6936696425724523053070) (lf 136904298930377) (lf 136904298930377)) (lf 3195149)) (node (node (lf 33537319477269) (lf 1144039658134208540) (lf 33537319477269) (lf 33537319477269)) (node (lf 104466222637226) (lf 1135019264605585484) (lf 104466222637226) (lf 104466222637226)) (node (lf 52232909938719) (lf 8117396136133673811988) (lf 52232909938719) (lf 52232909938719)) (lf 3473723))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (node (lf 15369314469) (lf 117659287601196) (lf 15369314469) (lf 15369314469)) (node (lf 7047028805) (lf 5534689831825006821388) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 990876586725834778) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 16643981319) (lf 1171471) (lf 1171471)) (node (lf 95119232770189) (lf 9150512902146787754038) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695889) (lf 792710506539778060) (lf 1695889) (lf 1695889)) (node (lf 13872496542763149099064) (lf 8117423173124600873008) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2214797335) (lf 963872580610506780) (lf 2214797335) (lf 2214797335)) (node (lf 103366442385556) (lf 123159127523406) (lf 103366442385556) (lf 103366442385556)) (node (lf 121510733373595) (lf 7969822180245194080270) (lf 121510733373595) (lf 121510733373595)) (lf 3277079)) (node (node (lf 34636831121435) (lf 100066161770526) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638576148527) (lf 8043744299713359953998) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338081) (lf 6936669408524805292054) (lf 6510338081) (lf 6510338081)) (lf 3440975))) (node (node (node (lf 204817) (lf 927828393583034398) (lf 204817) (lf 204817)) (node (lf 8486322024707295297670) (lf 9150548925446248644652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107521035) (lf 6493929530858903093260) (lf 6107521035) (lf 6107521035)) (node (lf 7449927759) (lf 792721501656055840) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 1008919575154917454) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488437388) (lf 112162668904506) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726248130400632900) (lf 8117450174931155845132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980476124) (lf 891816086621175868) (lf 16980476124) (lf 16980476124))) (node (node (lf 12416458905) (lf 112155823800348) (lf 12416458905) (lf 12416458905)) (node (lf 12416639143) (lf 125358687682646) (lf 12416639143) (lf 12416639143)) (node (lf 68725718605853) (lf 7305586274501646270484) (lf 68725718605853) (lf 68725718605853)) (lf 3260709)) (node (node (lf 52231030431767) (lf 125354929586206) (lf 52231030431767) (lf 52231030431767)) (node (lf 140200551866527) (lf 1135026961187029076) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076771388835266596) (lf 8117315072439892623382) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227993))) (node (node (node (lf 1384593) (lf 1144008872278605868) (lf 1384593) (lf 1384593)) (node (lf 11879653541) (lf 113261375242286) (lf 11879653541) (lf 11879653541)) (node (lf 12249124504285601103884) (lf 693631314737446924) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1941681) (lf 8560172043696106668064) (lf 1941681) (lf 1941681))) (node (node (lf 1812127763) (lf 1117010364258517078) (lf 1812127763) (lf 1812127763)) (node (lf 105015105904807) (lf 8412643141396086767674) (lf 105015105904807) (lf 105015105904807)) (node (lf 118761685827734) (lf 5682272792713718054926) (lf 118761685827734) (lf 118761685827734)) (node (lf 3162371) (lf 8560280149878373056580) (lf 3162371) (lf 3162371))) (node (node (lf 837756402512576650) (lf 119852807913500) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 136901614297257) (lf 126459138850916) (lf 136901614297257) (lf 136901614297257)) (node (lf 138553499295962) (lf 6936696429023057936404) (lf 138553499295962) (lf 138553499295962)) (lf 3244337)) (node (node (lf 855771900802187406) (lf 963857187447930910) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 42336097181763) (lf 9150621006130030886998) (lf 42336097181763) (lf 42336097181763)) (node (lf 15638257893) (lf 8117450180428713984022) (lf 15638257893) (lf 15638257893)) (lf 3424613)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 11208532131) (lf 9372062969021915398174) (lf 11208532131) (lf 11208532131)) (node (lf 127007486173379) (lf 118753900347480) (lf 127007486173379) (lf 127007486173379)) (node (lf 811051) (lf 7010555466210603302938) (lf 811051) (lf 811051))) (node (node (lf 1155085) (lf 14630469637) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 113261912113206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893165199) (lf 7010510422517748121612) (lf 13893165199) (lf 13893165199)) (node (lf 2089191) (lf 8117396146029278461990) (lf 2089191) (lf 2089191))) (node (node (lf 100615985504407) (lf 927841584031383580) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702697) (lf 13690896460) (lf 11879702697) (lf 11879702697)) (node (lf 1117015867454570648) (lf 720654012013346830) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3162383)) (node (node (lf 51131384602653) (lf 1144050653250650140) (lf 51131384602653) (lf 51131384602653)) (node (lf 104466155389082) (lf 9150548943038434689100) (lf 104466155389082) (lf 104466155389082)) (node (lf 69825364418639) (lf 7231979442191768993812) (lf 69825364418639) (lf 69825364418639)) (lf 3350935))) (node (node (node (lf 1351813) (lf 3473791) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 126455380754476) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 6493920523659648335884) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 8117306070738196004896) (lf 7315497005) (lf 7315497005))) (node (node (lf 81605370723237347941498886) (lf 16912539772) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915728511117) (lf 1135007169977679926) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679505) (lf 828739303558807564) (lf 1679505) (lf 1679505)) (node (lf 136904835801273) (lf 7010609525898806263864) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3825410069) (lf 13690830876) (lf 3825410069) (lf 3825410069)) (node (lf 12617810068) (lf 138552290541646) (lf 12617810068) (lf 12617810068)) (node (lf 120960977551514) (lf 846754801579950094) (lf 120960977551514) (lf 120960977551514)) (lf 3440925)) (node (node (lf 52229017165847) (lf 9371765731446508404766) (lf 52229017165847) (lf 52229017165847)) (node (lf 69823216705583) (lf 9371909873022863589454) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510288929) (lf 693636812295585814) (lf 6510288929) (lf 6510288929)) (lf 3391829))) (node (node (node (lf 598057) (lf 981871589245796382) (lf 598057) (lf 598057)) (node (lf 3825541159) (lf 9298276000423524368428) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 7969669056758351577100) (lf 13758980235) (lf 13758980235)) (node (lf 7449731119) (lf 828750298675085344) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715087) (lf 1117005966212005966) (lf 10805715087) (lf 10805715087)) (node (lf 34637904994319) (lf 119859250413626) (lf 34637904994319) (lf 34637904994319)) (node (lf 1761367) (lf 972854491634925580) (lf 1761367) (lf 1761367)) (node (lf 139104060407996) (lf 7305793463174249873470) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1269787) (lf 1117004865827602460) (lf 1269787) (lf 1269787)) (node (lf 12282290327) (lf 139652339056726) (lf 12282290327) (lf 12282290327)) (node (lf 68725987057741) (lf 6125012668180596998164) (lf 68725987057741) (lf 68725987057741)) (lf 3260711)) (node (node (lf 88521357615255) (lf 139648580960286) (lf 88521357615255) (lf 88521357615255)) (node (lf 860289795624386718) (lf 1135032458745249876) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 129757741613220) (lf 6936804516513626652694) (lf 129757741613220) (lf 129757741613220)) (lf 3359067))) (node (node (node (lf 1646761) (lf 12214902838) (lf 1646761) (lf 1646761)) (node (lf 15637815465) (lf 123156980039726) (lf 15637815465) (lf 15637815465)) (node (lf 112713566560397) (lf 6789122472035066576908) (lf 112713566560397) (lf 112713566560397)) (node (lf 958547) (lf 8117540257918819696672) (lf 958547) (lf 958547))) (node (node (lf 84672462880915) (lf 1144034161046044762) (lf 84672462880915) (lf 84672462880915)) (node (lf 131403384938639) (lf 1008908577555513402) (lf 131403384938639) (lf 131403384938639)) (node (lf 66526963769431) (lf 6936651389728249266190) (lf 66526963769431) (lf 66526963769431)) (node (lf 3449251) (lf 1044953867785846872) (lf 3449251) (lf 3449251))) (node (node (lf 981886983751221386) (lf 139646433132572) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1116994424628641944) (lf 136354877866086) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 53332690034775) (lf 8117288049742616723476) (lf 53332690034775) (lf 53332690034775)) (lf 3424567)) (node (node (lf 18144022470681) (lf 1134993975838146590) (lf 18144022470681) (lf 18144022470681)) (node (lf 55530505183301) (lf 9371954915616207143002) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638257833) (lf 8117540252421261557782) (lf 15638257833) (lf 15638257833)) (lf 3408231))))) (node (node (node (node (node (lf 155659) (lf 3457387) (lf 155659) (lf 155659)) (node (lf 123705863954585) (lf 8486466131094915432478) (lf 123705863954585) (lf 123705863954585)) (node (lf 918844288368394372) (lf 9372081032898448162936) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16712016041) (lf 6125039693076896153626) (lf 16712016041) (lf 16712016041))) (node (node (lf 1812062219) (lf 1116994971229945914) (lf 1812062219) (lf 1812062219)) (node (lf 3959791659) (lf 9150512897748741242926) (lf 3959791659) (lf 3959791659)) (node (lf 14832738445) (lf 7969714092754625363980) (lf 14832738445) (lf 14832738445)) (node (lf 13651140117477859147826) (lf 7231871364596804927524) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 10182981044251920580612) (lf 837756396002066460) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8781505959783715651726) (lf 9150566947541339553850) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103972048106303450790821912) (lf 8559964868217642598414) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3178761)) (node (node (lf 15944730714125) (lf 1144031961552699420) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550600218) (lf 139654889193596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701911) (lf 6789149498030877360148) (lf 69825498701911) (lf 69825498701911)) (lf 3227961))) (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 10773096719422698307588) (lf 9371765739143089799212) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8486466157489772093574) (lf 6124958620587021942796) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941675) (lf 846761398649716762) (lf 1941675) (lf 1941675))) (node (node (lf 81000834017446539126980612) (lf 15033491552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 125356540198966) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893214409) (lf 8560036924712169029644) (lf 13893214409) (lf 13893214409)) (node (lf 1761463) (lf 8117423167627042734118) (lf 1761463) (lf 1761463))) (node (node (lf 6715326495144419672198) (lf 1116992771199516700) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959873587) (lf 126457528238156) (lf 3959873587) (lf 3959873587)) (node (lf 52233044189211) (lf 747675609777618958) (lf 52233044189211) (lf 52233044189211)) (lf 3227925)) (node (node (lf 85837127663781805736280084) (lf 6862972508620426952734) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 9371954907919625748556) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658228184424664186910) (lf 8117450179329202356244) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3342663))) (node (node (node (lf 581639) (lf 229381) (lf 581639) (lf 581639)) (node (lf 100617059360931) (lf 9371873825534146887724) (lf 100617059360931) (lf 100617059360931)) (node (lf 1777865) (lf 7305577262904345001996) (lf 1777865) (lf 1777865)) (node (lf 16980484325) (lf 8117315077937450762272) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842263877932630150) (lf 963882479369502796) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 130303739076749) (lf 8265123229802647207990) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 846753702068322316) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 972878680890736696) (lf 1007675) (lf 1007675))) (node (node (lf 10268893333) (lf 15033171996) (lf 10268893333) (lf 10268893333)) (node (lf 30239992635415) (lf 15301640276) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057755) (lf 972855591146553358) (lf 68725987057755) (lf 68725987057755)) (lf 3178785)) (node (node (lf 34636696870935) (lf 9371783745845017919518) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216607263) (lf 9298167932724164952142) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709823844512) (lf 7305631311597431685142) (lf 123709823844512) (lf 123709823844512)) (lf 3408215))) (node (node (node (lf 1384583) (lf 1144001175697211422) (lf 1384583) (lf 1384583)) (node (lf 3825606697) (lf 9150404811357684154414) (lf 3825606697) (lf 3825606697)) (node (lf 14698504331) (lf 6125012663782550487052) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 7231979448788838760480) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187981) (lf 136348502523988) (lf 1187981) (lf 1187981)) (node (lf 105015240155307) (lf 138550948364346) (lf 105015240155307) (lf 105015240155307)) (node (lf 12617996333166656897094) (lf 5534689832924518449166) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 17114718399) (lf 891817186132803646) (lf 17114718399) (lf 17114718399))) (node (node (lf 102815008776339) (lf 981897974504865820) (lf 102815008776339) (lf 102815008776339)) (node (lf 1405189058262908952) (lf 138553095848026) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 68725718556701) (lf 7969687075554907602964) (lf 68725718556701) (lf 68725718556701)) (lf 3506477)) (node (node (lf 105014166282383) (lf 927828390294700062) (lf 105014166282383) (lf 105014166282383)) (node (lf 1597507) (lf 1144052852273938516) (lf 1597507) (lf 1597507)) (node (lf 13208364209366475784230) (lf 7305757412386998288406) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3539291)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 123156108132504) (lf 8265123216608507674654) (lf 123156108132504) (lf 123156108132504)) (node (lf 1026932878649892996) (lf 972865487086747680) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1007725) (lf 7010483408616565243930) (lf 1007725) (lf 1007725))) (node (node (lf 13624254603) (lf 13825515598) (lf 13624254603) (lf 13624254603)) (node (lf 12550774955) (lf 9372062977818008420398) (lf 12550774955) (lf 12550774955)) (node (lf 43435743043599) (lf 6789140486433576091660) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389566565) (lf 8117414159328276348964) (lf 8389566565) (lf 8389566565))) (node (node (lf 47832447049751) (lf 1134993975837704220) (lf 47832447049751) (lf 47832447049751)) (node (lf 11215841098488869093392) (lf 9371954898024021098554) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136904298930391) (lf 693632414249074702) (lf 136904298930391) (lf 136904298930391)) (lf 3293449)) (node (node (lf 51129237069837) (lf 1135030259721961500) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559963) (lf 981896874993287244) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701855) (lf 8117360107336654782484) (lf 69825498701855) (lf 69825498701855)) (lf 3359035))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 112161729380396) (lf 11611185315) (lf 11611185315)) (node (lf 5973286983) (lf 7969633027961332547596) (lf 5973286983) (lf 5973286983)) (node (lf 130857723052202) (lf 8117459189826991996954) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 7527046280383705464964) (lf 15436144742) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915728511147) (lf 139650191573046) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695945) (lf 7231916387398939181068) (lf 1695945) (lf 1695945)) (node (lf 8121032761) (lf 8117396151526836600880) (lf 8121032761) (lf 8121032761))) (node (node (lf 7896026205551422750854) (lf 918836583665713180) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685090965) (lf 13825114190) (lf 12685090965) (lf 12685090965)) (node (lf 104576584825608357357895706) (lf 8117360104038119899150) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162391)) (node (node (lf 1302559) (lf 9150368773764572102686) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 1035941170838667342) (lf 16980091053) (lf 16980091053)) (node (lf 53332690051105) (lf 972858889681436692) (lf 53332690051105) (lf 53332690051105)) (lf 3490125))) (node (node (node (lf 1630343) (lf 10603446277) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 1144008871808499756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302231115) (lf 8559955859918876213260) (lf 5302231115) (lf 5302231115)) (node (lf 16980484269) (lf 7010555469509138186272) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140973581) (lf 113258623828046) (lf 1140973581) (lf 1140973581)) (node (lf 8707655931444491223180) (lf 9371954895824997842998) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972254741) (lf 855760901323079692) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389369917) (lf 855787289602146364) (lf 8389369917) (lf 8389369917))) (node (node (lf 10805780629) (lf 16912449564) (lf 10805780629) (lf 10805780629)) (node (lf 105015777091751) (lf 17046683732) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133398294557) (lf 6124994653782087483412) (lf 51133398294557) (lf 51133398294557)) (lf 3178789)) (node (node (lf 52231030431771) (lf 117658348077086) (lf 52231030431771) (lf 52231030431771)) (node (lf 140200551866551) (lf 9372081009808703979598) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731139018789) (lf 8560009908611962896406) (lf 57731139018789) (lf 57731139018789)) (lf 3539287))) (node (node (node (lf 1384581) (lf 11543830572) (lf 1384581) (lf 1384581)) (node (lf 11879653543) (lf 9150422825756193669166) (lf 11879653543) (lf 11879653543)) (node (lf 12249052438445024641036) (lf 7010456379322219577356) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1958121) (lf 855771896439357472) (lf 1958121) (lf 1958121))) (node (node (lf 1204243) (lf 1008923973335646294) (lf 1204243) (lf 1204243)) (node (lf 105015240155279) (lf 9150503897146556252218) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441649815) (lf 7010429358823966933006) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523817057) (lf 891820484667686980) (lf 8523817057) (lf 8523817057))) (node (node (lf 120409073901723) (lf 1135020364117164060) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639145) (lf 136354475212896) (lf 12416639145) (lf 12416639145)) (node (lf 139103053766861) (lf 6125039689778361270292) (lf 139103053766861) (lf 139103053766861)) (lf 3522863)) (node (node (lf 105014031999119) (lf 9150512888952648220702) (lf 105014031999119) (lf 105014031999119)) (node (lf 13624729795) (lf 9371927891819419615318) (lf 13624729795) (lf 13624729795)) (node (lf 15503777959) (lf 7969849206241004863510) (lf 15503777959) (lf 15503777959)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 9371954882630858309662) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 990896378270679102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909387) (lf 8560009910810986151962) (lf 909387) (lf 909387))) (node (node (lf 11476885643) (lf 1106004) (lf 11476885643) (lf 11476885643)) (node (lf 11745452171) (lf 9150422830154240180278) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644899552838074382) (lf 6494001588452941152268) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2040039) (lf 8117360117232259432486) (lf 2040039) (lf 2040039))) (node (node (lf 84023517546408279848181766) (lf 11677319196) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97318524526761) (lf 9372062984415078187066) (lf 97318524526761) (lf 97318524526761)) (node (lf 136904298930329) (lf 7010483402019495477262) (lf 136904298930329) (lf 136904298930329)) (lf 3244301)) (node (node (lf 51129505521685) (lf 1117019159478976540) (lf 51129505521685) (lf 51129505521685)) (node (lf 104466222637210) (lf 1144026463994544204) (lf 104466222637210) (lf 104466222637210)) (node (lf 69825364451407) (lf 7010609506107596963860) (lf 69825364451407) (lf 69825364451407)) (lf 3506491))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 15369347237) (lf 119858310889516) (lf 15369347237) (lf 15369347237)) (node (lf 7047159881) (lf 5682263784414951669772) (lf 7047159881) (lf 7047159881)) (node (lf 7315693613) (lf 8560280126788628873242) (lf 7315693613) (lf 7315693613))) (node (node (lf 43433863667727) (lf 16644104312) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915460059277) (lf 9371873831031705026614) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679561) (lf 7010591487311040937996) (lf 1679561) (lf 1679561)) (node (lf 16712016089) (lf 855780692532379696) (lf 16712016089) (lf 16712016089))) (node (node (lf 3825410071) (lf 1008908577555300380) (lf 3825410071) (lf 3825410071)) (node (lf 12617973924) (lf 125358150811726) (lf 12617973924) (lf 12617973924)) (node (lf 14765744330) (lf 8117396132835138928654) (lf 14765744330) (lf 14765744330)) (lf 3293463)) (node (node (lf 52229017165851) (lf 7896026205547059920926) (lf 52229017165851) (lf 52229017165851)) (node (lf 34638576148511) (lf 8265105228598277226574) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321753) (lf 7010456384819777716246) (lf 6510321753) (lf 6510321753)) (lf 3457359))) (node (node (node (lf 335889) (lf 927828393717252126) (lf 335889) (lf 335889)) (node (lf 1384489) (lf 9371909854331165917228) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 6789077436038792790028) (lf 13893214411) (lf 13893214411)) (node (lf 7449927727) (lf 7010591498306157215776) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 1008919575289135182) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 113262180548666) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632852) (lf 8117459182130410602508) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980476092) (lf 8117540273311982485564) (lf 16980476092) (lf 16980476092))) (node (node (lf 14563942553) (lf 963882476215304220) (lf 14563942553) (lf 14563942553)) (node (lf 105015642742935) (lf 126458199326806) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332555767885) (lf 8117243013746342936596) (lf 53332555767885) (lf 53332555767885)) (lf 3309861)) (node (node (lf 52231030431759) (lf 126454441230366) (lf 52231030431759) (lf 52231030431759)) (node (lf 105015642808479) (lf 1144034160575987796) (lf 105015642808479) (lf 105015642808479)) (node (lf 128108474179749) (lf 747680007824130070) (lf 128108474179749) (lf 128108474179749)) (lf 3277145))) (node (node (node (lf 1646737) (lf 11677319173) (lf 1646737) (lf 1646737)) (node (lf 12416524453) (lf 11677630510) (lf 12416524453) (lf 12416524453)) (node (lf 13758980293) (lf 8559982881516640485388) (lf 13758980293) (lf 13758980293)) (node (lf 1908913) (lf 8117459193125526880288) (lf 1908913) (lf 1908913))) (node (node (lf 10134659219) (lf 1144031962022789206) (lf 10134659219) (lf 10134659219)) (node (lf 96218744414351) (lf 9150512904345811009594) (lf 96218744414351) (lf 96218744414351)) (node (lf 1777753) (lf 5903633721598635327502) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 8117540278809540624454) (lf 3195139) (lf 3195139))) (node (node (lf 981871590588432522) (lf 123151745450012) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 136901614297241) (lf 136354743648356) (lf 136901614297241) (lf 136901614297241)) (node (lf 1135030266232520908) (lf 7010483405318030360596) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3260721)) (node (node (lf 855771900802154638) (lf 1008893184392724510) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 55530236715075) (lf 9298276023513268551766) (lf 55530236715075) (lf 55530236715075)) (node (lf 136904835916005) (lf 882787996645490710) (lf 136904835916005) (lf 136904835916005)) (lf 3457381)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 9372080983420424912926) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 120952923603036) (lf 127008023109831) (lf 127008023109831)) (node (lf 614443) (lf 8117360110635189665818) (lf 614443) (lf 614443))) (node (node (lf 42333143965709) (lf 14630821978) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 12214501430) (lf 1417261) (lf 1417261)) (node (lf 16040714383) (lf 7231871351402665394188) (lf 16040714383) (lf 16040714383)) (node (lf 2089175) (lf 7010609516003201613862) (lf 2089175) (lf 2089175))) (node (node (lf 118208171548823) (lf 963870381587218460) (lf 118208171548823) (lf 118208171548823)) (node (lf 11879702673) (lf 117661435084876) (lf 11879702673) (lf 11879702673)) (node (lf 1117012018962432152) (lf 8560009904213916385294) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3211535)) (node (node (lf 33537050976269) (lf 1144052852273938460) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 8265123241897275113548) (lf 1548349) (lf 1548349)) (node (lf 52232641437727) (lf 7969849205141493235732) (lf 52232641437727) (lf 52232641437727)) (lf 3547567))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 136350985551916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012103) (lf 6789068428839538032652) (lf 15638012103) (lf 15638012103)) (node (lf 1941733) (lf 8560027928508030550048) (lf 1941733) (lf 1941733))) (node (node (lf 96217938927759) (lf 17046741118) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304812916909) (lf 1144014369366638646) (lf 130304812916909) (lf 130304812916909)) (node (lf 1843401) (lf 8560117989505461846028) (lf 1843401) (lf 1843401)) (node (lf 136904768684216) (lf 8117414170323392626744) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 5972893717) (lf 13825064988) (lf 5972893717) (lf 5972893717)) (node (lf 1499191) (lf 139651802185806) (lf 1499191) (lf 1499191)) (node (lf 14698496154) (lf 7969849201842958352398) (lf 14698496154) (lf 14698496154)) (lf 3473693)) (node (node (lf 34636831121423) (lf 102265185058846) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216705567) (lf 8265123242996786741326) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305049) (lf 6493974572352735019030) (lf 15101305049) (lf 15101305049)) (lf 3424597))) (node (node (node (lf 79791760605869320014184452) (lf 1008893186875850782) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046766631) (lf 6863008546213539004462) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 8117243009348296425484) (lf 13893198019) (lf 13893198019)) (node (lf 1958119) (lf 7010609512704666730528) (lf 1958119) (lf 1958119))) (node (node (lf 11879456911) (lf 1117005966346223694) (lf 11879456911) (lf 11879456911)) (node (lf 34637770711055) (lf 123157785346106) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232775721031) (lf 8560262104693537964044) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089087) (lf 7969876249829001691198) (lf 2089087) (lf 2089087))) (node (node (lf 32437673631771) (lf 1135019264605519900) (lf 32437673631771) (lf 32437673631771)) (node (lf 855785096552431766) (lf 123159932829786) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 53332555702301) (lf 6493947549655459119124) (lf 53332555702301) (lf 53332555702301)) (lf 3309863)) (node (node (lf 88521357615247) (lf 7600977379558972555294) (lf 88521357615247) (lf 88521357615247)) (node (lf 1144019321196298414) (lf 1135033558256894036) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1892455) (lf 7010591492808599076886) (lf 1892455) (lf 1892455)) (lf 3391835))) (node (node (node (lf 7379454317793767374980) (lf 1116992772206690358) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15637881001) (lf 126455514972206) (lf 15637881001) (lf 15637881001)) (node (lf 14832738501) (lf 6936696424625011425292) (lf 14832738501) (lf 14832738501)) (node (lf 958515) (lf 972865486751203360) (lf 958515) (lf 958515))) (node (node (lf 1220629) (lf 1144037459580928096) (lf 1220629) (lf 1220629)) (node (lf 131404458745999) (lf 1135009369000935482) (lf 131404458745999) (lf 131404458745999)) (node (lf 66526963769429) (lf 7010438366023221690382) (lf 66526963769429) (lf 66526963769429)) (node (lf 3482023) (lf 1044956066809102428) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236565) (lf 981902372551442460) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 138553901154406) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 720657310548230164) (lf 53332690034767) (lf 53332690034767)) (lf 3473719)) (node (node (lf 18144022470673) (lf 1144001175227105310) (lf 18144022470673) (lf 18144022470673)) (node (lf 55531042054213) (lf 9298276025712291807322) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712016101) (lf 972859989193064470) (lf 16712016101) (lf 16712016101)) (lf 3424615))))))
set_option maxRecDepth 524288 in
private def p28914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9424885f1111e412e3318678a09300ec01e833ca07b38246b8818718f5381e81e8561114535be34a88be98f3381c63c81871add411e3c78837104e1b4437688a3207a2122822c2af0c5d410e2fc90418cbe19e2648c03b007200f4648503f8b36168c44f8f0b111d40f62b484b9111540ee26485930a591ede40787b6a07300ec01c90370b9e36966d28cd1032639c281bc03b007200fc6ce8e670326332281ad03318fe061c706503382fe064c636503180d600ec01e829506160cec1ce81df1ea1360e3638289076a0e0a648cd831c76064c648502f8d2a0f82816c039007a0c6c14582cea0573dac3ca4f339e661a1a777c4131ddd40a601d803d204f0dcc19d47098e12017a812c2e905de0e72811c665052a0f2c185502180d601bc19247ff8ffe207c3da501f8bfe176280ec6ed11451fde40787f6a0370f1454850198ca61782385c81d0e16017a80bc9a9077a26fa7f5c05f1fd6089a3fac7f5103e20b280ac14b00fd1f463e8872f90461cba809c51700fd40462098b26a01f3f4c3f1500d8e9608127f9c1551fe5204e41588130d0d1f4e3e98725904a1c92805c40116451c2638a87089723151c5c84b9f97a6158c5cf4787903a1e1c1b64b918aa215345c8500981e2044a803d0070afa15fc2c08bbca00f401c5e4859117e5401e2c98597176d40165df859d17d1400e5f7858517892ed62c3858b176940065b98b5f0b262d4a5d2d00120062e942a58bd8a007150c2a28b94a0032fec5d0855717a93ffe0a681269ffb3edc3ba4ffb898201fa3bec81f0ef9205640f88150d0d1f5640e87d48e3b208c38e4fe59ff63f945f64ffb8b2616745e14ff995ce0ee45564ff79fa61e5238ac8250e293fd60ab8ff381d201fa7f8c0eb00fd3fbe5bd86ed16d53fb63dd84d69fd71d443844fe99e1e1dea3a9c81d0ea53f9e070807e8fcb056403f417b8b26132429687e50fde1e5c41f83870c321b920bcc17b004605e27f2c59717753f8e18d8fe18cca0c1a7efc3871fb214ca7eec261044d3f6e362832702ca3c5c2968fd98f321e7c3f347c9903e1f223dcc7ef0f713f5e076807e9e7f1b1c0b185531e7d3f563cf87989fa7203c4004f7b8c423dec3ca4f778d8e0ee47bb4fd18d8e0c9c1db83829f9f3c944134fcd899215f42954f818b963e027e5c0df01893f26087834c9f8f104c2f04fc58c821b5a7e1c55f1f8318f47c54fbf830a065c6b24fbd814210042394fbb888a01fa7dccfb907351c36386805e9f7318b429e4fb7903a1e1a3ecc7d90f171fac3c54fb5899213a23b0c3d30dd11c163828760900f201c31048298c8a11847cd46d98ada1b6237dc6fb10513ece0508ce09f630a543174faf9f2218ba7d6c29507a60e527d5c8370fb93ea614d817307353e9e33086e89f4b02dc68e4fa3821e37ca7d0c0fb025d14761e683968a33146403d851c9f3f0f543744f9d82de14fa121c2430615080e0bf82029f37198c317446388c6117c01748058b96179a401c705100618823b5c62105c22014415876a9f331b443108827106e200a7cbc26f05d60c92380c7010fc93e5641587de9f2702640b88465005d3e4622e8459005d3c8e79187de9f1f00ac0bb4f839f0620ea7c6c82f0f5b203c3d64f8b889e3e2605084709f0f194471f4f85898e152c2954f6d81820a541e883068edf0a5418346ff9eda20d2247c5cb0f221e5437d86ff0ed61ff440382e30bce123c31047038e061dba7c1c81f0ffd3c2678486209f03104c2f34f7f9002203c3e54f7d8c421f8c7bdc80f100d3de61e683949e3f3c7c3724f77864e0e0a7bac289064e0e2a7b9c4c509cd3dc629584710fba20dc3d44f6f8fba3db641b88269ed7203c3b64f6981960324011807302513d9e026824d0cce3d2a7b2c36b00be1e24386c80d0e193d8e1f584229ec303a410a4203827603cc08182030e4a20943a44f5f824e1a9c0944f538076054403f4e7b8bd610fc7a945ed8bda18ba73ac21d047139ce73484311ce1392e7258e7b085a39d2725c431086a39ca71fc28f0c5d38e671c8e4b04b238fa71cc25f04ca38e27a9c04d1ea53d76026827100fd3d6e13383649eb302ac0568f57851619447aac45b0c5d3d4e128802d08493d460aa820a9e9f013c21f807e815700e40554f4d8ee61d4641287509e8f01347a34f4b84da013410e82509e930bac7a24f4784a2006403f4f45809a09bc12947a390461e8a7a1c6c11e8214bc1c287dd0cfe1c1441386d09e831b043c787970e0a1c0441387e50a5a14bc33e86110da13cf6363845102c63cf4382878f0fba3cfe1c486850a613cf63d484709e77191c36b4f398d860f143724f37889201fa79ac60d0da2209c382878f10220e0c30e86868c1b1834309868707063cce40a881f0f253cc636183bf1e323c4437246fd8aca100434980a10b9217543fa86fd0ec61eac797cf0d0c3e11ca796c0730a3520263d786210e022022795c66d09493ca60b4816d005d3c9e785853f08ca108a792c8370f1d3c8e37d88389e43113c2384f0d8c7a3c3278fcf11070d3c760f982ef03e13c6e22d853c9e331b0c1df815f07420a1c1c34f1782ca0e2a78ac405005d3c4e23085369e2320e4787c82b0f213c3605082a89e17118429f4f0990562012783c32707113c1641b8834842302840d4420f841e01cc1084f038b0a113c780c4130925) (ReplayFast.packedGroup 6 0xe7c36b4f5f81f63d7a83dc4fb09cd41e632386d4a0ef1c0440550758c8e1762839c4011fb541c604880c29f33113c7cc506f81f6052c093506d860e0c241498250a0d7139c834c7c90fc1419e14a8394a0cb0efc3cc87de8d6b17cc35a50638122032a830c5f31eeb18d47ba4ecb8d621ab47654efd9dfa3b1a7edc54b1fb61fea82fc237066d41767ca87faa0b73dbc36850598c761b4282bc1150df31cbc37c50558c9a1b52829c0911f95414604880c4a09f03ec0ba481b907a20ec7e987c91036139c2f884f70d7d15162a284511021413633586e88423080410850478ae61b5281fc64d207715bc36a503381c20322818c7b70fc53bf63578efca033193436d500989921544228852a9fe715ac29b4f998d820a241d28f989fbf131c7eec4530a553f6e26a87bf0fc13f3607d81269f0b1de418a4f75880217427b8c6330da11ed63da87c909cd3da606f80c89eb30a143f64f3f9e121ff279ec1411ec91fee22887fa891f19742474f358aa63cf2793c6c71fbd3c5e3628f709e0f1b0479a4f03809240c2751c3191d45369e2288f3e90870edc7ed417b8d8e05ea307c0391eb11836307860c906f013c79346fd8c7a1bf2415c6c71e2d209632a8f029047065c6d3481f832a40ca40ec0432011206e2e59018903309ec7f948178d8640ea408c6c51f99203e01a8fdc901b012c7b442438526090a403c3b51ee91fee3628f848bcb172c2f243878d8e0e1a2e8c5c90ba1040e01981028bc3172c2f04229806a08a2115c0350455089e01a8226880700dc20140a78062029a051c0310145029601880a4822b010c08a41138086044a08cc0430231045e02181168223010c08841078066041a05cc041017102f602080bc8177010405d423f808a08fa116c035045909060228240820b00cc08247f38d8e3c1a20ac0470829105e02384168f7b20ac3de47ef90561fca387c8370e1d1e9641b87fa8f4320343d0475d901a1d723aac80d0ea91c6640687188eef20343bb4723901a1c8a3cfc80d0f491d6e40e875a8e6720743994727903a1c9a3c0c79f0f011da63cf87688e8b1e7c3a247438f3e1d0a3e6c7ef0f991f0e3f787c28f5f1fbc3d747418fde1d023f6c80f100d1efe40f87be8f3b1e743f647db8f3a1f6a3f5c79d10851e9e3ce87a68f371fac3cd47798fd61de23afc7eb0ebd1d5e3f587568def209437b46f590461bd23f4c8230fd11d6641187588d0f206c343480b90321a1a388c8170d0d1c3e40886868c43202c310405f8e22017a383c70f00bd1be6383805e80271be400946f78dee004a81cc4010c6a1a4c239809d05a608942ea4f1f877a196c361816305123c7a3ccc7990f3e210437247df8b360efc0b283850d0a1b0c1c3861f0c321b9441c882b0fbe14ca1c1c6c707050e2e363838a870b1b1c1c243898d8e0e22368c6c10da11b9636186e48a5f1b1429745338d8a14ca295c6c50a5514b6362852c8a631b1429845d38b92174a2eac5c90ba90fbe02783ee8933013c24c4e2d809238b27ffc04b1ffd3f2e0248fca9fc70a2c7f147618cd61d827afc04b1ebd3d9e1368f669ec7013c7b14f6d8cda3db27d0c04b1f4139d61368e749cf709cc73d424d809a0932127c04d049d0946026825084ab013412a4425809e1092214c04f0851108e02784228843013c2104427809e109a129c04d04a508e601e8238816300e405840ad807202b2085c03b0215031e02480c6819701240654129809604a2095c04b025504be025812e825b012c09640c980920322061c0490185031602480c4815f00e405740b3807202ca093c04b024d102601f8408880f00fc203440d807e1032205c03f0815103e01f840e9e8f01247a34bf18d822fc21bbc6c106ed407e31f901ea05b191481646f58dea004a818c0c30126404e04a862e9e8f038424d8e2c9d470a2c07080e7060a3a167a582ce893312641f7c3ef084538b604a80c49c0f0a541e5830697e31b143638b08977716845dd43778d8a1b0c600437586ee0dd25e3cbc70b16161c5dd4bc7978e16745f84ba1999a36840c98e6c972b055c10a495f887a110c1f845158a2a404a3eec7dd12be2e542a78ba09b4f05fc0c98c7286eb0dd403f4c9196fe104c5ad485190a2065c0cd8c4c90a336c40c98ce0906b32046bb81a11cd920066878cf3030e30ca3eec7dd0aca154c5ea47dd92f6152c4c5478f9b4e38b40c38cd48edb276c5b88201129d178e2e58657047a178a3b2c13d1ec91c16382878e80c322ec360803f203e018481688ab10da18cc347902910fa1d94441828707461a5445f90471eed1d96814887d007e407c455868f0c66199436082950d2a412445f839f1092381c3688827106e1f7441a8765073a05743b683c510a205bc44f903b0f231a6444c476d909200f401d833b205201b4035806f00e21a5c35c8f47206240e464847658d2a22fc1e8838f10a240fc79c86530d2e22b22f3c80f0ec9018645d803f203e00ec0308019007a01bc6b786df0bce22ac43c88830b92196c14483bd2052093443e83df0d2e0c9c456823d1d463a142e785e30ffa2004415880f0f221dfc7bb834b073e0d8419a45e79ade1b0401f901f00d601bc45588790b9218cc347865b2052412443e839f07521a5c1e1832510da212445682851c0e08f4368882f104e203c41b876d100220d417185e70bc6)) (q (ReplayFast.packedGroup 6 0x17410b82191c8617ac12782d7045a0fde02c805d0ea21dcc18843e7885a39a402c805300a201741fb86f5042e086472185eb049e0b5c18840118022020c38a422b81f2042a008c01105420294735800b00b6016402e842b081e11ac05387171f6e12ec256401180ea0a8402c805d0b9a0f9c23580a70e2e1d4c1148217001a004410c8e4309760294735800b085608ac2f48dc487cf0f9c38ac0e11a2d0f9e21580a51cd6002c1f38dc5098217a6278851a89670a8404e80a51cd6002c02d805900ba10ac11487510ea61e1438b80a3021620d42df84ad8a461aac35e836d1cad0f9e2e682a100ba12b4114874f0016014c028842b080e00ac1f3810b0dea03c46bb44ad821a02d403a80a51cd610ac10b800d00220864721840707da08ac1f585bf096639a47368e6f03ee14dc24881d313d6279c2a589de84570294735800b00b60174215851b0a46137435586bd0bee08ac72b82510f060cfc1b544178bae102a05ec47f080d02962178e69009e10cc73384371ce2002c02c842b014a3d8c246849d1a2e105c2358483095a320402f808304e609e413e8e431c76393c16d82a1017a1c540534417885e39a42198e6707ff10ac89940a5885e39a421b85e91ce1002e0058e6b0866399c2178e6907d610ac203800b1cd610cc733842f1cd20fac21b8e710856102c25580a4815f022c05640a58bea108a005c0a50016054c0a680af1aee10ac2e684b1082e103c73383ff07fa2c7220bcdc50906121c7338e6d085a1344734849d1cde345c0fb85ad03a627da052c0af0962054c0a68dc5015e02947a6842b082e12ac2078e67164a0fec5a3400b82a605346e280af014a12347a68d7701e2056472b80790856320438f8e69085a399c2558407081e44a401685cd1c760f9c3aa800b09ca39ba20bc5ff0a31002e3d1800b0456177c20b4755990201743a7822d054219dc727422b80b6014c028872f0dea045410c833f0ea9002e02d805d0012002c115874f0f461cbc20b81150bbe0cfc1a2875584a2390a38fc48d093a39bc68b8083225502962468059085639c47398435093a399c7378d1707d6074c203846b090611fc6408835010602ec05287158e2a1c7a394cb2d0aba2e1a38cc6eb0dde2dc2057cf4d085602bc7338435085a39c473485e9084d02be7a680730856421473987190cee44a472780af1c751c660a68dc502a635dc078805b08fe120c41a87190e4f1c5c39381028e33054c7a6847f090620d4640871908d6009c21590851cd205346e28d7701e201cc02d8059014a020c68b80c5035e39bc27281032216044a38cc42b1e9a4214739814d1b8a054c6bb80f100b6016402e840708d611fc2418c81106a102c2e685d71c76040c39487190eaa0294004822a9e9b054c6bb814d00e610ac28891311e9a130a899c3eb080d44c625585110a2644c434f912ca2631a7c737913116e62dbc2cb86eb16be40fc5b851318afe162c5b48b85207e44be3788b86a25b2cec59a86ef167d3d3626e8dc5091a10ac897912d1c7644a47a6512f885639c473984350836101c733512d89ba371424686771c9e02bc7a6ce67085a39a424e8d1703ee39bc0e9808113a616b473640af8856103c20385cd004e3d3414f82a1015e32027a6c05900ba08b47a68314817b020c05e408180b601640e9881d0e6a1c8c05d80810106320424380aca257016c02c81d301e202ec390873302220cfc1a28e7b1c853eee04480db01891e9e13b823880bf00fc7dd400f8e1a017c39a87a7022a003c20a51298bae103a893c5931e3d449651f83a315c9448e27e857d09cd44861938f06a23f021c05d511d82a20cf288dc4cd020944661a8812ca22f0d440a5837ca22b0864113511385de037c192434f869e0bac85b509587360e5c34d9094a223038c059510f829204b2886c10322171c943985109844a3c32883c65b0dc944160e28d16a2070eac36b862707354406132870ca19b1a4486650ff874e416287ec4c509d141663489058a1f718d486e50f987960a541ce50f788a211ca87acfab0e750eb632783ad0dad43ce07d8128a1e30dcc19c50ef8c560e72876c22507e61772875c61f071543a62e48814a1cf0a2c16850e585160c1a871c28b0c5d43862928574a1bf131c29650dd8802175286dc23706794366229865d092d435e231862e8e0702dc22782e30e06188285ad0b50dd143562f885e2a1a71ef43e350d182c605ea867c6591e71433631c86d089d3043c27d84e8a19713ec26a505b8c72416a864c10f082613aa863c147024d431611b85da9fa3172c40a4f598cba3d621ccc29b07310cd614383a31fa10ab61568334a18701f403c8522a183043c7da50778c3a41da85fc62d05a142f61938384a1773d041c250b9829a04b285bc27104a542d63158394a1670e4c31750b182aa0df2857c4e31df142b60af8384a1570e3c0bc50a99bfe06e46a342c5858a18ba853c149024d41ee262907aa14b08dc32585dca14701cc29150a187561b7284fc287070d4276336862ea137131426a5099871e0f8284bc39b212b0a541f250938126032a848c28f0729423e04680aaa11b08bc1664ff388b63fca845c741035142263fb85d0a10f1c04296508587d61082841c63509f21a4c26285570802135423687ad0f811f363e6880aa1031a2c26484fb20e541fe2b89054a0fb) (ReplayFast.packedGroup 6 0x82a8c9c219047d1f4e02880ac8a0f10ec24e8420820b04143e9850685ab121c05742cb8596189c16a51918bae18228c7c15906f9463607180aaa3171a5c1be518987d610e4203518784fe01fa8c2c36b23071e2c39b50f383ba43ca05dc083019e02ea8c0c5ff0c7e19e27ddc08901b602b2434cfbb07a2453a433c86910ce01fa8bfc6690dd145f607c9170802f005c00f807ea2f7005400e807ea2f30fb4204408f84fe1822046c08d011e18ba3ecc7d906d9447e0e2911ea25307b48384ba5829a43ca5cfc0db01552e4601c80e300fd256624d849f0c5d01561d7805492ab25545d28b9f0ab215745c7495597222e923eec66922521ba2251c7dd094625542b3856312b1255625189750ad22e3a251c5550a9a15444aa44a18942128c31742f385d20bcc317515f89c6044a155c25d22bd0a961528613055545de21f85eb07dd45d63c58364a20300d409c8043086e44027ffc0fb1ffd45ce131834306c945c60a9810a9e5b01dc796479f804a030a20ad10b020900163cf870d000a1052806c0d9201945be321848aa2db024c17480c69e6f03b479b516b806e10cc38640bd888202f240fc81f186e060c6205169875e1b5a8b3c2cd05a6039405651658fde1ff28b1cadf07722a928b0c13301e204428afc34106c945760068226a2b700f401c82d2a2b31c34359878906d9455e0a98522a2ab051c07b810aa2a7058c572511da23a0df27f5c2191fd5454600e80630159453e04480c6a29b05240f2820a834f0e140d3914b8e821e5a8a4c5c30da9451e067870ca28b1c7405c5143889218228a0c023015944fe09a81128f431e8439a513d8a922d0a89dc61f0a6144e6255893ea26f181c03f5135864244ce13f8678a26320e47878384a01b1c2c806512b8b3a27b25dbc5a3176d401636f9007200944a60f684a4a2470c6c33c50c58c46189c183440b87d6102a842c27104a1416e2649122a06f0a641ca4f4f8bba09e42ec4f4d9a3a37340e88e6e9ce719d4338862e9ce32c941cd4e6988b615ac29d4e6782de37ee1ce8b258c5a14fa52ac4c90a65292e20085d0949319044efc3ab0dad1e8e804855120b51e1e2e58fc681df03bc03b8b948ef3052c09647738f4a209a3aac45b0a7d1d3e13a83248e571ab426a47278fda1c4238fc7f70fc517462e8846d0f5e1fe238dc445081d1c5e3db84928e2b08741264713867a0cdc0a8810a8e0f055c109c0eb04251bd632590c4841b03ac2e2820c8ccf022406d80ab015a3eec06184570cda08a22fcc293049217a633383028b9b03740ef820a8977133c083c0f1020d12ce14c839a895b053c08544918ce619bc3174435808e010c6fd43118e0e1de4188441780f214821ffc111001a08fa1fec15504290fde21f842687eb19ac1ed86e887cf0f9c27f84fd14910f9e52584f914a908a632890e281df055c29040a581c62e5202bc6250c5a0b3202ac64f0db5014623d84890c5d004602a80570d660da2005c0111c9e03b40088e4f0016399c21a86771ce1002e01f80111c9e002c215805104fa3d3c03f8e690856029473580210016101c07781038a361a6429140ef8092345c0258dc5095239bc0fb849103a6215a028c03f0022393c005842b1ce6013c1f5807f04ea0ffc24085db0815004e24e80c6802301447348011190210b4733848301ce004c01c800b0856103c2038603004201fa053c48301ce009c05640818962148a029cfd30e2101460088c810026002c05280511cd5004e2158e711ce610d47338483226500460528e6b001610ac0088e711ce610d473383eb080e13b428d84a90841004600980111c7600f404e80a51cd6002c02d805900ba10ac13c80531cce175c8948417004200b403f8239053e038423f84bb1a2e20d4291808301461aac35e87170f0e395a029c0a51cd6002c2168e6900a310ac35b84ed0a3d004e0088e3b00260ccc72f40138026383c0428059031a0a8c051871b0ef2017418a4013801608aa008c00b010235dc25682a100ba08a400880811aee040c1398e430432089c3ab83f707ce399c02c805300a2021405383f507fa004c07784b289df127421344ad821603e470743f784520a8400880811aee040c1398e4304321c5c3a9880e87cf08a41508011010235dc08182731c860864005805900ba10ac085802b01f2101c707822708d602143a983e6820700ec005842b00fe007c08540818452004404e800b085603fc08188350102399c81b83f700fe008405e43f7814a39ac005842b0b7e12b2040c103013a03fc41a822900220294735800b085610b473485bf0102345c24e83f71e9e12b6303852287ef006c21185f90a45020600882290206027407f88350102390c10c82a105b60fdc40743e78e2e029a040c0a51cd6002c215804d04e601fc00d9037085a39a473785eb084a108c26e84ef091a12746e280811a2d040e150805b00b2040c004800d0e4e028a081c2a100b6016402e82270eae1cac38d8103000e028a114ce731ce210d473383eb044a10ac10b4011844a10ac0088e711ce610d473383eb042f102c20386490bb500460088e6701c2345c04180750542016410b83fd014e1c5c38d87130ea61de41f3800d101d085e0088e6701c2345c04182a100b2014c028805d042e08a4259874f0ea603bc37a871707ea029a10bc0111cce10b473480750542))) (q (q (ReplayFast.packedGroup 6 0x4a561378324a52719344ef529187aa399a947c3910c5d204e9378812a51b02dc2cf8d46a1970fcc865528b9a8237c40dc8e6ca5131104207510d81e204cc8865287833e3192942d21507f94a062a19280a1c7193c87144438886103a8d1c80923454a0e01f803d0bb9480e9018444a50315fc7ef4efd898e3bf291bc4c5246d367e6658e6b0326367a93fcfcb048e3e4a93ec5630ace258293dc66507c949e611782cea4ef0234058526d864e1a449365275886e467a939c16f1cd149c634886c1098a3f42937c61d0d060e0a936c4c51e0d49ae2a690dea3ef15348fb5269830e3222933c5f11ee9499620091a2a3df05bc8f75263889e1fb2930c1c51a913e6631c865d1f31497e0b18e82a4bb05fc26b525b847e1d763ae8734a4af153492b525980fa093a92bc5991fbd3a0e2638e82a4ab0874127510da21a0442929c033006e1362928c0732281493e230853aa49b13543e1880aa497172c32a87eca4933f641c352478caa200a922c51102b5490e26290caa48319b4230862ea47f058c908523d8046042a91dc1e1041543d690890f5035548e68c592108ecf06a43a08766a3f31e4c298861b1029439614591f921ca3d9c166523789f6135a91ac6c70fc21f9c40a8fd50c3a0e2a908c54b242148ae263854f1d07114c2984dcf8a9611449154d1f9d06347c0e98dcea3bf0a348ef447d8516481c328828b214a08dc23e52078c9642949039230888b177422285daa467009c01581749a5707046955231a14a1bd4222c445080d3d563218f54854f028431e82a6a45f01e40398324a45b113c239522b9efa4842914cd99198a064c73152278c7a1fb2912c27b0649488e6e481d31a31488668a8dc303a639926f1c19f0342398a1f6c3ed08d134f668d8dcb03a63a0267ecd3d1bda070467e4d3d837a06e469e4d399a7239746e081d31a2534e669c8de3038233ea90fcd4d1afe074c674521d991630940e98c52a43705441155219851e0ea41cd50918752424290bc4530a6533e60e08cf8a42b01d4039837c89a313446cf52139b1e387c0c38cb2a4131a4c20092092423131c906520f9c42396c0c08cbaa0731fdc3d69038a41b1144298520b811a02b2169d16701160b4a904c71f0ba9481e1f6862ea40b0fb42064f1584f60df25fdcbfb0735192632485d91e2a176a901c231005d48061e590669f1f009c7c75097a12e0e5a8ffc3d120cd2e8603b807b041520d65d08835032e066c62151fd9b2a38840c38cbaa3f709c412745e981ce25ea094c14d0251092e12585e8974715942a78ba2a3f30b447dd8300a3ef131c29850e585a23eec8724f1781423c5a7e5c3031f960c2a8e9d1d3073947d61be833aa3e701e4138810b06753c561188f14a3e33f4c40251ef879a0e726d3c29507a20e72310c4510c421fb47ea87e31b4d47b604580b08f4f47b407c833d0f4e0ce28f6c713047201e413b810b06713dae7b5877ea11b0a3484651eb829604a28f4c16f1ce1479e07b8128a233446409681470671479622d86432165174e319868f0ba5478e2328536a3c3447419b51df845e088a8eec64523b70a3c16651d9a3a612ca345c68b0d1e2f8a8ebc5f30bc5475614586450c5d474e012802902ed472e2e286be9ff712fc7fd47038cba1c0a000c043000100162178004a2eb098c8ba4105827e04128cec137233908462af82109e2f114478b51bb8c92472a8b9c4372375426e348909aa0e704d48b950658b3641927edc4c71fb53bf634990729d973b2c77e42038066080a8e2c32723a546f609c91c49fd3012c7f4515f8272457a89ac645226908360a7820c897704e425d4fc78caa3f1a282c14d0a09464613c9190887f10fc8de486981b621a288ac25922291e1e32a8786a1ff159c87f511982964462867c5a3219d2076099881c900f1b1c403514581a60c4c8a28770973f02245cf471584da1c528b6c14f045510e606f916c881710e4205514f81b6453a24cc43b09313d9e10e8f669ec710e47b14e75807a39d28e9c28707720e0a69cc1b9037a34e223ec22908fa0b3a873c31b21cd47460b1852ea39f165c29751cd89923c9a8e5c5f508fe17628c5cfd907111f9679186e486ab09ec3f2434f86aa09c48c5834e8a0b13c4095450190261dec1a5405b8a02016c28251c981ce02ca8e3c4470a3d46462229190a38b138c07a8114801f07a48284005808e138c000c00f000a000439a8114a387176411c51c181be031c8b69012a37f0a5c17e9012a37b17ac211511b81e604fc0c5911aa37709ac0a2870a81cb03944bd51b981be41c28dbc62b0c5a12928dac0eb04290b5607382d4a36717148d9498b8c4618ac166497587da101a3a6c7770e9915664bb898912ea15644c551b381d62e528d8c0e1018d3cde13e8f36a35f026404b862ea35b038426151ab8cc6115c8d4c6430c5d469e0b8802e9fe318e4228855108d93fa60a48ff0869b0c9c1a68fe90705469617980df1e05426e2b1909aa347113c23651a18876108a184c14f04150c06184862b06011b7632386dc97f7189c36e4bd981ba41425e9c0e312f7022c055497792ee150c2a4854712f5263e4c48bd30ace2fea4bbcbd9131e15344bb4bd98aaa153c5ec412782960d44093519f8e1a1f5c284519d86d2466e8c181109957033c655519980f201d410a5197856a18ba8cac07900ea) (ReplayFast.packedGroup 6 0x191433c50dd9f9e0e0a3d7c645080243743fc87af08e90cd61d183351f9f3f3c36852bb8cbe1c0a37bc5950ded48de346923689cf0f042e584e68e270cf407c8712a56f106c1f85227874247128f8c277131644d21a5c23d0f261df41a55169805205d236dc3b9064e165c36d4ea3844a0aa22fdcea30bf544ee8f887ca9f6b14fc7da8538a2131e641c55069847a178c357834aa0c3201c7fb85e29f6b116c2bd4c158ace0e9493647e9860209cc83647038c7e4aea2fdc4490985139e11e870289af058c20fd13b07150406080845509ad0fee087859502c23ed4834852c82032b7c1948aa51f4e2dcc1dc83270d8e135c34686ab0c82040428c8b53098a13ec60a88150f264182080c4d70c82139c5af83fb035e2b7c1948aa51f4e2dcc1dc84dd2212251c83e903f1646107c24684611e16198c2d2815d0fd242f431787470f2a1e5c14185e70e8222942b280a1054e06ac0d480d90202081220fc4d707f6139c5af903f16462b7c7d38b73065219044508681083e2cd42fd8795114a3a16363828722d117ee81f864120fa2a947bb91c51d0a0a2451c865f14fa3f8c18d80bf0cf217ec2615169889e489a742c64120fa2a941dc8327070a3ddc8e2815d05060a2451c853f14fa40fc7f1831b0c523eec7428302a0c341f483051099f4e2dcc1fd84e716be107c56f8329154a0ee426b86e520fa442220fc65b0ca6196453e8b6d166a030420f84611e55442641c8f0f20c30ca455291c51149139e7d38b7309ce164c5a984d715be131c450c329154a1a3432088a10d462db2450c3270d8e3f443c991690dae28e41cf91c489cf135c56f8fa706522a945b983b9064e1a3426386c70c821b6c59a8c19102a1f8427346db898e196437288391f2a204c895839f0a821b6a1fdcadf06522a947d38b730772135c34689d311422d7c1fd85a10b462d4c59a8f1308c23c2c2b7815d24661a8c591894716da19043318f310f2a1fdc2f38f3916d63cec3178283073e2c8c8b48445221228e279cc68d20c13cc683e90bc87f7274c56f86c706522a943558f310a320fec5a94f3193a61a341948aa515be3e9c5b988a116be0ee419384d70c82251c0af8f31166a1184351866316da18bc32982831e723c441c54f318cb23cc4452d169147122862cd86f68f4309cc12946f7876e0c9c36384c702ca0f3c299861f0c363ccc41544d796e23e9c3758b7287f70c9c27d84c50d1a0edc2748c150f990f3e1db832702ca48d2194c3fb128e153c19484c715be135c1d983cb079a0f3c53e89d316e6196c2cd816125961b92273c7fb09562c8a26bc32915be4adc22ac3ab072a189c4ef4403902a1c0430d853087f346bc0be43e989f6165471943298d4e2d4c27d83fb128e153c0b188a51142131c36292b7067e1a341f485c90d422dcc2c9881725361f8c3f087e716461efc3e488151faa193426b84d51f6a0cac19483f90dae0e7c1d7817b0fbe28e41c091610c6e1a943988b6d0dee194c22a87ec87d3251c2a7816316a6131c19f8b6b0c8e1a845b98593102e1f8c3f087e70bce1efc3e48fd509ae13547da84e707e610b41f485dd214a089451c83a1050e3c6478691610f42100a961c4ab16690fee1fd92c316bd44c632c815f077e168c89886e4a2970284200863722954b0e95b864122d24adc32089470d1a28e431b903f0daa2c8c2a0840101421a9c5a984c509f613543e0914b8f5a11d2806c15f1e32452c0d543fba58a4adc5af8b6b07f60eac56f47c59e1a08942ee83f308e90fee95b86a116e64b0c967856f164615043208947073e1a3435586a7075e2d4c28c8a39098a13ec14392d1201a1f1408092d307f5403641e883b0bce1efc7e3cf0d21da13521fdc9d31646251c51c80a1050e150445288a11f8e29f41de83870f2a1e4c3cb85e70f7e1d0478682a709aa06a413083fb20194b4e4e9815d25a629f41de86e50b3a3c2c59a52d3964628e44a380a11f8f0f5c8e48ccb0dc633723e2cb230142131426b87c10f8a179c7e987431e1a06ac112815d0bb617c42fa8b6d1e16172c7e38b34a5a318f40508f190b421e5479887ad0c2e11c2967d079256d4b368d78174a58b4b145b54fed8d1a131427d870f1fd94b2e791852ca5930a1c51c52c7902a1f8429550dd8c6a43747ba82250be2262c33c472b88021cac7ba52c59e764ada961c6530d4a2db2960c6410db54afe05a830aa56f4adc5b852bd9efa3a0a95dc5f50cf14ae632e844f10050f3e1e78adea56f1bac3508b72a56b0e944a351f78da218448fb52b3818207da958c63f0bb14abe32282cea55b453c0fa52ab880a0fc2954c64505a1491e2e59246a54f0a241c44235846a0cea8add15b024607c2872c31b21c94816902853ea54b193c8b4515b8c5a1194233915b005d4a8e0b78538a543190436a529f864e43f4262929d90261f1a901d2832405479e0a391e68ed7172c32b823d0ed508d611a8231049d4a6e2c99080a533030418050198ade406292ec16f1b4d44ae2cb8fde90271b1c78788129f5f061492e417b82c6153c0bd4bb784da093a501ca030b4244aa501cbb714053d5e3328f56977f3c8c7ee49ed93da3ebc2d1859b177d3ebe5fe85991791283e0fb81f30122031a123c04d0c86199487c8295048e059c7d749ed942e283c2cb89ec9f6319947d851d58cca475294bd14f03e1)) (q (ReplayFast.packedGroup 6 0xfd453d83b522ca17242e58b6123762d8a30dc68d064e1b1c263869f07ea186c26b83b50d3a29e453f92dd2585186e19386c71286245c6c187930f2e2054380861b10214b767e887e0a5b712e4201c05708062e1c81f8b68880704042a184c70d1a015c19386c7170e2544952864d0dae058c521839f050e1fcc3c984030f2d4b6683f8057170d4a7e1db868d253d4b5e11e848ea53b0edc274839f25390cd631d8334a5ab2fb42a78984a5a7150c2ad8944a5a32d9c2a7894ea59f088412a52cb8b964b2634e8b7ea58715f40b190de89d316242745267a4ce159c2b1893ca507156c2ab893ca4cf2cac2b2894ea40f191c941503b8cca2cb4346864506360a2c9038b7b21f6089481d52638dea176c5218225050e0e8478687050705497e03984c2a14701dc851525781823caa8d1c44f234542b619383b7215948c61439238879f0edc1e74d83864e360a891c289070524569528914a1db0c6c1ef50eb9666160459a50e5851a0932204c3eb081114ce7878f950a65435e322866522453fb62bd924e900f198c86b4533a1d614ca3d7c63924c51d162e486350e891df60ae8f0a8e8b1b1c32d82890fd91b6e8768f0c89af058c26b460d8c1a06940ce8c808c1b39b40cc8ccc80af48c4375805716ce0ee4193894f21fa2d3426bc6c70d1a131c26b40578dd648c43778b7109721bac91886ef16e2015c2e183b90db61bac918894f0c1a1d145a6868d0efa057429c460da4621bbc3758b710972495a02bc6eb24621bbc5b886df06fe0cfc02b83e113b612e491886eb129e057c36d833f24ae19148728a830e8a201a02bd2310dde1bac5b884b107721b6c3759231129e1bbc5b884b924ae2d3434687450efa0c9c19f8b3d0c1a2cf40ae894f1656159432288bd0dbe1b1c1bf818903061ebc5ad853f00ae18a418d91c118230f7c0fa47af8b3a30447f6477d96562d342b28645064e0e2c40382830c262a0c332831b240e0b445bc809d0f5d1d16375923116562d342b283b9064e1e543c987f71fa61efc3be874516f21cac79c84c516fe1a8c5ad52578dd648c4595894f14822d3414383a1244e1e542f38f0d044a1eb431e80a10dd648c43778b710aca4b3c5bc863f0bba12c41f9922d16792efe6058597177d4936025811f1ff548c636d8fc4a41b16845f652038516199418d8302a2b73f5442087970e0213242c986e50c2e14ca87ecb6702c6253a845c0a10c7a11c283cc66506091b6e83c86db0dd62d3283cc6ef0db641e45a286db073e0ee419389411686058c1c28fd51082302c2588b2ea113058c2a9920ca0f341e431286d30a6d41e637786db168a41762b686d4a0770b3c260808d0c1d1b6e36d839f0d1a1bac1dc83270e3241745b384c7102620e4605903aa0bb1b6c1cf86eb0e320dfc4a783b10c1a40ee2588b3c8c1b1a343758719077218342628ff316b62cac2b2903b0c8a0ee478787ef217a3ddc0ae82890a7e2a0c314831b08fa19e49338b78a0772cac34683270ef61ff43a28b7908023ebc2f986a316fd3ebe31a844f0ba1183634686eb0e320ee419386c70c1a204c3bd87fd1fe62cac2b2874516f217240ed84011e631c4435690888e8b1bd491885f508ca2dfc8ea906915051b6e36d84b11e611b6e1d7839f1e62190434686d520fe15b4320903b1f5e47143ca87970e02417432c86db16423a143a292cf0b960c345b092bb16c5417658d923f166540ee4a286db127d3ebe51b86db14613cc63778100981b153c92f4c0b8cb2165c3724a898cb216743724745850e1d14913464f8cb6193a452c28b0609228631286290cf11f3e84587968f8b3eec18247458e0a0a9a02bc53f0c4a18b402b82d1045e3eec8ad464f8cb22a22029c5cb00a6178a1fdcfd30bc50ca632c8e848407080c60741db8b92100492641d9828e04aa0bdc329154a04060808a4902f504060bd81010e322dcc1ea89d303b22d7c34f8b5307f6251a0ecc71916e605ec08083d314fa0f544e9864f071e0ecc3468f0b0d3e2cd45a980b7098a13ec087859f21fa1f1c3e787bd0e8a07640ed8faf128d193e0bd81010e322dcc1ea89d30c9e2c8c3e28b5f0d3e2d4c20f859520ba1f1a3e2c71916e62dc43278b230ac604040bd83d513a60ca4355869f0a322d4c27d810f0f8a3e842bd8dfc8f8b39c40bd464f82f6040438c8b7307aa274c5b8864f16be1a7c5a9841f0f8e3e5492b92c28e070a3c192464f8cc205ec08091e51ce10fee2a784c709f60fea2fdc63f240505ee4a3817b15be1b1c08083b30c9e0f6c53e869d16da172c8b285fa8c9f1c0c0bd8adf064e04041d989d30d3e057c3e287931e620e2c32792c88f8b274c19386c706521a34355851916a6131427d810f102a302c7d08c0c8e0705ec56f810107662dc44a38567074a49b42fdc69f16a505ee56f810107660ca45b983df246a4b2c1cf89470bf62d7c263817b11422d4a2fdc329114a2dac3239079207e150459186650f8a28e4145831b24821c0c2fd86788f8b489c14380a10c7a1e543d685e70f892296320903b16462294967c565244e452c3ca52cb9f8a48d638c8b72a3f33c947bb44d78a9e48d48fc84d6a1c719b48715131864e44c28b2c289064e1a3426288150f26201c1c1819103123fb2860d1d722ca3ce2395c68d0e55107e27d859521810f3e19386c502ca0f3c8fc841ea58b) (ReplayFast.packedGroup 6 0x4864322828f1c7e05741698225046e08bc5bd8f9316d248245a745d38f461dec574833f0bbe1e0452183a92432191414782d3044a08dc7a58b7b0e4e17cc2e98a850fe21e948eb47818f021f142588b3e8f8b1e8c5968569074e028434486390da220bc3d68f208f6713242c88fdc8f4712e43c0479380f608523c0c6f116e51dee0ed8057169d1db62a990f68e4f1994145831b0f8a0b4237ec5910f451a2e19091f08a03064c6f144458532474a201c69321f50fee3498f74879f1a4c34543358c8619e20edc6ab0d1a100c1e781010de205ec22286fd03b6159c1d283350d3a0c9c1fd86390da220b44138f251b0629e49388a7e87f71aac3468403079e0404378817b088a1bf40ed8567074a0cd434e8a73164e0ed41fd43358d3a0cfc33583f50dd20ecc936878106364754232876c83b7076c2228fa707661bf434e868d064e1b1c4a1894b122e131428041db888a040437e86c908061a3419386c707ea499c4a1893d1212131419a81db122611f44a446fd8d3e111230dcfcf21791116080861b074a015c201927d0de205ec1e7868d165a18e4368882f104e1fdc2f38f251b062a1481d8a43050e3c343f9914b044a05745bd853f0c7e11942224687941e037c0fb44e98c6a49921c2c8511d0235fc0d08c8a8203100c34686ab064e1b1c1bf86870dfa040427f9283070a15ec4a78b2b0d3e14645ad8c1b098a202c0ed87c316f213541f990a5076229041d08ed6870b0404355869f0a321c44393877b098a0f3c201868d064e1b1c34e8fa70766204c3d987c709d227244eb88251fa2272c3c98f0b02ba0e123bdc77b08062c7c4e7815f215a1e5c9528741042228d23bdc9431212162494f47278e221a7c34683270d8e0fd434e8fa707661c9c3bd85cb07f629e426288150f260e0c95287c1850e288a3bdc3b3079e1a741fa84ff0d8e2d5c53f9165183a16d42c28c0f1672078478547278d1a0c9c363894b1286245c1a584c50d5e014a388c64120f90fee6c1834b0f2a1abc1fd46fd8d0e0f3c201868d064e1b1c34e854b0d3e3e9c1d9894f24ce2cac5bf8b5b0b9613148b2881503b62a0c3c98b7907ea11f44ed8a41074242b21a5c3270696360a343c0570c36135c3438b8700ae100c0808b2d06fe0cfc9528a4301421bf41f089dd041e0edc100815f190247b470746fda54a190402b8403165a0c9c37e8711150a0ed46c192630f2a17c42fa8fd30bc62e02388c641254a1bf402b840302022cb452180a1050e1b54460855b09fe0f3c34686ab064e1b1c8e487270e2213145ae86a317021dec0ae853502d205b43f985fb0f2a1eb47e18b3f0836495a3bdc63d1e1614fc896844d1f861d8e92387a88e4f172c6048b810d461462388c81510161d8c3e18fc68dfb015c2018101165a290c05082870ab613fc1e7868d0d560c9c19f8b7b08021bf48a582250f2a1f041c484db02ba03fc0bf92050676472490a83fd19051a1e02b83cf0a962e1a23ec665063611f22a5c64120b9135e1d08b87254a290a1e7c4d7079e100c36484a30d1a015c19386c716d2251459083a50d3e18e43688b51105a131483b44d78d1a0f3c3438403064e135c484854b1391135e19380570d1a100c38884c70d8e1a741fa8fa70766243c26b86cd127a252c48b84510e4d1c464a88b2d0a970e9479843cf879e26c434f854b098a2d422a5c7110ef60f3c2a5905513621a3419386c722411dee1e789d08e2326c434e83f5064e0f3c388854b20aa1a34409877b0ffa29ec8348b629ef70a247bd8d82a24342b43c990779fa21a745b1505587422d9c9528a368a9725141e7c3270a96135c1da868d098e153c1e790771e6226c420189c907ea29ca2a5d05520ee26c434684c70a960f3c34683270d8e242434e83f5122e360c3c98fd1129541de1cf84c713621a3419386c720ee152c0ed9121247e0e843f0869d1fa248c65bf92a5147944864a48f3b129d41de2019055074228bc20192a516554156201893c9e63131c3638163247e41dc91c49b19362100c02b832716d22e1c59692a512a2058c9188a429363100c02b83270d8e0e7c5b48b87165a131c2a58f3b03b62dea487c68d098e153489047cd876e26c23c0cb1f139e28d42b183348edb18b43128679097e3d1c20383051e9609cc2ee86088a03172c11e850100a51c9e2e5865705121c9a388c3b514f5076e34681da8def111c26141db8b92076c20086351e611a1e263854d079d186e02b89508a031abc28044038c361a1c08086f708061bc427f868d0d560c9c363820f0d3e1464388903f13b61db45ad8c0f098a1f3427447118de21a341938b6716a2274432686d7098a4a7237bc4030d0e040434684c70a860f3c484869d098e150c1e783270d8e275c34f8fd1139e1f8496144038d0e040437884028d0f1a1c37b87110d1a1a7c7f9894516a227442b383a5098a0edc89047118d1a131c2a683cf064e242426b83b31f4d1bde34380570dee3fcc5b446f78d1a015c263854d079e2772343d07f25b21a7c3438ff316cd1a1e34684c70d0e153c1e789da8d0f243c37b89848c371a1c30d461d8fc21f9c40a8fd50c3a0e22343c6f1097205ea30dd2db09721a3419386c70c361a7c5ad92cb098a1a1c38887811fa61a741fa8fa716fe2a0c1d990688c370404363903f0c9a415436b8541073e186c4a2869f16a2)))) (q (q (q (ReplayFast.packedGroup 6 0x10262cd858f096223ea17bc2f70c8601146eb917705ee18fc73a8dd10bda318421a843b0cea19cc2048ddb1c0a37dc15085cf10e545de32282f68bdb01046828fbb05ee189c311805085ef010468280e1008234140228dd7086a0bdc24e82fd818e009c0128093012a17b492c842285ef010468280451bae10d417b82ed05fa128431791770cf14c4e0b38da6a28f00c40209146a6232a14987c3bf14d5292e31a8a4a931f15ec3aa85748ab315644bbc977131d454625c91508a670c9c299530da4b60442894c0df22514c2e16d8916a61309fc02f52d5a5aa159c2a6897ea60f019410a530584fe3d4a981c08322894c06246858b13d94bfe075820aa5fb0e8c36850058a922e6a5dacbb5200943ce0a490f2a5f703d408952f985ba451297bc44722ad4bd60a992f3888e1482978c549129d4bbe0a791b4a47b48f40554be9890e47225cdcbe912fe15845f64a5394a602845cd52ed829e038c10a45038a06417428452eb83c2083a113c2a1044d028e04280d701454ba607592d2a2530bbc894523b82aa48ea973c0dd1ea14b961618b9e847f09741a2823ea5c740941d852e181ba0c225f3c327050e4372080c10117cd4b7e03d807d06f92f9655f877b17c94b762018b84a1072ba48418b868feb1a4c3fa52db81d20ff296ccae9076a2aba3fac6330fe921d68168874849f09cc127431584ce036418a52d38292082a968c20112a14b2e2be8b68a5872f445d9859117ad4afe13a823897b72f6c5b752bd8c4e18ac33c4e078cca381a5edc17b17b544be37790f68e331c6491a8b6e8e331c645c186ed17091c6638c912ea1ef05ec5a24fe788a2114c58d4ad38b9619545694523888e3fec2914bd5888e3f9a2acd0f712ee15642ad8bd4990705ec5b74c0f981e320a94fd137128244f689e8b44a26f4b4c4a3854f16bd239637588b28c971bbc0bd88e48bef192c2fb85da8c0b181489b529d9452028449652579e0e495a80cd1e31e5214e2661c63b203112567f180b50929225e2008cc2912b225444b807ea18f02b4059864501193dae07b90c694cf299c1e283c3135d299e53383c713751f3e1d080a10f9e427a171cfc91ed60b8a84fc3a1213d4a5611d92bea527114c408900fa01e3e02170c65705c14a0e31d83a70da149f61dc926ca063114c3d99031092d49960c98cc0a2b706cc6a145338b2613248ad8533071620e430cc6190dc9485e2649216a4c7332c2d88cce9e0f10ec21246118b421b9223ac6810cf61a0c783446f88ea1844237467f874618ec1438797106215540b186d10cfe0e22815c3b322fd0b861da8d83047a40ac170520984f208e2902c299073947d619e833904ee42c27c0c6551f0147c633d86d0a3af11941f851cf88a6473a86dcf0b0cd20e3c374505f8752486486d921b20bd3c861d48f20807700f401d833aa007401c801440388062aba8e9c06f007a00ec03691f4a34726fc0ed89b4938327040ed89b69e43412479051879552076c57151658d3a275a2abc5c90aad44ee56d81db1541448657381db1559174e02285d2a1f72bcc3d98afaa1ef15842ac50e787262c92790cf21243141562e49054a15b1914873509d843e0a72841c3a512a13c867909090963319e407684c295a7114c95e410196320404569507781be0bb494a4bd983be2f62834c58d17892c261de83c315212bf637589da95932c2402b8ac895772bf402b8abaa0bb13fc0bd4efd8ff63bf43f186ad0fee0fea82ac6371eb1413e25c8b2aa077158c87f914b105d3a867588d3b05b63a8280cc2851e113fae2cd859713dd3d0e2aa83a51e85155e20086350aae468a7e7c6c30cb2113c3f68fc7907a1b9230dc3a50772186a7ccd13b09d53cce36183271e663dda7bac5691f311fd62b183fb0fea1b42798c6651ea93c861c990b305a608bc7c94245a406191418d8245228619e278bc6431f61378e8f2857a8fcb164c3f2881699072d344a08c1b8aaa2d0a607d2d10ace15344a24c099e0a2a224efc44f210526c6048904e921f10f42124851812205d2410c449230d1eee2a987ba9027118492b47bb8c7a3c5a3d1c5550f651d6e14992408dbb0094014817c883703042308f2908363caa35ac26f04420b9412646318f6e125a2e9c2591fd50ffe399875b07fd136e04180b889b31a6409644d5857a0392206cc7d034235ca201c4d910261dec5748e71169e13642e98b870ef62ba4409840d0ada2dcc27f895120322cb42b28713044a1e8c346840108061fe43fb87c31042135426d84c501fe2d7419c86a306c21ad45c0440d969e254480c8b2d0aca1b747dc805516f647b43d38a43080200b4050840d19a913665b48951169e153c40985d3170e1dec57487bb09b203fc19e822522063cec4ef815d16f618c490444d9898e13647d589b08f77174c5c3877b121e2ba226cc68d0f7613649498850936348440ae9102921f4a4c5964851965a10043d148138ba62e1c3bd83ab15d1202e1d592c08fe717d483a47a58142290a3d1cf3b16f5174e2e989508f030a5484e45d38d121dec57487a3165a18e42b485d317021e0452183a70da220bc3fb87ad0bce1e943e28b7b07f62d3a3e2c0a10c7e17d43e247a5814217c43d28b7b0c7e1f162ec85db07e6089479747a581421e942e784748f4b0284786861f08e11e0632f8b2d0ad218e446088bf0752) (ReplayFast.packedGroup 6 0xc401b922c8bab1a3c2ea49b9838e04dc1a188d923063d6a384c34522190d460a581e506a1028e06b825b0e12028a249c4130caa164422984c90f6a124a00ac01517a9148e00a85228c0b00543024903802a406220dc0150835201e00a88069203005492648ff802a3ca2123c015048d192600a864891fb00547fd48f9802a3fa21aac01506a923de00a8f3686eb00541ba4515802a145247ac0151fe9206600a881888c7005423148f3802a3e4a478c0151f2123b600a8f5c805f0054017407f802a01fa475c65b0fc923a68b680eb11d248ec19c48e983c20e3c34d902e91cb019410548e1847a2382234c66124f5026604c846891c71a3c7b848e19f023e0c54448dd823e07da46dc015088e3f5a46cc137022123560b18f42913318ec44c48d38b2240c2468c6c11985174e01a85d2912b16a4801417b82f62aea26bc3a509ad1c9e3228726812f025c44a48cf878e4c3a466c63b25f9232636f9300918f1a34921434b876a0d2a436c0e110d9096612c91929187038c1fe44db819e136a17bc04305ed22fe0a881530d7d22ee1d0900c9167154c87a48ad84da47ca3d7c6c10f5d001609c8004915722ac4ee858d167d22ae2c7858b1395228e3db87ca913f00540b9862908c249fa44dc1bf0376341238fc7fb0e3e0fea44ac0150532469a447c6971e95222e0a991570d32146a441c88320ba2dbc27c8a08910727dc4fa84fd13f521f632c858b08a6124a2fec5fd208103267a380c9018a130c0498665235121e6246930113da15fc50a4821802a208243ac0f122bd21b624e80c490b312647394849a39202b4160808c8fff18f40b182871b9d17862f087ff09251fc60a085b504091e46019803118710c2607583088e0b460c08b464b85ba0b6c75346219a5e349416c8d408bb7009c015817c8027038400945d181a6035c61845c9942e26e41dc89c286a30d4426c91168aaf04e408940718796199414a830280df344c72082db1c9901b631f85ff0bb500ee00a804b2029005601d8015117e01bc03680710d420df2236cced1b0a0b7c6c642a7850a0e8415387051b0510260c9817f18d10b8614482e080e31a5400a88be80d708f47c040398d8a188200dc6410cc219e200ac03911761b0c00d806d00d601bc038920710f222ac32d85c9254a21b41428637002a222c43a84ab0972225444f888f114600662298f7d25010056036806b00de01c444a864108da228c36a85411f8a481c45592a510da18dc00d8879050a408432d86c3002a006420484010aae223c33186790be2174422684510c5e227c14e83911e1511b690388ab254a21b431b801b10f20a142e486410d8601b4035806f00e212c444a888f0802113c95c87a90daa150423640618a9e44aa01fc479163100e601c87f0807b15a486e4039807221f481488e4807301bc00d8019067e09343648039007a00fc37587910c9622cc25c901f0d2e018444588ab115a1914200823d204221b47438c9f05423a523c8c01b10f1102634986911156481c45d401b803640b4436401b8f22102400d887c8f230e7c824401ba052006a204c85911060a1c3f88849240e22ac34985c90036102479984c50f21216642c88498fe2006c01f88bb205a407c030886d1156190c445903b109122661dc83a317cd221631e8fbc8c97407445d401b8812239445d801b0c9622ca43ac64d007200fc43a464b9116102483f864a90eb116c2b7848a803722ec8e987f100de01b40358071003621d4459920711563bf444f4875a54210242b6864b116521ce021905690e335ec64381871c21219e0e681c51b99218668e81c919ed217e70791051b8910266b7840890bb35f49348e1290b30eac8244409881222fa42acc411aea06046b1484d8282364a31ac59f1d95102620486350fe301b4035806f00e2225231ac8b311061a840ed887c8bf7104c7b944098ec222fa00dc6a1081201fc2fd88e9081201fc42a86350d4e006c44c8593113d006e00d88130d4a109231ac6a70c6a17ec204807f119e167447146358bf6102403f86a111d117ee353840900fe1a842fd86350fe212ac42688e10b0a12e447f484d8956161c2ce84b911a91fc646685870b3a232425888c28c6b1a8446388f7095623442c584b911d917ee204807f22f6005c31a846b003617ea31ac855081201fc35086a5109a18d43f888590b0e164c25888f890b323ac2c084b111d91fc631a86a1081201fc42a86a5109a2164475859711a118d6350840900fe2154352884d0d86006c212881310b2234447888f3089e18d4816887110ba491c3f88f39205223d242ec283050e47bc44248598d42102403f88550d4a21341eb859d11b2100446d801b084a00fc42c84df2052147c46e86090be63bc242cc401007e1b8c76e484d8036109401c803f11ee240c480840110b223f440988e10826334c43a80a1109921662c8857d11c212c447f4855881201fc350885d10ce215435388590b0e12c442f485590aa1674353885890bb102403f86a110ba1a9c43085a30b3e23da430c8e10b42234242ec40900fe2254258885d0b1e40a4641485d8d4223fc2c486a711ed10263508409118117b602680490c5a18a4185440988121a9c448859d1135173e21a885b0b3a215a21ac5a10b46234a204c04f009a01243368f2b08c246dc18583d7081221742c084b110c1)) (q (ReplayFast.packedGroup 6 0x217c8038d0903a236ca820c1b1037606f47154d33812221b2026c04d04de01fa67dcd33037633ea816c0411a053bc61359040909b050c426423f80923bc210cc219047d4036803900d037e06ec67a4a6981ea40b23e6c7cd14d143261a283689a23432468880cf18f544160dc81bd1a6143d611c833aa1cb26fc1dc89dca1c309d413d833aa1bb34446df81d31ca9432606a80d1185142d65718ad70f0e2b6a14bc29720260c12843cf4b067941ce3518f4aa0d7034c06b8c24a0d303c408a4e05838206e47025059838206e46ac505783723182824c0fb0255410621b915899d70b6416e8ceaa06b07ac7d049b981ea26e2818c3ff150940be2c3857d131940b61a1919ca053160c83450218afe162c5b44e8d86b614122e9c1450ba53a2e7458eaf04c23a32745c26304ce3a2a80ec2ed04de09323c2c263068641cc3c187850e5e1d448ae8110a033460c1b24399873200ba40fc8550332207a80ac189031a30e242ad03510a940366db8e0f0372342a803d007039606d40e38cf6a00f217c0d981b119fd001e16d800690cf218443381b1036e3412801c92d121205944a24861a006219c43050039a1236cc0e98e149ff73cb45ca4ff585ba0d240034fe983b6258a7ebc58112fd0b8e11e859f08260b8a7e4c1db128105f60be91d7005d3ef6264906b0f653e1e4788f869edf171c410c15501d620823bfc4b9165118c62a6926b1ede4162171c0b70cba3f24171877f0c3e18c27c9c13909c6142200ac0490029050e09f8143028a35ca7c8c9cf13ba164c4e844a1855e0afc2504121804604840614f8d85da47027c1c0fb23d5041627180f10209219e0d988669ee700a4011829c9ee3088c0174e87898a4322336c66d1d0d3d760b183891fb2205a7a1cd651c1e064c6374f379cda36840bf8e2894b306140bf8db0930326042c9898894af295c2c0858714a1295e52c857d14ad3cbe1da83bd15613cae2e58ad09e53061c0c08d769de3037c03f4edd9dba3384626818b18e93b7676e8e35034235aa76ec187031e36c22eac2870ba91f3e2af815f04021f3a74ac04d04e601fa743c0c120d93a0e26487ba919316a44644e4d833e06646bf4d6f8b26165c4b24c9f993e320472f819f1aed327e6b78195193d20ae19382871055366e1e18916942b331c6cd81931cc917262e483bf14292fbe38090de959f138444e4039874200e250ace4d159d2836506858f0b12160c5f74a0d9d0628542be8a0c9d07161c2c08a009c9b0edc5874a999c822a641e389b294bf29c44d383c514bd1f361dc87cc9c830ef41da83bb13791e7e3cf824c9bef058c8e74dd18b6a373e2d88e6a977b16342c48bbc940727a44f98a170b0a28324f4ca030b1e162c2c389e893d716fc37b4895a00e225212dc16304b5232646485810b1e27aa00bd17b002e05f26c9cdbd0372343a5dac07d00f2146a44acbb5112a2ff201cc2870c7a00e26c6c2f91e8e18ba5f3cf0f1f2a058c449852d0c3e2f9a5fdc3ab17f5361629a81769adf49946cb4d2f8d2247da676c289077a0e1a669c7170fc5330e0b38396993f35dc0cc8c42900b1a0c91c434d869a13944024bd59cea1d4c7a5477584f209fc19d47718b0e16045f647538bea4ac2004c0d30eea1dc43a9871d101e002405c4b1585164392584c0e905721d3a4fbc483080d22e607382b50fa702343e948a98062035c38646f9808646f421786f8913f04e421784e30a05227609c85090fa2155a449c54923a1185630b8615258d0ffe5848a61077229aa1e5c29521f20f2c2f6889e84b718642c09086800f096c1ff87210172001c004930c911b0f5485a488989924a4c20984eb869213aa440c3bd220d21f622885530a5521ae13a83368f7318643dc841310f918663768618909f10ec24e91ac8c33186434b886a8c331864427486b8c3221aa1c5c32702c60e2a30cc619254121de0b1909e90d716a436f8718909f160441f87b116fd18662d485250aea18647e24769895615ca30cc6190b0220fc37787b110d61da434b915312991da65718163129518662d485250aea1da42c086190756213a435c5a907564382427c83f0dde2b943d888478d2e2b8a3b4c6190dde1da437688471f8a1a5c58a4847949216a48704769907e16043d886ed0ed11ec632986e48ed33f145bf46198b0220fc3cb8619073e16a429287419f8a15d230cc619070d1b6e9248e828d1f09b492a463381421eb42f386db08dd17562a28163231511ce31e85e70f5a028479742a988b20fc20d5c8b90e8200c401a8033108e15542ea88a90c6612e4444863908e61ec43a18769035605740b08163109e220490c8da710d621dc14282a888e718e42394633908e0e941d3888120be21aa2eac68f0baa1fe43e18bd51125175601a80370c661752422c5ff0de9022e04581748e8322c445c8741108e0e7c1d283a7108a2274440886b21224864389816f045e1a5434d88f323aa0f923a0c8b9006200cc449889d108e1a442b38ff3111218e44fb86d1111a20c43a0877d035527de31c89f71f1a1b42641c3d51f4d22e645c907f006200cc9508fc50ada0e7c4498889108e22744598163075622023b6c63d0ed92386103820900fd0d1e3e484c524e20d1c275455187862382239c031006e11442a8847297ab15345ea4be78d0a0e225eac4c724a52aee3348f9e93ef) (ReplayFast.packedGroup 6 0x2b74551805716c91d366518d8b0326391a18ac31501b21d3264ecda11c52061c6664acd959a300a52dcba70142296a63acc751afe322c0c38e14926f26444908057126d309e64e82d905ba309a64ecc9d185933ae6758d8905b633ba63acc751ad606046264c75832605fc63a5221a44225f24cfd2290de21bbc4cf522993361bb44ce52219276076c49540c981c203228d4ce0124c238d2603cc0713b51fa633287e90cf1455e8d49156a40f481c0dd81b91a81481e6f881bf1a0546a68d481bb036238a28d4cdbb036a37c2644c66309492ffe5ff8e5301ae32225ffc0d901aa32ca564cbff15923002603c6f113b104060808c06959b015c56641b39a9206cc71a46db82c61b6a18fc31d063e01fa727c321064601fa4c4c9891c9d45a60709050a2c71bb44ed50f783ee0e3c0f8503186f201fa803c2dd260528ee2b390ff11c628ea6c9c02522d1084639f821085e3458c5b942e785ce0bc43174d3d9a7a46a470081b91a9127ce0e68d1693db25c44b6893100ae2472433c3ff25b240c2430c86710c2364c0de9006919343dc5b7487990f227b446489f2910b1594442441b88363c2a67eccfd244142de85b91ee909b04ec426486782ba219a5dec58f17793e4e2178f9290570edc41541078266041a86ec0e321b941a6099906893ef11044fb445988b24aaa22fc45f256d1f1631e87c4a29715948a542458cca09122f0c6550bc12b4e3628ad2a3ef37c471481c91dd947ce1e383bf14bd46a60de81c11a05457e0db81c11a1940a680d8aae9a5727b44649028919f1dd403f43bba622233c1dd8ae8986f34ac75b408d811a30da695cd2b1c9d443685183fca1d70e3c1b983dea05f2e7c15b8958a0432dcc59a859716bd3f5e8aa81f09d1b037410a4da984f2088a5edcda91c5e061c66b417b96de05ec5ed4b8f921615242af855b171d353627881f698a7314c0d08d4c9c5b30940d08ce8931332041508e3a92d340844c4496792d238b44b8858112cd38b62bf858b131926268758b3e92d326444b48597131132b61a183411ba9327616d8c9c992f32b416f8c969afb493c716853a986f30dc0554bb18ee230025d6c62d0446118a4b7c96f1762159c2aa8bac9aeb399474081a31afd208e88688229ab7356c6b789670b3a25fa6adc987131a16444b8474d8e9a08124c0d1f3130206140cd8c74930338540c78c8a863307d474681f0862f0c6418b807e920f241c4c8902f130d241e4c0902f1fad060e48381831c2a067471a41838306064474049079cca389c0c28eda861f0c3c4838d5b1afa060c6b44d5ba2be06446ad4907861e241c0ca91a8861f0c3c6ba915f1b310c3e4838e6302fe3892004c009061d29668fb8a591c2a062c6bf4a5994b2065c6b551f79c6a36c40bf8e80a3e7338471a81811d0147be38a8336987303942804823988e066c6d4464b8c96208c61c8c650342356a61cc18f031630e23b2c0330ec933c66788c31030e3432636c18b18d945de8f79177036e06f46dd51ef9c26372c0e48e80a38f038483851418d420762882c153238d43be1fa9296a1bb4504256448b891618b411188f09a3f0e8c17042c387620b0c19d4bb192de2ec42a78bc292df258c4b7854d12cd341e6838d1ea0d736347814ddba1de1ba267cccf921b934468358d1099f3441467c8ddaa317462c0c0817f187d47461d083a51481243635082509217251c591856516890b8e1e082e2920f068c8af818b1c192416486890b120a076c483503d8442093261bc651056e18ba204c4092079208e411864b030a066c61b506b81b241aa636c1a1034631b28aec18703160624662485d8ca20b42177c2ef1ed121566b8915d1cc502ce059881e8c97215442e46218c9618848e88eb4a3d70e741d851779c6a06c4700515f832e06740c28d629c0b372c0e88d1a9a9700a487a4d079c0a352c6834007826e001a04dc45d013535c66b89177198a06047124d8f832206946324d71830606748af4d6d9c5a14fa6afcf4b067531de6b88d8f0336065c61e4c4f989e31dc6b644099abe10240c08c3c98ef064c63b51d78536031a88bd11719e1363e65981931b1d0e6681b8cc30731474e1c783b0a3a30b7c74b5121a2422d328d6c28d120546a60c48e12a30f461c5a441d981ee07628d3c5631689465e03480650a35001e1a280069a9706f46a5504580fa41128c9c07700e6147a822c0790a3d40560a69048857f0afc8224855904635a40c08c4a903f207c42a9015250e356a6afc4091abd462e63581931ac1460e4df83a513b545ee4df820115bd105e03e8416989f05fc0c08c4ea2ef066c0c28c6ca2bf0664639515d99120634709515998be064c6ab423f84ea08fa8abcdcb1cda071c709464b8c961882886c193032e335a6b8ce53221a35c285fc333059d0b0615882c10c5d385e31290be8a03455c70b8501187206946be5157a2ae06640ca819d1895455e914819703363102280c1a30a02322270bcc7f0a0235d26c0c3d503ed32366c08c8d030e385a8a9c43d084d0b1615982c4a22f064c0cb8c30a21b068463d4ebd9d7a28fa80dc3bf20353af6512877b14513a6e33583049bbb377475e83491d350b1e1639196a20f324459e4d23808e01140208d22806f00cc01b8031188936fe7278e5503aa36fa806c34306923a7242fd00d10bd401e0e08cf490bf))) (q (q (ReplayFast.packedGroup 6 0x60c52c82bd02a648f20cac2bf062a3fec2ba855922fa40041c28e811b6213540ca8eda857f251c15f8f0b1e5a0afc29c898f1ae61bda61ccf431e5232040bf8c42857f0c547fd8c391f8a4a84320903f0a6a402c33184af057e146c917814d05ce4aca818c3df141d3a8e5a99031166a2db42098dab9cf236ac0c98cd8987345f47969197062a3fec81e8ea30a0230e41588db31ce53a8e481816f07623934196902706363a8c8759015141d40f60b7854116a62dcc5b88b4515be0e9493e90098d362a92726c3b1045e0cea243cf1d029a236a18acffb062a4024223851b029a07c44a384470a36054c7268573095622542434e4d94b2192c7268894a0130c5435b88a10a7d35ce2b78f1a991735cc63e81871c150c567fd84f7035e402418a92a10c8215cc82184ab16a62d7c5b6849316690c564a385590aea45f479684470a36056464584ab112a48a414f8314991740046455009928e4024320903f2016198c35b8678a0173cb437b500982de45f479691971ff6402c2558643207a410c8a98b5316e22b7c59a8b6d074a104c8048ed4a07b3fec8cb8f2d22fa402c255903196a62dcc2ce8b34a01305b40b783b11eae1a6c0639008a01705bc2bd80af120614041d88645051a49e2645c573015e0e1250acc8b14293c467888ceca01340541ef81f69d072c8c7418a38862b0c5474081411d913fbe5a98b7316be2b7c17890d09d331a5c1284e4d89563eea243c48718e9116e22d916e862b3aec76483151d01322e7268c8b032a313254ac8951301037e04880df03d22a540634e519a863b1475b8df31d52001e06980069c1b0b7416f8e989b8f225476d4dc39c46365c0c38cc09b671894314845b241534b670681c91b852fce6968bf31cdd2e7627084df1b8d2e4e6798e0f03aa36ca5c6c2bf0cea0b9c19244ff97262e3427f8b9c934b26944d74d0586620b2a301ce511c0a071c68246018c06180403f4975888225d276fc4b3053603f40174c7f8b7a31fa728c1cb1c09391695087189a8b011c0208d449a5b2fcc6964e059a8638ac0e28df29b9338d470081c723ed2a6606b80d318590f061e08a9885cb0884172829c8a0f21b40138506836b37240da915a9b9338ac0df8d0e97e72fcc8208dbd038636da679c1c9039e371263fc5b11c292e4e27e84f917252fce0da81b11be51dc63b88b5d0b0a2cfa5e4c34311b12c3e82c8cf2960b322c82b8c32959b350c6f981b91cdd1b2e3658b6e958f137c2178508952b0bb41af4a1793d22fcc50b859f179124de9038e0525151b2e49b8acd0d9615545828057158d270e63f818f1c1917262e48b0f13860f1454a44d189a23b7a6bac4f91305346668c8978858303b41604d1989fa25ca163c2c71093039c6ba91c881a303447288d191cb237240038e44858321241608d75a11e0142696ce15038e37322dccd75032a36c22d7c5af0b71297e07380ae81b332e462e83451941034652f80d901a234b252fce5101a634622d7c5af0b6616ac73645af9dd216bc73547cd8f9a297a4e0c9f513822822778c1451de1120e84e8336815702ac241802523853ee6138903c9f37189c1824f4b96d6402c5a24e5f9d9a066c72f4f318b0e4b2a1a7c34f168213fc5ac4e638dde2b92730ce611cc516e67378eeb0b723bb260fcadd0a8a2b52366c55b0abe2c72169d2c105a50d3e27e84f916950b4e16983770d9a0d3c76b8fb902de307a76bcb71128e0e9c51c434f85a61b347dc817102e619148f1834f005d307e5a98b7316e2251c4e985a1183e3b6a1a7d037211a08bc8ef8337067a05441a74ea388c246b44d5429385263cc2366c37716a62dcc75186cd1dae3b6c2ce84e1166a37ac33184b50956251c8aa90c70a013a8e1bb8b71128e307e2b38b448d9b2dc495a8ade86ef0ddc3664bfd86f640c21d1c3a323a228a41d38ae6874724b448983a3129d2ec61bd837912ed295e7a5821f06020a72506c60706f21afa4bbc4bd096e01fa3f6c07b24bd1b3636685b10b6a39f23b8c58b0b0e2cc230ac28d005d16ee07c92cc86ef16b42dd42d385a60ddc30a871920022d4c5af8b7316e22c8c8048701107e1a6c34b8aa516da1ec41d983c320ce29f2169c9771cc60ddc4bb861505a61b3677d85bd1d010b4e3b88895141a241c1d38a5724320a3c322816705a608bc403437792ee18541bb84ab112a3bec7408c1f1db616f459a8b5316be2dcc5b887b308a6196426486cd0fc62efc3f683b305060e52586c22500d925de4bb8e610d9e1dc42ddc5b70b7639fa30acb0d15ce18545868bfd1d46398a3b8c77117622fe2751cb6716b6420c38c90fd0d3614ca5fec615161a2ff25d8c57d176139862db85bb1cc12ff69788b668a673fe42998aac961b185458686ed15d12c365868bfd1cc73b5c2de8e6297fb0e943768950961b151c3768b688c2b1c6430a8b0c8d971b2c5fe4b0d96a62d7c56f8b7312ee1a6c17890d1128d2646751806c8d9715544c846158e321a6c4bb837716a62d7c56f8b7316e2400455282f109921b2c1d183270c2a28e43728845107643a47f74acd959a2c324ffcd1d03a237324deca1d138e26f40ed89fe935719147cd49a7a44226724d2c9ab134a076c4d352438a921584564522d9c56368c0c38ccea4530e144bd8a58a2b3038423c8f17018d445e8ac8dca9aff445c68d4d6ba5ba) (ReplayFast.packedGroup 6 0x19742c884530f46193e3f187b70d2e3c0457143ff848a2b6c122819515ae2b742648555177e1a6c1ff4245832a09145ae8b3f074a2da42aa87550e0220c433f88e3148621145bd4245832a1a6c1228b3116a2165c1d28f1f14f1091612287270c9e29ea393c3a50aaa0ffc868464f8b3a0e9478f888110723c3c6c18aa28c0f165c19383b9217509161d28b33224e29d20cac19515ce06545c3819516b60654303864f048a3c8a125cbe300ae2af2122c64f097219941eb8b2b167a167412283b1169a2e0c27d83a31482028476c8cc72326431a122c28b0636092c122464f8d362d6c7fc84b916562cf4544883d10721fdc7878665155a2d349138a410636435c8c085f107f62de2303c607032a2e1c7918b5b15062cf434b8551955a15445bf4607832a2b9c0ca8b8716b61a6c8278b3d0c9e2a0c2ce844f08d6220441e883b0e8a1efc30383a1169a499c39346078b3a220441c8f0f10761efc227883d0e8a3f4c1de926f1d0a181c2b2872794822e0c5bc8abf2149181e5ee8a4d0dea17c42fa878717bd06560ca884715d20ca425c869b15b6181c56a8a2715ad181e1cf83a30c8a0c6c86b908d0e4e410c3038250944f113c2ce86590ad218e43328ad90d221b4441788270f5a1edc7828a8907661254514929d076222146638ae10c7e49da423ca27032a211c5744abf87e6231a423cadb06522b5c5358a910aa2211a558cc09104d289e0ca8ae90d360ca21c0cae906531bac5724195832a0ca45ae84b9144e0e0425c8a27074a2c7c31c856916821a44368882f0fee2d045988b590cb21a945ab85cb1e723a145aa847d1469289e1d2869b163e15a45a086910cca2a8444c8a350636435c8c085f10fea2d521c0caa100ae2d62194c19509720ca41c092dd032a12e41948381074a2d3c3488567165a18e4368882f105a1efc387c6a50e1d091623e82448e1f1fdc5c28b3f1702231c2e586551e720fcc7428b7b214a290a1c0c3a50d821a6c59686390ad22d3c34884c50da220bc4168b3f0d2e0e041938fd117010e067e98ad10b9619543c38e850be2435c5134329832a12e41c083a5091e19642ce84750c7215a422786eb16961a4493e86d1155620bc1eb87b7092a0ec451f8c13065111d63758b2887030e9436084b9156218e42b48abf0cb2167422784750d221314368882f104e1edc7828a89076612541d88c130f5e0e0438744758cb21a6c54f83b9151211d441e88391d0a1bec51988e308fa2d1a55fc569074a2cbc93e8ab38d362a72558c3a5163a159c93e834d8d362a6a15fc6eb177106560ca8a79097206545ae8b31077a0e9458f856908ea3c320cac1951efa0654542819514ea1a5c15f84b914e50afe32c83a50c7215a453b8a7f0d22172c368882f105a209c3d792711e0a0e045444195869a21040ca84b9074a2cb431c8569089e2e143448b4f1eea1b44341882f105a0afc4134195874a0ef43758195169605743488e690e062ca20cac3bd0329210659f848f8dd62cea15fc7ad0f7e3c9491b82bf254d0ed63448702869b1a5c1a684b9074a123c1ef83b50cba0a241d283bd0b3a2a2460c883d1bce1ebc2b3927d1535123e2478b2d169e1a447ba85cb1701123e32e8289074a0ef42ce8a89107a20e4787912324de1a143d78b2706e6104c40d434d8d362cfc1d283bd16e20d321dac48f0d2221043818f75076a3caa420cf2f182a2ac2247c2890d822afc5f08b97076a360c11e8639091d0d361de865b05122ebc559823d1eee1e547ea8fd310820d344404f7d950a1bac5404703874a15a43814f23a2422e0a786cb41163e29e43488f7490f72b8c5488ad714d621ec76ac23d201d3b4e59d8a8116fa0a241da92d71b0537e65518c151685379e53b8a9f163a0a246c187af0f292dc660a8a9c951f0a245474b6b9daa3b4c2708de689d713ac7c04b5f88023eba586cf230ea923be59e875516cd21ee56b87a315b917de11b85f68eab1644805403d8c7200f2238c4e109be37e20c1c1830d2a232218ac4c90b22104c7ee8fbd0fc63f4c35687868307251c0c18b72857f061c2384183857e29243aa82bf0e3240040c1887b0d361a5c6d388ef09560c5243dc1830eaa40045b8815d1dae2d7c51c86311689060e3aa82bf0e32424434d869707a2060c25588ee8307060c4aa857710f523ee2298f7d0f651d5615f8a49057e1d5415f816f1fda497438c869b0d2e23be53e8b53166a2a942a88b6c8eab05bc3aa487ba12248641d483b307a205740f082d311de23ec475887a8d2705bc88145ed88ce11942f6802e857f2b7c5b9903d057e415c5a28a39226e0e8434d8fee857f2dcc15f903f16a640f415f90571f8a1a5c1cf869b168a2c8c51c8b6d154a131414385cb244e3ccc3ca86930bce2dac5868f0ca0af4a9415f503da25e2dba2f0c4130bc13fde7fb8f808c3b1b1c30e500b82c6485a7a1c4c921110afe5b88adf057e48d45b7869b16e62d145a98aa50ace49f2794c4530bc13c467e990d49d4708ec7c04e8391fe3c2a645d18b191535ce4118e768307060c28c470388ea3dd2243c2950e050c565af8e8316a50afe5b883a515bd06567888a8883071a544a383151ff6060c8cb8f2d176a06549528487064906560c182bf254215cc255831503063fec34b8fc509aa45f48a98ea283070afc18a8ffb032a3cb42ba90011302)) (q (ReplayFast.packedGroup 6 0x43fc31c80a1050a20bc81d85e713222cda341c39f23d1182e2c886c50caa182a327cb3111d629d2298c7c516f1135e51d8b4688e72d0489d8b58869b2a8c2988b4280db091401e403988a200e41d0867e807b00f40c1834d00da0fd434e86a115c61a0c34a92a10a8211cc57d8af314da2a4c76a90fa88e72b5c56d84130b221ecc7de87e309f63f4c537806b152d01b61a6803d0306135c57c8b031602152c58584530b22153c7ef87e30fc21efc3e4806d162e231c83d83f308262b8c83f875315e24204589406d8f5a41fc7e28af1073e193c589901f00da0fcc1128473254a28b2327c885075e28b226bc34d15b6060c01e834d09ae1a0c56c864f097201843f087c90f7e1f8c3d6854f08a6164c38786db15c91c3e2a792a50e1e231c56a840115c11c3e5778b11110a28aa36dc8c720f60fcc209875315c5193e57b84b909f61a342c984c715d64a6c43e8fdb15ea1f8c1f9875320ea3f4c2f890b489af1a0c56d907f09ae164c56b865915b2193c03046838a962b7226bc45308a22baa1a6c03d03060d342a583f50d42135c36d868302c630343f38fd50c823e9c1d986d710ee0e7c34490bd05124a9451046838a961a5434146db9686058c3208fa707661b5c1cf86db217a1e5c380875516811b6e2298a6315720a242c891cc89af1a84597869509ad1a0e551853183b62d9226bca9d03b62cea1a6c03d0306152c1a684d7254a41fc59f853117462da460687e30fc21efc5ae92dd0e1e2cb2298c6c725862f5c5e88be5149e2e5c80584530d4a0a1c31e87e324962f8226bc34d0a9641fc95284d70a622d3c5d18b6902c6290c5968697050e18f45698b808a632f145d98b8b148e058c34d8287156e0c9c91c434d8a960d343418b4116621964952907f16a2058c2a78453146a2d642988b1e8d07152c1a686c90db619642ce872b098a4a9483f87bd0a9e30345df87e107721f243e586410dae0e7c3418ebd147e1a9483d8413246114c634683a10a6200e23e5cb29153641ec35290108f7b41fc952859d0d8e2d945908d6b146e113c35282870c7a2d8c209924b0f9641ea395c659254a41fc5a18b1d1466154c1d08683850e00e43418f5c8db70d34597864120fe4a8436b92a50a820e7c3638a3116662cec58d8fe702c6434434685310dc21ffa1a6d2a50e561ef41a68b51181a1f9c7ea8a350d36489c550434d8cb24a9483f86db02c6153c60687e50fc60ee41a6869b144a0e8414388051d091b6e2ce92a520fe2c8436d8a370d3618f42e582870e4e3f3a3dec7bd16822a245868b428f7b0ee434d8a9e8e574a847e2869b0a820e7c59886fd21a22cca37ec3b915391b6e34b8b628d13153c36d467f8cf614c232ec18f1c4518768aa830e8c271d1c3f8460783ee41240fa453391fe14fa1dacb1d03b62a6a01ec03d048b12c40c141958ace15a458e403d8306065434a86a11e463e9c1d9869d0d420fd434a803d15b612e41d28b3114f214cc1da8b1e807b3e9c1d9869d0d420fd434a82450c0e21ec26483a502c600f4229859111aa184c793403d897200f2303cadd074a2ccc53d8aa30cba2d8a122c69d0d420fd434a86611fe6091456b8ae30caa172c3608a6b15222b9456a823d0d1218e42b4844f1f021ff43f787bd0df63c2446886d1050628a41cf86450c5e119c8b3823715b22b84262872a848b3fcc7d383b30d3a1a841fa8695048a0e9429986890c0e172c30e8a9b14e6197611e8ff71b0518767ba8a61182a29da303ca7f0e062c9a299c6c115562ca431c8ed2848b3fcc01ec3a514ea2a7459d8b1b05120c9c344803c832b060c0ca82450c0e2e1c2998ae68c17104c2e584c91fba234c47d87e3016a0a0c7e98ea3061514ce5b3860b16b6058c299460b96ce0f5c5ad81631fca2cf432c845320161f8c3f387b71faa125452091d1050e0e243418039209d181e0ca86070c162c2c5818af90aaa1e8c3f187010f5a20c484188e30c3a2c4c58b901f09720fcc7f88af08c172b7456d85550992164c56b865908a61e8c5df87e30e020ecc3db8831092a28a487f8ad88c0f181c32e860b16ba4b742aa83a5167e1e8c38088310cfe238c52187f716f5182e32e860716ba0f5c2aa83a5167e114c3d185910fc61c043db88310cfe1a6c5c28a430d12125430586d08cbb1974303c3a50dfa15540b18845108e2cc43038aa0908f0e942aa81630b26434440b83b307721f8c38087b70cfe2a74512865908a61252422c55507ae2114598865908a6165c6fb87e30e021edc33f8495146921160b18555074a164c37588170fc61c043db88310cfe238c422865908a6125434d8a3e908b2cec5188b370fef17fc86b46fd832a1bf45a887271bf11d1651b884516c11c9e1dc8aa28dfb065434d83fe857f12e45904245848a2b9c1228183032a2e1c15f8fe516b62cf43aa8701107e220454142bf9fca2fb4546888110723e5447742458306065412282bf06522c2c5818af9162e420c30ec6890dfa12e457842df9f020b7c86c42bf857e1c9c3a28b5c8a631a04341861d0a611d162aa83a509922cfc3d987e10e021efc418867f11c62e143448a4316f642948658b4e8e4f0afc32ec19516d10afe1d2865d0aaa058c15f85970dd63d046768a80857f0afc1d285930dd63c7c543465d832a0ffe3758b64848b060c0ca824507fe29c45858b0315f2) (ReplayFast.packedGroup 6 0x2bee1d28ae495f31bac4a6471f8e3e251257bc279066d2bd607d808a95e719948ea927695e3007c032810a95df0cdc1af86a5176d2bae674819f18490a8e1518a3e95c319948364ad38e2a0cea3f4d0c50fd12b46014810a957f0ec48f58da723ad2af60b0815f15b92ae680d92dc956f2cec0ed8ad6820f442c0834ab38cc228ae3218a2a8497092c57f45bb8c56189c2dd4a978302328a549d09d067517f631382210bf90c4e13383131ffa0d923c4c47f0af51dde3c4877706251c163828f5a8db7336c36d8e30951b0d4c1f0435987c60f841ac88a494ff371462c81811b6d29d637789dc94e321ec41a81bf03a2314c49b4a6f85ba21ee6bf887b1c5929b6012801d00460a444034a6382c62742528cc0713a5293e3228661138b039c90549bd82c627124d9c4330621234e4698e7c831f31b4620818f1ac5208e6b988231af2068464249a5938a058c50843c3934a26f41e183bd13650e661cc816b005d29366d181931cdd23ee35688fa948f2a0c54286ed14f928b60698ff491d71a8c4754a2b88f218ba513c3d114430a547f049c38d6214224c8cd971c46062c7664969851e423a180c30110cd21c625c85788bd717ac6ee8de5068a3a7a3e2c7c510e123ee6278c8c91df37bc69f8ec11d4a001c75948eb8bb6108a46ace911d6a0a8466645fd8bfa09320bdc5c706ee05ea0bfcd5502fe36e22fec5fd04a9234e0c08cda91a31acc5b745eb9bba0d0c1a08dd2849f17ac12748afa01a32b46f048a3851e4aa2448cebf1d6234ec662887d84ce401a43dc19b032e30823e9c0e70fa520164028e208d97490c36548559d7e38840c68cba88371d6c20d483789ea1a8c41b484d9aa2361c1a48d90908f219c6e148458602480c5cf4831809e0fac47f47af8f5e31e240bc2b7059218ba395ccc50e563892402cdbb1a1a387c0038e1a8fff47f43ff818f031630fa3ffcc6b034235823fbc8551ae2363c4e147ef9c1e062c6bb47e59b9a395472e8e49000e34723e5c6b324e91f163e28c490302359a3e2c19302fe31c23d7c7af187606046ae47af832605fc6334143909a050c3d747bd95ae2cec3bd8a9c8f5f396409e81411af51dbe38a8f670edd09a613492748f4725a4810479387be07e23bfd14f182116e62dc8eda8eab44dc89e407780ee1e4a3a2ced909c637b2395c1871b311c3e3f691b48dcb018c98346db830e36b2341d22f1ec113fe41288a30bf50f9e27f80a107cd17d652880a11731176632f86410bea2c6422085d88d031bc45ac467d8a922f9a33dcb3f08262e0232dc3a1050e028431e8f348c03180433c464f8b524012324cb1d014228ca318c3cd1ccd179e26f84e51bd11546024804f191114c62b08549180114ae26484c71681061629585310336061463445319c3e0604659452b9c12394c0c78c7a89d7483c275819b030a31aa275c4eb1c1510362068d951cb6064c65d440d881a065c0cd8c3e89d7063c63e44978c960e3c41a43ed957601b21a3c4ab23910b7e1d38a3e857f00b42124245848a01b46418347170e0d1c5ad82df030601b415f834707a242442928fe50992413c3dd8a4085bf0d1c5c3834716b60d1c15f818305be154c82742df857e13241a385251fca2cf43d98bbf0fc62a0c7e987b707da1a945bf8c9105bd0fb654183c315590d1e15f806d068e0fb45ae8b3f0b2247fc6d3815d07a242441cf8a430c622d3a1f6c06d1b4e05748ff839f07a242441f68b310b2e28d43188b4087db01b46d3816b02ba47fc1cf83d121224c4c14a85550a4a060c2c986eb102e1f8c38087ad0bce20c447184eb08a61964332849707da28fc5bb8b7d0f8a1dfa1f6c69716ea22bc31f85ff203e0fb47d844eb91222cec59b86650c7e17fc80f862f07db19241f64347857e01b4275852b16ba2a1459f87a30e0220c42c88347148514ae0368b3f21220f345ae8a8525ba1e8c3f18fd3155e01ac34b8b8089d715542758b310b2e14c453c8a350a560d1e22985550d8a18ec94183470cfa1f8c7ee452b8b2e114c362882f104e3eac29586810aa228d2298d09124320ecc0ae91cf0e0220fc60544eb8aaa1b1426485930dd6193c22987a3177e1f8c3f0870107661f24418909109d62a042988a3e89d73f4c34d865b14c21a5c2758a7e8cb70f0c2988a248c9f164c2aa8a75091e193c518865b21fe2cba32dc65b104e3c1437283c31565193e84892190766057432745518c763d62298c63b068f0d1c94144eb882613aa1a3c67b1eb10afe0368183057e2d9c5c3816f1cce0f341e883b324e61b0c90c8b5b167a2d345958a8314822a247389267089e154441e839f0f5a179c82a8530857f01b40c182bf16d249cc59f816f243249743608b2d169e2a1452186830ad218e4227828521fe20bc3d685e720aa492c5bd87c517010afe03681830db62ccc1ff8b51057e167432c85690c72113c5a18691068e43fc3688a370e8a0e7c14790910c8a40e41d98fc6868f1674417882d1fa61a5c5b184131f021a6c1a38aa2892f104c3db8fd3092e4a547c046db8d8205bc9398e6724ba48641d986830db619643878a89146a2c7c5a08a790c760a142b4844f21fe40ec4178b550f5a179c92587c516ad1c3e41c86fb0e1e499c34890ff0da218e4517470f90721bec41e8a33163a29dc31d82850ad247c43d746db891e2cbc58d8a751462))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2684134c6391f1506ae258916902ba1a8c26e84c10b5206ac5d983c722aa3d7c279906f067201e40989099072216ec6af8fe1092234446918a6713b236945f182691b3d0f1e37f8cfd16762aac84c85a3078a2b321abd23316250bde04b8127051b1a9c96e41278d32025e2d48097024e09145db4127812e2edc2328097097212c426084d7051a221409382970dd61e1a14bc2971f7636cc8e4864515e606d490c83e2852f31d48aa8b46824f2e1414b86fb05ee3eec0568861036a008c09342f791f645541a98a7e852f19dc339866f218e0bdc1ab9033018a46fc14b435790c206d442f915506ae229405942f7a1f237ec819835b10c10a3604b88850962119429a82d509ae025c25c85410fea0a3490d86eb0f0e2ca45a58b3b142a18e43488659089e0e7c36883c7105e47543d68f89147d0a3637584b122d214d416a84b9097e15043c3828d246610846a28549142a0e7c1d891d50c210a36258878722d214d416a84b90a820a3417b8a15073e0e3c1c886111ce63f8217bc4b122d20cfc260915504562dd469c82f71a0e01e4098826b086e06ac2dd8d111ec91fd625891690fea3e0c5ba8ba317091fd68b48b8509b21bec07d86730cde0a3496646fb96363b2a2ddc4871ce50a368b4853505aa19dc339866f0922381c859828d251e0a648aa8aee8a9312c48b491550b762dd469c84911ce606ac37d44d788ca025c25c84b10a8215243fa877910761bfc5e888610dd60ecc23483e107ca363473892190c7e135a41dc77905aa486c37f86eb15562cec5ac810f0b462e4c63081931ab11fd63fa86ff0dd62aac59d8b59021e168c4fe47f58a6a1bfc8b48fa10dd62aac4588b4b16762d6445a83c50b46246c5c98acd065207fc5eb839309211e1e2d089f28df7341c6888ef08a93025c96e44d996ea1ac469c4465812e14941ff8b68889b16842d18b30851b14d48b4928f21662baa08dd03305fe363204bc871097212c425f84c10a821a6c5fe86970d7e109c2f886770ce619bc2ff86052512431c22680970a920a34316846508ce136437d83b1059e0ccc117815b023600ba37dce17074624644a0894324fa24b226cce6723d20ecc1cf86fb09b2250a37dc96312a61fd44b5428d8a7e12441f8816f11fe0a3410f83b1066d15264be8971132a25843488b5e89b32a2441e88391fa61bec3c388e31325025e22684b9098212fc5fe86bf10e217fc94486050be212c434b84270d36150404b85351076261c4be892b12e224442a48998889b130425f8bfd0d7e181425c866f10e217fc33992890be21a5c25884270d3616a42a08245012e113429a84d9139a27244ea8691149527e651d89f889b32f445a383e11e42136204bc53f09220fc47d080970b76056a5a3c53f1e8e218258dcb5d0b3e2cfa3d2c7a5165927f64fe8b4723ce2c6a292c52510e12f9e1dc8bbe97cb166c4f8c59713e12f8e70e9071186d2f868d084f497bf104c4a54bdd9b3624622a4c5491efe1e1a55bcab71539246e1db8c1480af246c02b895c81670ec40594bd79a0e2dd47788d3897a327f40da8a7f025e04b4011807301892f362098e788073058c01c476d81421db25c5c6ff25b92c4e232853e95d72bac64f44d7873e135a505cb8b14152af63428f98837f06fc6ef4a63957a298c4df483b928224fc49e8b13162e1a6c4a18a89121220ec3e48697123215244a54b138d36250c5898a8910721bec866839f21292f16496877b12312eee4a78bb795f225421ccd03707312ea63228ba91e412ece16f8645051e18bc3538ba988d2424258cc4fb25190b7e16f8b8295fb13ec91b80ff0f892ac658c89cc94bb26841d389da910b277437fcafd13b1184659d8659078f2a045ac8b2916960f1c37f861089af135c52e8ba917ee2f345f188851809135e59d8b591562135a5d7cb29147e2d2c81d8b7697472d3c27d8b5c97331f143588c8a8dff1bfc8664b978c8a0a2c18d90bf2159282e5fc85951801164e50585931425217e1f183bb10be479c61c48859512113c442883c90372d6c5a68aad220e2dfc59e84c51036433a442c7ad1109135e47184d689b3455426c8779025e01e46a54b93867e043c7d08dcc961f16a4122498d961e487a4bfc97f130e16544c6497f8b3616844bf4b8b8b3648325bcc9390772249a5bacb75244607040de8d0096eb42a473f49e193ca278c91b89e091f723ec3e24aeb95d628525b8c3b1074633f25b0c6df23e52d561ab88a507c52d1e4fe8c74966f0f145564b338b462eea0dbcd2d036e06f46da4b0d97e62c345c990411b6d29fe5f98b932082070c53f4b1b9b7a31840c08dcc95d7070c0eb8aeb1a2927ce2d18bb88397070c5c941b593e606d40e781c303ae34220dac9f3036a38540e58d1c93e72c6c59989f31c1d2cce0db81c11a152c6e0da8e6e93fb3eec4fe88609633276427d89ce962f24241df892c962724241e2891892cb168c2d08964949b29346674b11877e2b624fec12d24a204ba4fcc9f911c627f206fd12901bd180e0ae8602837704d40dd45fd8d6a17f2586c1b719e50f060d783c0960704dc58149758b7e4bda383c5c50e0d1e1623b8974814700c4051403f8c4a00fa0ddc1bb0f091be609c86f8961716447de4b0384ba43222a6c54d1a5d15262cf8e86820b10bc082425b8a92096a580c0ed088e0d5257fc1e30415) (ReplayFast.packedGroup 6 0x25844be841f134e2674353868d12e2261c6ad908109f626547ed8b0b07e6104c3a98998883f12c44b886970d3226644c385cb0caa1ecc3f18e8512290fbe5e2894c80af015c49743e9925a24645f3893e876b12c46b7412f812e01ac2d4812f05130a2434f806c85130eac446412f812e0ca42d4806d025e01ac2b886990d4e05961448ad4825f025c03585a9065201b409784b10d4e1a6495284c702c90eb633283ad023e0c7c30043ad8cca07cc27a81f11e3a0be433c92bb07de12420b2cebd25ba1ef42cb87ba825f0ca40358541254a12c409741618c820fe4475812309e904be56c8b4f14662cbc32c8038812f05840358097025e1a542b686a1069904be035812f0ada2b740b0c06b012e04bc0b0856d02f2242434f892d02ca250434a894d07d2250a0b0c06b012e04bc0b0857115aa1a54350857105130ed4594416180d615c404b812f078e1a7c2b681790a820584144923f0fc21efc1d689cf15fa1a544ec43ad812e1a840358097025e0584144923f0fc21efc2b883c70d3e15b40bc85410d2a11cc1d68afd15550f1e52791c8875b48fc3f38fd510560eb2144c9cd0d421a7c2a0852b16822a7c2ca8843050e0a220b0c6a1137e2b6434f816124221f843e48adb1522107c34a8ae4875b4a9451481db0d2a28fa144d2a5146504be035856d075a04ba0d5c69d1295025e035856d0652025c4a2806b0652025c2a0864120fa2424496816512a21f7c2cd879717de250204bc097035615b44e841aba54a15b42b8809716d215045a18add146e2c840af81791e3202843ca88bb08421eb4267846e812f15c42a081ab13ba4a944e489cd137e268491f87e71faa025a0d5d2a50a8205840d5859b0ada05e41e390df0fce3f543f187ad0c8215c483e87df14522b540b080a105121db2210d1c918e10f1e2b88541254a166c0b083c715da291478c83a10f2e1c04297861720c90f1e2cd816108a214bc3f38fd516222b6484f8a3283574a942b88b2d169e058490887e30f5a11442a081aa8653292403542978962272a144d1c918e2133c459412f8756476479d812e8357422c521412f8f4e440a04cc1611379025e01c86e110ed01ae2d480970d3a02641fa86a119061a7c25884b900da245c4a786c1123224fc496894b127a01ac4a1412d812246c204cc097016602640d589090d423e9c1ee83b309621a7425f869f084e12e434a84c10a82250c1448779025a04bc03c80290046243406285790a7e18b474d867706360e8c14b863504d10a5e4cd8927127249b44bc428990c23d1c8ea83b107460b7a035c5cb0caa0a2431c844f1e7e01aa134c91d1fd224c20d5c0990166025c34e87610d42245c34f8695096240cc0d5810d121209a449f89411632250a134c997124e25e44c1896d0caa08f420984c50b3e3e620d5c861121102660598097013205e429a869f0d2a12c47d386a122d240d448283dd23aa2dc20bfc983123e25cc0ed8934813302cc04b87610d42471c258869f0d2a12e47d38fa107260264484817f16e9026629a8f8f013105fe2488d070d5a2532059c0970d3a150425888710ad60a5c34f8b13085206ac26086610d2a3e9c86386a107ba14fc3168f4701662d1c8c189c105be0bdc0bf40b3a2aa04b409780b300f200a418d890d1d3506ae589869d0d3e10a43b086a1164a39c41cf84c1097e198434a8407218e14fc31284670652273c1e381ab04d201e4129842902fe04241998f7084d323f47a7826913c628244db8a07135a27d48608a0484d305fc4ed83c704d2272a0bfc7c502fe31d2134c0ff243227e4417882d0f5a1efc57e89e104d2268a1e3c9af143227bc4fd89e5143626ec866877300d50ca634f869d168e04348aa812d035627f403c82530f5e0ca42cf8ac117ea08f45454329956a2f2c11e8a86852f21c42b584b1012e1a742a0853522d20a5c1ab91a10d3e1a547d386a1206a0f748ea83b107462dc44e082df96d6179c3a24297a2d21a8434a869f0cc23e9c859838f0c8a18fc339829713b6297416f89f8852f3e8414b42f7972e0ec216fc82f0f5a0f1a14bcb7519fa341c35682de82ff138426f817f173906ae8a087791731049e0878aac812f025c4a784b9024e16a412280970af21a6426084bf035614fc41b9155023e240446790e1114106ae2bc86a702de3c8a093c097129e049c0d586ff052e149404b8127035612c45b384c106521a9c17b43298a7e2d1c6d99155065231d217bcb3705aa45a42108b3d0b460bda210d155243613645c142978356049c04b84b90af212c437f84c116662e0c5ad8b4d09f60a5c73f82d522d233745ba819322aa36ba194c5a3167906ae34c869b0a4a025c0938b670962276c59b8b3306520dec0d54329825a2d1c16a822b05ef293484c8a1483572ccc34b881a824f2e1c04bc097024e254434c8af8824f049c04b84b90962150434c82f70af21a9c0d586eb06522d2c5948b3b15560e941dc8691219a2264381882f1d7a2a043d6847d09d22dda0d5c4bf0d3212e47ce816f0c4a1e1441b921912021bac7a78bae824f06ac4a8812715f106ae04b84b105ee06ac09386a70dd61bfc1948b3b15560e9489841ab812e1a9c09384b9012e0bdc2bc84b1097e2ea45f481ab106e455437586ff18ea168c59d41ab8972025c17b857917522fa409385350dd606aa1e3c9cb1392)) (q (ReplayFast.packedGroup 6 0xf633084f31096012402583c10b521a7c2588fa7007a1134292853f0bc60e3c4298cfd074e1b3c69e886f0a6a0d32292c44d10960f042d4869f009212c47d3803d003e007402581750a49113642583c10b521a7c2588fa7089a00f61ea803c8bc70194031801f003a0124025806700d205dc6c080168bab060c4e943c18d2a0f04279c8bd003e292400e84f302ea1752279c4f3254215b4372856d00d215bc0318049009607c429a85e289e74a84031806500ce292403480170092012c0f8884b00ca018c027804b09e608522f1c551098517560318065041614fe024804b0a4913a629a8e7289af1bac4324475917a1bb4453445191821bac45b43c1916e1bc4453432986520f02226c06311c90fb62bf8fdc874b11d459642e1889a2d3a15fc5a30b323002153c3f504d22aec34a802b09d219a4153816115ca2a045be82e11b060c343ca8f1125890a9e274826915760fd434f84ab00560a7c15383ed074a114437886af15ce48c45ad8a8320c21df415f4451874a0a7c3788ae724620d2c54143a5874a1bc457343a583b60e945a642a789d22aec7e4892c84d34a940154161929a2bec5c1402b89560584134877304d200ac33482a71f3e2b52153c3f5054e13a43348abb14522b74535863d0d8a1144142869d0dd22b8c1d9876a854f4a4434f83f509ad09a61fa826906fe0584015869f09ae0a9c59544d788c2008434e8f0b1e0e1f72153c4e914822a0c153894e84d31a7c1fa8269005613a429f84d7146e29ec15389448a7f29cc7e2869d073e0b8459344d788a213a43348fc50c8212c434e86e9073e1b541d9854109ae1e5c380853f1e8620444a3453f96ae0b8453c44d7864e360c3e0838284d305840158b2b16ce40ac13483f5150509a63638a41050e18f422884e90ed64b220b0c02b02c213a434a869d07ea09a437884b114fa28e468f8b6c84d328fc5be8d1f1501058634a8abb15ca09a455d85a90d3e0fb4496402ba2fe00ac55d83a302c109a63788ade82c30f6c55d86950d4205841ed869509ae09a425888c889af00ac55d84e90d422904595869d076247244a78b7f014208f485b8c9a84d32aec34a84e90d4209a46c18fd510660594378853f169509a655d869504d10afe5738b2b16ce360c7ec854484d31bc4572402b861a13a435086690d923f14258801b0d3a1ba434f83f5073e17c41ea8183057e00ac1348a7916ae2d4456d816320c109a61348a6b14e6288c53d83270ba909a626b87fd04d2178c264857d164e1eec91844d79f2a3c3c6c18c1e8057245c4a58913125a251449e85cb0cae18f422884d680430084013802b005a0a7437d42bf8cd21ba41ea844907ea1a7c34e84611e1605b424887dd057e0a72274c4ab09621a8434a869f0ef23f1433486e90c821b7c28c84e915360d3c1d790472392289448c8f0b0142078464385b519b91de63bc86a115591de634a86a10f0e1de23d3ca91074a24623c3c6f115551de6350869f07da24623b9cabb15cd105e20b918e8edb41746ba47538cc23d523a2c3ab212d1c9e4a887038dde253237fd28f259906c66f681b11cc91bee32088068da31a7c887468d89e242e201cc55300711a160e88a2c8cff03ec85346358ce22e3230fd0a30d323cb230bc1531ebd18568c28bc88c23022423d91d5002518062248e9485ff01b422a824485f307cc0f8914f05f20bfc02845e78c8a29b22cac52106ed15c669588788a9319047d8425b82c6096c30c86850e02224c30f861722110e2e1dc86190e02224c30f86170f320e2a29fc563219914be1f28469060914ae904833a8a4b218442944fba1ca0f141db8ae889e716a42e084f500da440c12244e9954a0f645b944df9c9216f475544d980ae171a083c1071039135e3638f7a88ef11dc12244c783c2486224ad0932026032a1b3c13723360d9a240c14f06710c061af830088fb41f41d1447797f601b20cec1a5033a48720b0c16114ed0a46148861488df120423b862e88cf3d8c2549188882b04e4078881d099a1052232c1f103e60f6c06343e987d23e42226c6eb16951086870832487d30fa45b485a116a10f063e68e410782271a20fc5bf00ad0fa62cd859516b9072e5f981cb16190f0e2098b0a877b113458d43b5a30e2df21d6cf6b0ef20ce21a6c6451c7d01ae03589e70b2227d2194cb6107850a263938adc84d32a8c53d85e316c5080e8ea8f471fc505fe1a68adc82c329ac53081db1501025e0ec833880d716542cc8baa80af01ac2b6809700ae04bc4a285a9051104be02b806b0ada251404b806b00ae15b42d48a4900da1a643538d6a80af025c09780570d421a7434f86951f4e12c41ea817f040605844a04203926624e4571893109f6124a0b0c94d03b613ec13484931249015e097809700d615c42b685410652080c353854100d615b42b88097025e0ca420f83e91282080c49684bf0982131c258864100ae27b42cb8bbf16f20ee41de8efd122e248c33281610759080e20f83e9128212c41da892d0842080c4ae895312ae0c54352895a84070ed42588641035e16a422887fb0fc61f8438087b70f7e20fc440891707ae24fc32c849520fa244c4a689431d0a13ec91b82030cfd1086263805702fe27b43fd8bbf0fc22de41dc87bf25360c544638923124a0fcc3f943e9883e12c44a0869b098e0fa220fc4b11276) (ReplayFast.packedGroup 6 0xd1470d80cf00821efc19f809d01fe00cc3999173103a21d426d4363813a03fc1b144db8f9a38da09ec0ff013a33c43258187193a136c3ff813d068636ec0a480eb01fe027410a864a89b7027407f8c9d0f7e0cfc0cf872b0c96061c0aa84db04160ff42d4832d1c321c2c70f8f150d3211da385c0cf05ba0984284c2a10011136e04e836381d6192a09ec09d01fe3274678864b01d603fc04e864b030e1ffc1a18dbb02920d0470d813d0f7e16a40678041067e00cc105887d1c3e01342158ad305ae369c26d806d0e42137428687d50e161b6c1b185088f7f1efc0d780ff013a061c3cfc64b01ba0cfc8ca820b1ea205243ff8dbb068a0d0c70d8c9d05f61e7a3eec5c50db51efe07f809d030e33c40d787dd0f7e36ea3eec0ff013a4ba432547cd97b6137473d47c189c238d23dfc1d31c690b0633890c708f60b021a8c35100ea3d4233fc66505e619e2306c441080d0d6e3f285bd1d56351c6ff8eb9000e3b1a051c21f05664822022c0450542028a13ec1ef06b63daa03fc27500fd029e05389f683ff170c02b41fd9f8a15ea0dec0e70091066e35f88d080bf09f402f419983ba19fa09cd16313b9027e4e98f6b041e027c066c0cd027206f40e08c590cce33fa09ccacd0cce333a066ce6f1b8a32040e986671a2d027e1078f6b0f7e03e435589d3128e00c43e68043033645f40cc8e6f001639ac0e9813909c2345c28180910fae05dc0ba81fd233e22a4066809f1b7e41c482882e92482127424284f5163d07f612b81fd1cae0cbc19886b9206e3a6471c41fd8fba099c12e90371b7e40747214199806207fc0fe8199037a3b3c5668eeb065e3b143e0860d04ce097475b8ea905da46e23e0c42f1a663b9a306c0430f823cf20cdcf6b0f9a274c4a3860d033606f4776460d8f7e251c107860d065e3dac3e68043006203e435589d31cde002c72b917d03a604dc3ee8e6b1a2e1384048919f02ee033478990508fbb098c1998e3a8c1b02743068e5e8f9b274c6f986950d321f165a985a116e51efe10789d3128e1f148aa87bf18711f160e589d28f83043c8cf47bf8cce06d218bce05059b0b340e681c919fd0b3668581d31b6d02a618b828b0ca2217416680a9046601222d1c5a30b3e261a171c2e3021e167c2098abc8f7b13c434d92f28f7703d4567439999860e623dbcbdf127d04be2e1812e8f5b0c6c14592ae80331b1400c4787973e46340f8477d89720e1452f8a588ef312d426b47738c8218123b6c5c3083d105e35084168ed7125c37dc87b03ae0e12372c2b700a11b26464876d1a311b1e79b8fbf0fdd0eee1dd901713b918e61b78233066d186e54f8ad90ef62d2a302c0e120d5178e2a892bc80cf19948339201052a19141a6831b215a476c846806710d241cc18244d98c56189c0708f0287070c9c1c1422980c608a200bc01709b10a4600b8290825f005c09745cf802e2ea202bc01700ad02ce00b80b2883f005c20f4399802e0e622b5c0171601154600b88208837005c20d4533802e14ca29fc01711c1148e00b8e828a2b005c76f44f3802e2ec226bc01717f90b4e00b82d28917005c4bb431f802e0c7a23ac0171c9d0c5e00b831688c7005c4674459802e2eb2228c017091505f600b817c889b005c7b743c1802e4c221d3c01711b50dd600b852286ab005c3024323802e240a190c01711fd0b5600b88fc8553005c1aa4231802e2e42084c01711ed017e00b805e8137005c1ba408f802e145203fc01711e901a600b881880cf005c2314065802e23ca031c01711e1013e00b8f528093005c03f403d869e2dd2017c6430cc200bc25c803d0d2a3e9c34f838d0c5e11e428c804a807b12e4641820e805f00f434f8fa7002e198425c84ab0c8619e422484bd0d2a3eb435083d5223240cc34e83f7009200bc13f90b1260a023c22c88c906ee2acc1c98ede805f005c224864306720cdc13c919112ee182485282a9021208c40178849235e0a6c04d4049882e4bd419c403d8d2a005c7d686a10092486401e40499f4e1a7400b86610c860e4c31791ab1f5a1a8485b804920be477c7c38321064603e419c92df231e48ec30484d9007e012e1bb88c88093005c01ed22f1e2a0cdc13a8976803b192c280838f14e1005e03180171096019400e85a909e61b241e08699048a082a00fc1d11b7900760328063042a005e27986c9007a11d4031806500ce11344258069009e005c00e801f02ee13cc3648049009612e487b80ad0af20e9a027c4f31096013c16a85610ace15a45a284b91189013e0278049086b198c23084a485ab212c031804f0096114421a853f05aa3fcc27a8af113d60e1216ac53f086a16a422882d5007a13cc364884b048a215c42d84d71096013c34b886308262bc46d5453f886a16a401e84f30d92212c29f82450b9d14fe21a82d5007a11340ae84f310961a647f986a70a7e232c43288e710fe18e40b786910c36221a228d151086b0b5401e84f30dd611445b786990ba90b5601e844d09e601240258d3d0a6a154421a856b05aa007c032810b0d8d15ae2c785a311ad10d6031801d0ad602b457886c70b4610d434c85e28d8f212c00f801d035e05d4024804b160a263450a8193071e3d322f1c6eb11bd14fe27986eb007b00f44604525837a345a228c6ed09e51136024804b03e214fa1e0c03d08a213ca1d3caf10a01))) (q (q (ReplayFast.packedGroup 6 0x38841998e1918e6384c8aa8dbb026a386c1a28035093a38d48bb8e2f09ca102c08b40359c2603546dd83451c2640cc16b82591c6a45dc3ac8612800b31cc70980d51b761234002849d1c5d00ce13183331c31000e008836b0fee0cbc01a8033002209f4049800309ea1a8c24e8f63093245ba001c36b002200cc13e8035000645dc1bb85d481270dac008803304fa0a3407a84eb006a234c0a28003130245dc27081130e72213c3ed818106ee227a01ac0030022054c013c4470205000e1b584eb012600d4258836b00660bbc0c2826717fe00448aa828d026e03d40709033018a0b5c17d802701e20d1410b88d30006060428391a109ba177c08a875d0481000e37c91bd0006496a10bc01101c203140119170830339dc0c08cd6806b189431384b106d600443fb833306a2098c01981ef051a04dc07a8043130206bc2d4847701c2137408987370e6a1d7c10c80c7087a009c01280f11ce62ffc01a84ed049e10ec469910122d6085c77a40938b520dac27587f70066004425883c9035e07bc1998981051a0d4402180f5026e038423b84dd02261cdc3af8219018e009c04a8093087a03c417e8e7317fe00d613180350e6a1cbc3a3870d0972124430687f11c9510f609b83450222102e8ba873684330b5c17d821901e10f2601984b10235004e00984f48783127c6c684d912b10dae019801101ba053c0f3820a86d31f6402d419f9d4e22bc6f883451d8500ce0198011199a060473691551be203d40a780dd031a3b34199832f1d86067c19f83451d4e082c00891551be204dc0a781af1dda0dac089836915a240721b4ce9104c6333475a88d506d10dae26e84e109ca3ba4772843d0bde13ba1b4c0d706cf3e1439b419f8066004466691551be20634766832f1d8604dc1998e9104c603d40cf81af203223620cfc011199a06049708e6c81e32a5c723403380661fdc0088333065e13ac0cf835104c603c48aa828c86a338f40c08c92851b317c0c08dca833f45548ab418781ea0d0c1b34119a2aa07ca019c01101ba053c01981af03c608542d484770d3e0464371813d8d320a3208ccce11c02063476d8333065e3a4c764826301e100c60188c5e81e7112c74a40f181ea0d0c09b90191791010675d89b91d9100ce9708010806306346f540118022192c06e836300620cfc01980f5008206bc0f38c9d06860d243ff815507fa16a423b84dd00be23b4215850d25be1b6c355889c80bf328c0c38d8a80833b7432580dd0416055c36d820f0b523d443ff813100220d8c01980f500620cfc0e484e102261ce43ed89c3085e10cc5ed878f0a0e4624233869920fe1a745c540339aae061c62f40318022192c06e8031193a079c8a6820b1ea2083c0ab87ff0b521b6c3588041030e317c0198cd7237a1f447c940338c9603740188c9d229a0044020818718be45740f38f510ffe082c0ab86db0d6204c48ca80332426099c1b587830e5e41a42708edc8083192c06e8031193a079c1058131229a00446ab80f5008204440e48db080830044625818d0e56192c06e8031193a45346ab81e71ea21ffc10581570db61ac410785a90262465439b87390f161f6c7c98bdb0066484c133836a8067444c25082ee8063004432580dd0066010410a820b0b5206bc0f184771dba355c26e86e301ea00c408c40418c9605240aa81571aae1ffc36d80f5008100ce008864b01e6061c019814902aa055c62f87ff0db601060e386b106cd00ce00881870c96037410a820b0b5206bc0f184771dba317c26e86e322c200c639b87390f361e742d381630791004632580dd18e635a401880330416078c6dd80110fb900ce0188e8d0c9500c66b48c730c9605240ab8dbb0db600c4008820e8063192c2d48d69029236ec078804302ae1b6c0aa87ff026231cc0cf872b008200c402f8e190066484c06b82671dba138443987cb085e10cc71b8bdb0f1e175c205405f8c960554112833a80670ae491792a125c5004609f80ff013a192c06e8041033e1cac0c381af22c23b7439b84e10f16041c0088155040e1ffc82e8f5b06d22c0c70f82631c36386415c9076802303fc04e804122c21cc439284bb0f1e1cdc3c5873501e2010c09f819f0e56192c0c38033042a16a400887ff027a0dbc220804880233d6c70f805f1c6e09ac00887ca827b0cb41e08e191c6e440421b80d7113a387c3558f14808303fc04e864b030e0cfc3df804101ba0d4464e813d0db6136c6dd80f106860d243ff8e1b02aa0ff447685a908564b7c76e86ab159d136e07f809d0082192c1b1c0dd03c64b4a09ec64b01ba055c09e8aff1b7504f61a88c9d027a0d0c3ff43518c96079c3cf413d8c9603740ab8f5107fa079c2d48c9d08ee0d2428688ed1c35010607f809d0c9601048d986da8083061c07f809d0c96010409e83511b760d8c0c380ff013a192c020813d06a236ec0cf872b065a386467880cf0f7e207439a91010aa238da1a8c1e506a10d8e0c387c0808303fc04e864b027a33c43df81870ffe0d8c8a68dbb09b61c2c39087330082207436d84dd172a16a423b470b81fe027409e864b030e1ffc1b1914d1b760d1470d8cf10106033c3df833f01720b5c56944db830e027407f87ff0c9604f41b1914d1b760d1470d8cf10106033c3df833f232a082c0ab86db00821c8405c82d704a61a741f24041830e) (ReplayFast.packedGroup 6 0x3fc0c5834885f304140ab814f02ba07142708f470a7602d4500852701fe24220e2cce11dba3374626841509ba138c2838cd8820b055c17c81c919ba06bc17e82f9038a07240aa814f19c230cc0ae8edd189a32f488d84cd0d6216dc39681050fb6336402d84dd0a0d0d263588c3e85f30bf40a48155029e055c0988c3518ba315c62f911b099a1cb43ed81af0d6216dc285805b085e137462d850705f2308a17ec1af0b86083a17cc1c5039a318209acc490d6204d4219842f188a462462342ef98be062c61a42cd967e123c59e412f825e2da20e7c2cd03aa075c0e78cf485db075c0ea8d02858334340e98dba857b188c7cd42bb9dda074c6a042ab8b723aec756930b1a9101ae0358b42854f47fc1e68714851b005c13ec57b05a5092e8be8016833b34f40ce8cfc8133122404c410184960402001d2b10005096e8d78d850dfd09665058593143d090643e8d0c844f0e9459540458962005c2e18044840b0ee4496413f8d3203c62d48b0f040a3f12022c4c1008901a602f8e1a808b4a8400b815509721a641058b0f0d2a096402290c7015a18a4332865f004a14f448b91fb1ab612e47dd81951d5a352407882db1d75011612c801702aa082c34a92a10d322c3c1aa8241032a089c29b84bf05aa356c03488ed04ee36c477d8ebb1dfe338471a8ead1d2604fc21b804484b3005c0aa820b0d2a4a8434c8b0f048206540f090f317b2089c29b84bf1ab601a44768db11c023bec6a48eed1d763ab409f8684849f010c816424182a20de416a4219872a48ec1cd41958a824a8410c8195169908b625f8677063e145c35f4195843212e40ca8940844f12fc2e3844d00d2228210dc9db0ac6272210cc4b90a824a849334217a30203b425f84d6840b0eac03641ef8b82107a0e3c99f128d06ee01783b0835b1bc44a6419f8d3a0a9a0c7c6ed128d061650e8feb14210606000817b83be083a0afc15f01a632aa0afcd2901ae30aa0a2c11514de31da0a0cea91d6e0b6c6a14035917e00d209ac1c90f7504be1ff8b668233071c5344117828a270a08ac4970a0102361c6808c822712ac8ac40ff800233c2079ca63200503c607682c081bf160412d40db8b020e2a06ac1eb0c2d031606f905281571a7c0c140a98b7e04ba052c1e91361026607380aa812715fc444408d87261452044c08d2415015640b8338807f18a401f404f91722122020c92b12421bb4494403582120e9c35f4033909a00cc6c483451aa500ce1a183411a9d0046457819e801b063c3954005934a02640af8b0680070ce40858029257e0cda000c0030cce0002001c001000a2e7c006800321224b948aa801108ee16a401a80330d42409c7224035973e015416140338b520d8c0a5803325be1652019c6bb06ed00460008b9f000a0d8c0019091024a13c434f869902f500160008b9f001a000c7dd8f1b03e6004406080051c523bb401984770b52225433586e480674b947488b9f1f761a7c3538033014a184427a403389ba0af475a82611be203d47768c1703f6424402a8bf1035e0e7c14f809d040e1a643518033006a03fc19781ad1d861cf43a181371066044c39b8757101e08b410d83cf11c620542948ac8806b0b0c6d09085103a3a9c39b8757222900ce01491df021622b41be82c2800b004400181f300022e7c006909100aa0af406d80410b52081c23b80050d4e1a641be82711089001600080db000607cc0068b9f057a015484880410b5211dc34f84dd035e4b94353833b0d324b7401a8dbb1c42001401940358dc600d2008c0010022453a020c21507fa053c161401180022e7c00680111f7500d60208e00801b00043338001011200347dd914f01b612a401a400d8cca0004006800306c62e7c7dd8651009e0a2c06d822901fa053c10a80a90b5201f423b86a30d3209448f082bb060502260018119061d013e84682ed23bd003600683630c39003600086670002000c06d81f3001a00d610a83fd090100362d486a708ed000e0008b9f1f76194404480db0cce079c0f79219000600348a783df006a18e418784a7093e22e40278336806b3eec5cf80118ca240ba006c0011f76199c0f381ef01820be2001c4ab08c900060498001018a11dc001801122aa36ec01a8e130fee0cbc7108141066638641318c7301aa06bc10287470e921d2c39787511f6e0d9419f83451c361374351913f1e9200341138184818b000c71a80350b6a384a049c003006a384c00880010fee0cbc7108141066638641318c7301aa06bc714809306ca3edc3a582051c6a16a470985b303e638c407b81470f7a1412049c34322aa36ea01ac01101ba053c01a821480670d8409b81170e6e1e2c7ad83650556387c0198e1b05da47ba01ac0010022000c2d484770d3e00d406e81e71c521a9c4338397075648642588abe806b03748aa81e71c521a9c00285391c6a030434f8aa3153a165c55740059b76053c1a183491c42386c476869925bd000600892e1000600448aa8dbb18e6384c3fb8333065e38647108035000200140c282a1037638a417d9032800b0bb47b44001806a000c00887f7065e38841998e1904c645546dd80e11c6a493c000833f068638a417d80c3004a0954351869d07d100066dd8e35093a38bc27280e1091a31cc70980d5026a00140008e310862054c0798e36806b000c00887f7065e)) (q (ReplayFast.packedGroup 6 0x26a402989a1119a1a5434c84b1104e27741dd89cf1812272a029c0f5139a03644ed86910d8217dc37a89d70be21a6c34c89b5139e0c9c262805281eb273406c89d903b626d4350888480b7274c4e680d913b61a44051821b1392417c48489a114ba4a0c417805b13520a1431f863280b7016c06c87611109016e34c8695139e03644ee805b0b3a0a5a06cc0d913a64a840ff80d913a607bc95040d9814616a408289cd0232273c26280a30c8203d409a84610cc63c2c4df8357259a18bc07c828301b23f1434b86950d3612bc1cf909913ae27744da84070b96161c27d8f331dc6134c6d140d981ea276406c8a74826b190407a84610cc63c2c9478fc4823316a434f811913b904162b992a08147028c08281350c9a15bc8504135826a277425c916313a504d634a81350972294209ad03f020b041434c81050972276434f912f13b904164e684b913a6273c27c89d1020a12ac4e586970926275a082c4b9139a276408284ab139504164e789d313a213e42a183c313ae1bbc34e89dc8147273408289bf0d2a028c4ec4105820a277425c811993a61bbc34c89d8820b277425c89d3139a273c27c86ed0dde276c4ec92a10d2e15bc4eb84ab13a2124c4e540f59396273407a89dd020a4a8434b856d0ade275c4e989c90b16045c34c89ce822f1314412841309f21ed2082c0f513ba2764377854b13a503d64e6854b0d3e1a544e988830d3a40fc4e7858513ae13fc4e440d993b203647e286a1139a436c8d140d993b23c2c33086e9139a118433080d923ca0d34859838f121227244d0834714ba18fc05089d52512225a06cc9bf0147076c35089b480b7276c44285ff203e12e4258803f07e627244e584f70d2e27344eb909b21a617ea01fc0450d7d001e02d815702920554003820705de315c62e86770336318a003c03f00b6083c18681550292001c628814f03f601cc03c839f00ba0c9419d82250146121c1c78c5901b215047d38c610dc6290c4a887670549036605183ab18be303c1c7866502e205cc33a86ff248217b410e8fca814705e42a583b080bb0ae419d405b829231540aa814918ae099c0ab8c5d029e30d402e85a9040e170c62f8c61099a1ac44e680a30f1a1fac3ed805b0b421bca051c157029231740aa8c570d6204c41b6405d82aa052462b826702ae31740038c51026205ec1078c2303c2316416e805d0d620db462b405d81a61dda02cc5b10305001e003803f82aa1202003c0590b86001c02c81050292053c051803f18aa30f40ae8cb509c2041c2678caf08fe02f45898572807f028c0a4815502ae00fc33b8c630d7e1ab40c28b6e807f028c0aa81570cee1afc01f8cbf0d622dbc2d88ce4807f00fc07a805d0146041408b86b3068a467201fc5f1014605740aa815702321acc01f86bf16de03642d88ca4807f016403d82af1ce600fc22b92a50af50466051811782aa17c40ab86bf0d5a045c5b740d9841e052403980d880bb001c0ae814902aa01cc02e8ca9041e19dc65f826504be323c64c82b901b33e5c83b81f880bb001c0a4826b00ba315433b8c6280bb098c12e826b00ba028c003810500e6036433b8ca7192a1ac415c8f97030e334206cc0f50d62036444e85b1196903662708cb48147016400381571962052462e80f502aa32e4082813100e601e403d867719be09ac35780d9007e18d40518cca81b3055c0aa8cb9000e32c433b8cdf00b21abc1358105029204d462e80f519720ebc08c919d0d06332c17580d8826b12ac2bd400782aa053c003833a822f16c465e40a386861852003c0590b86083c02c85c302aa055c09a800708f211fc051871915660acc0dd40a3a03e1afc0518490800f016409a847f0b8605240aa814f02ae04c42b782f9254a001c0f38fa7046a31646658cb724c6333c08b84e104ce1ac41b442358f4632f44dc8c60800f01e4186813500b211fc23c85c302ba1214082814902aa053c0ab82fd066a18bc10f80a32376407c11a869f0156243400386c9197231746248709194108d646481f90e4e001c17a823485fb01642e182f9026a15bc0ae848508fe04140a48155029e055c03c807b0cca198432f866f0d1e1afc8e1802d0846232400384f51ab61b2466e42f9895604d2003c00705df31740c2c5b118c1001e0c285b1197230bc0038ca0830b32f44008007194904d60ae80590b861fb47858572822f310c2678cc880b301641038117026a06144a385b119c1061609a814918be045c0c284e119c1061602c814f026a05740a48c5f022e081c08281850b623b720e2c69b0d2e357a0c2cc4b020e41740c1869916dd04d602c820702ba04d44a385390ea904d62db811780b2081c0a7815719b631240c589470b5a337202cc10502ba053c02c8edd12110166082814f02ae0be41778105026a01642d889d280b3071461881551976041407a84e10aae1ce43ed87350e461cdc3c581310b521ac408b8ac700b210cc21b8cd7223e33546718b03091a0fac21f8ca2826b041417780f509c2155c39c879d0e621c940ae8155029e055c29385ab2236169c2d28c3f0dbe123409a83491e36061434c8a0085df04140a4814f05dd07160828149029e0714177c2ef12110716082814f02ae071417cccdb1892062c48441c582ae053c0ae8105038a3d1c29d80b50292055417c84f5093a1a6434f8909030a) (ReplayFast.packedGroup 6 0x3b32040c081198206446374081834a1972027c06d14920912025c3530d76463a001c003011a02c4524804b009e020405780570e3102be2e192ef23e9000e046804b0006020405980d90736078405740d9816602340588a490096013c040862b051e052c95e8393109203642f191f5066e0814977827905a903663fb8bba81670234058804b0006013c0408395029602bc95e84490bc647d419b92ef04f214fa058d1ff0096000c0408f79079a147414c814b02de02c405785e303ba2bba058c04b01521d02046ca490096013c38c808d0102005a057c5c705a502360758f5106120ce2033c12716b500f601e80d880973eb40178fc50006013c04086a1015e3ea494885cf01620eb40338fa7011a005c87391c70096294467e8b751a0e02cc76b86ad160a0a8c1bb84e919f102ce67e8b750b623b5a025c4910a6a012a057c88d00ce1a847d6802f1f8a000c04083ad011a471c00b857706ee274c4aa8d3c811b000c35083ad00ce3eb40178fc501020e6c26c801710c2274c2bd837680cf1a84027888d061247d2001c69f0d4e000c059839b011a019c73991dd255208cc073848b015d019e00180b307360e54046804f010218a4084833901f2019c1f281eb0271042689a837c8007023402781730d4e05c4001833723c23c5413f88a0800705cc3538171010202cc1cd808d1f9a06141ca83e508d2013c3c28bd5060a042478a800282e302cc739839b072a0234027808108d20f947e6862f030a0af40c3817123c105ce52480b307360e54027808103c207fa059c62b0c4e023405982d502e644cc0b9862b0c4e0cdc13c8678833b309c64b8c2882a3383469382d91a61052e0768173090d02ce0278a490e310236027808100f201cc524814b05360a5435386a30166047c0ce839323c2121c95e9191040a05440aa808d08be46c40f84205872601cc19c814f12d22eec38c80570fed067608f86a30d4e0a541478073009e0e641028339066e053c082819c840b047c351807300f2055488e9225033b4af48c8845f141d02ce0a58a4900e6013c04080b302a205540ce41ff802e1c620cec9690e32015c2808bba8167052c14a84d9149201cc02780810672051c0a78969007e2eec38c80b30339052e1cd83951492013c040814b02de078400b81fd8aea012a0a5c6a702960f941ca414b873601e402780810cca47fc90091e102e21a8c0a5814703f9052e35186650672052c0fec185060a066e42c84f4830b024443684f482e3480483941398d46126427a404f8d2a1a64040813906f60ce40a78fc5009e12ac258827c809f04e41bd8339066e02040b888bf0c8a04e41bd83370cde19dc02788a282e3053c03c88bf0cde17fc11c821f002e1fb451582d282730204506813882b33cc45a8858116b904e634c82d509163f140408695027203b424385bb072a0e6c47482d30a6a15da09cc69505aa122c0408139042607f41694139a3d204e434a82d509163f14040815906aa4af410c828c82b303ac2bb82d282731a5416a848b1f8a020419b813901d6039c07082d3114605648f4857682b33f140ac8789203d056634d8e750472087c29790368273020406ac3550d7d020609c808106720cf40ac856b04ee005406a90f10d7a4af4447839508d20c1434a83e481ab020419c8159067a09dc1ba408182a606140b8837502a6061404092bd04fe2bda040c153030a05c422380810d3e147a040c13901020e6c8e3839501aa08340a9818502e225d41f28639149217a401f819d177502060c38153030a05c409c84470cca0a549008fad060a425c0409168830f09c41368336830b05cc1d341718d361aec19b888f0d321adc34a817102a604e422392bd073611a41f2830522d212c428d4171a1220e5483386bb0d6e0cdc08292bc827304e41cb917d02720e5431590372122111c19c833d02b215ac13b804905aa005411c80eb230235342904139a3fe111c1ea83cd027246cc0b8816f03da061419c833d026a15ac15380e7096a12f47e2857712aa14044b382aa830b45f40b8c3cd0272111c90c839b096618ac445844706720cf409a856b04ee08e48c092148273111c1e684c1026a12c42e291ff02e204e20b9c27b10d505c614d839323620c6407b81f08273111c1e684c1026a45f41cd413586720cf413b84d7231d04660a982d2820b03b43a740f586de0dc402440e981c6482a047c08f01460dcc5dd8951011e028c1b9894d0d4a252c07489490be61b8c950907f0ada24f438f894081d3191c8a4408f876603d483383ab065e041407490e11776023c022410582aa0ecc07a90670756424414a91eb0b9a3f8207ac95117ba0dcc5248bba81472544102891880b72f744a840538e320fbc96e80531ad6398c06d86ef1555014e96e8e63254a3af430d855b25ba190414383a1225e40fc5558b29244e1e548a5863316ed00fe0298695007e036409c4053807e0364603403f81b200fc442805313aa00fc4ec805b0be6459202dc0d913b6014c4ea89cd0146272401f840107f622143fc869f0f86273c558909a807f274c14b8699139e1a544ee859d091a274c34c89cf1396028c4e489cd00a6275420080d90436016c34b803f13ae0fdc38d8eee80b707bc2218ef280a7274c02d89bf01ea014c3328217045a4602029c9d300b626fc07a89cd01b2276c34880a30436)))) (q (q (q (ReplayFast.packedGroup 6 0x2d247e082870c7a1d8a0b2c44f0cb21b0c4a18b57146a3f042e582870c7a202208bc049000e02ac36f86410daa1a643b88697254a1b5c1cf854101ea045c4a58a3d0d363f041438aa923f21ea207ac0490156001c3778a49207e2b5c5728ad915aa1a642c5869715b6045c57140498372232402481b90d32060a055c049037203d405581b916e603d607a895100924a4409ec941125a1a544a681db0d42246207ad03f01ea0124948800703721a541e3869f254a14641a7869d0d4211cc0b281710b0a337432480a1022e28f207ac1b9169e001c59f8b2d027a1dc45ae89df09f22dec9528a431f861eac3e485d90bf62e02024cfc5075e08140d5903f007e012407a8951165a290c52487cf15d103d60dc81a9041e1a5c0d58007040a22ac01f804914921a641ab8429041a03d477382010f6e250a106c1ab0352292408e4205837208149528a38840b06e40038049007e40fc0d58b732542251c2a08b3516463f043d48f05219e2a2455286a716a506ae34a81a9835206e4464903f000e081410681b9069e1464107803f1cfe080449f8941128624f408b81aa841b06e41a78519041e00fc73f92d104021c0a102c1b9119206a434f820f007e012435392dd0e06080473783e507c2202c3a285350a9106a60dc88c9007e001c45585890b1a1a7c598411d8d360f82088cbbd142d03d64f48e6e813f0edc48c40499f8a01241d983ab1f4e00f2024c0490d420eac1dd40498d42027c024803e813f0f2c2a440498092001c0dc86a50d4e083c1ab88c908522ef404f92d11cf202ee33d8b5c813f06e410783bf162e2b8c56b8adb22f62f32024c6950756044201ec4fb01e9001e23092a11f8a1b4c78580070cc64a3a003c03d000e012405d809f022313ec34d80f5a05200fa05dc0071e164a8491980491f8a1b4c23086990d2e1adc4878663086a4694825409f88c24a8401e80071f8a1b4c0248f0b017606e4107856f01b21a640dc89d3041e027c066869b1f41027e0dc894701ea02740dc894713a6083c1d7869b14b6027c2d08a4c81eb06e41d78a5281771a6c1f2878107c1012678592a1037223247e286d3073e001c01e856f0a8211840ae80490c3e146486186a30cc6111c317928f05061a9c27684a520e219fc8718609007e0fbc75e81650c660842024d2a11f8a001c23080bb0da6198c25784b501ea012423190e1209503d69508fc508c2001c369825b01f64a3c0dc88c90176083c01e815b151a03641b88ab9007d02ee36980f90cc61bfa010c86707be0362003cfc50042001c950846103721a6436983af1e1605a405d86b7176a187c5ca8505209618d49598324817712d401092a1000e06e434c8461007a1a4c1d786971e1605b405d81830da603d433b84af09ae1afa07ac1af08c203d40f683df206a204c920925708320bd426b80d186b616d42d880d081eb036443380c1042e19b206ccdd11cde16f477540bb8372077c0f0916d01d60ff435f833b0cee295c24840218d36001e349800703f606e4464803d023a1a4c0dc88c9007a014c34992a11f8a0ebc01084610da6198c31784b5095e03d43538f0b0d4a148c0b68221041a2a4a003c1b9119200f439392a50372232401e84610c82198c25a862f1e1646bc0b4800708361a9c102886707be02ec8b890c3231e2a4a05dcdcf1cdd001e952866308c212d4320862f01b23c2c0b491af254205741418347037223240d7803d0ade150424685190426077c87981e1233212b4102821507fa46dc16b875b026210444188219067e0cec19c835f23860e7c11d82e50be2001c1f380bb1d663b0454c831281771e9408881a901ae1e0c189871d017634d20d4c1111eb61b8c76341118dc63ae2003c1310352001c39f873b1fa63c942f28ae307120cac08887370f160d3c65c8f5b196108660dc80531191084e0dc92a50cc6118425a86410c5e036478588c9007a084c08ec4af00a603041eb81f706ba047418f9298842f01e430342138c82198c8d78021053a0884354820d152612bc07a420da2aa08ac90d835f00f607b421291b681b3190433192a5068e12d406c8f0b08c218bc7b981b925421a8c28c88c9007a15bc8d786a5040a219c1ef8c8107ce39aa01ec2690372083c34f86950a3223243348fa70ee63c2c3509035007908160dc84ad07fa2a4a091c1230959023618f808c8033172c32a801883ff1f142c4858f16b9049e0938dc11a26074472b41bf88a617820dcc76d2541069634d90b8830f16842cd8b5082e70b845a6414b82960afc5e18be5179d052e50989f1143d0196353804d80ca1db419192a30a7201340ee80a503d6353400b404d897e130429b81730a22013416a40658eda3fcc29c869f0296297c34c81730e0e45f403283b307c2426408a86d91775019629c814b02e645f438385110a1a1a6429b8ff314be3d1c34f84c105aa013403290e10c5218b41838329106a0fba026c62d009a22843008da8809b013413a8222830b03745ec8d6c82e7478c78986a317c105c655b8b2e82a307c478e91c0829706647ff80168283114c209859119a6295209cc1510281007e3018317003e343a093ccfb037206fa084c1c9039a340a07bc86103e22422073c0f70a090366230875b1026107429940b38b6a3842058c3a10cf902be1a181370e09023635187e8810302047148ccd031a) (ReplayFast.packedGroup 6 0x2b0a08bc005150503de002894e81e700142ba40df800a2dfa06dc005180503260028ae6818b001459e40bd800a2d6a05dc005170d02ce0028b66816300142bd40ad800a15da055c0ab015a3b842668d9c815b133c2658da081571344774409f92ca168c4b8409b800a15e2049c0f506b1022e0a7811880e300145c14063901a418c0e54061836a022c5754049800a2942023c005025d01060028c0e80770ea4001400f8c86199414a8f55008e12e42558051001e0f441e986050ae20f44001820f2156260407b89470d1a0dda007c2950cca12f425b86431f6211747aa8047097212ac1ce80492626018c826800f07fa2f64977830b043a0cea007c6431f6212ac25c80470cca0a547aa845d096e0e74024931300c612f40078679060617e4139821d0bba182434c84d70306357c8be8376801f12ac25e86650c860a541ce8047096e419c25c8f551f62117402880492626018c01d800f063e3e342288333065a056c03083850081018600288950a261c62020c00500821564008403b852a19940fb8a270616090c01d831f0492051c6af4049852a19940648fcb060e09bc002820f088a094434b86a30a3207f2023c005097212ac33286430d42011c14a90f91eaa46bc3e98049041e15c40bb80f90d360e140e34049895643e49008643048e4c4c038902308a20cb40624047800a1a8425c87190d32001435084b909561994023884907460ec422d85591b8d011e0028697096e12ac21384bd01361aac350833f09721994321831b1eae0a2c44a85590fa621747798ef91d923aec67082f7008e10b413380d70eca36c201cc00502e500ae002864f1736151c4c2401b800a1c6200cc005131d001e562857d1595001652480050d56006434f800700361a8434e92a10a8205fc0b88473062a0ed200dc0050d5606e404f801911924a94003802b041e05e42558347007e298c1008c651c2a0014355809f00321a7c0dc88c9254a001c2c485830be9006600c801b000a1a9c201401b9492006c002809f254a001c521840316d22ba40ac8b5d01621f1c82d865b0d4a2cb425580ba803706e45b94019800a06e48974005807200645c281b90072190452492a50cc21a7c7d386a10092006c002802b07b648bc3418f15020a0cec8a0822b02a1006e02480390d3a1a7c52492a5003617c4002802b000e06e45b7806116ca2df45ac81bf167501860558bc10afa2ee2002c1b916de027c003820f02f2001463f80b31c6501260dc80390d3e146201cc6950d324a842a086970032001c030803909ee2da45c08b3f07862d7201ccfc500921a6401c83ab073e1a5c00c86410d36024c1aa86790d7e19941b08b8115d22abc1a58a8481270dec35f85f10372001c34c8061112a1a5c00c8b6917022cfc05d8f288073012401c92a10c824a940dc80bd015a0dec91780930cee11e435f82f3172a05340fb40ad80c21a6c95081b9042a181c21c8007037202b473940bd8d363f141d592a10c82001c0dc83df05ce02b623c85728127001c0dc8572809301cc03a92a1000e06e4245857280331b7c079801900734a8400381b90ed23f141d5811d1f8a0eac34d803d009100660798fc507561a5c36f8007037200645b180610f4600e43d8869b051100e600380ad01e63f141d58add013e20e478792270d362a8a00cc0f32542001c0dc80190ed23f141d586970d32027c0dc818301be2b8c56b87b915b500660798fc507561b7c05681b90d360bc400c803900c34a8400381b90ed100e60dc8fc507562b5c04f869b15221a5c57186df05e24a842a08ad900c21f843e480930d322b6a00cc6972542027c14380db1552194c01c8a9b09562a7c54e80190c6e2a9c80f8405017903ce056809f000e06e45b78b6514922b940b180df01b6196c3708aab16521a942558b7d1676001c5b281410d4e2d62056ca49254a06e451c92a5000e28dc95280ad147e4a9434a8a42815b027c95280ad1452036c34d8a24815b4a9451f409f815a027c34c8942815b06e44a38727013e1a7c4a1409f8372001c4a280ad0766251c95292a108aa150449680f30d3a252c34a894d09fa0f0c49f802b0d42027c48440f3837202b41d98455128e2544051869b0e0502b60038945015a03cc0dc89470a8a24f495085410f6644e2079c0f30372251c3f387011faa18644a88fc5073e0eac350892d07062462079d2a512260a1c142892d122e0eac83340ad928206e44a380f3015a18643808545127a150c895913881eb0f0408d40f3800e2512056c007128a02b44a8815d220606e495289130992251c3628007125a03cc01583db07b224fc48b891908a64a842a083ed0fc61f9c82a8fd51292360c323847c815b06e4003929f149213240dc89470afa14b43f38fd5254a24b448982870e220e1a055c5850afe2faa029c5e7235612d40564049800e05e40dc857101e638aa003c0f506fe012405586df0d86001c0dc86ef207e4a9408b8727165244b40298a3f089e162c32c86a7050e3f0c31e8519069e1ea460e8802822f190402480ab254a1b5c1cf80f50dbe001c34b86990ee2045c518869b1672194c54e86fd0f32471208bc00701561b7c024903f0d321dc434b92a501ea045c49e8b1d163e28bc59384f90bf61f1c34d8f0f244e2a6a08bc0ab0c821b5434c8697254a150407a86c3089e059408b89411466)) (q (ReplayFast.packedGroup 6 0x2d629c815080fb3c2c0c24015807e005401381cf032a01f200ac027016a45540848101002a1a9c03281c108d204a4515809a825300fc05a9155002a009c0328252802b040401280b522aa0404094910502a6042434d90950d6e1aec1f28333204a0bec1408014820302d48aa803f034a01d408081410212199c01381d704420f8a0ebc66109622e5c3228494834b02d48aa81090d4e1a7c1f040b5804e02d43b6869f0cce192c2e3850f043904a600b8026816b009c0e785c7039e199c32581d7034a075c03a8027007e464c05a823b22ed02d634680b50251069601f81a504a701048bb41d79e8e14ea0e7c76d004d04860798376816b43e40904027839e45540eb80b502e24a7c33380f301fe251c1078377039e053401341d782e203cc0b8820f007e4a7c03e41cf82e200fc10780f3253e45da09dc0b10c9504ce09d81331b89070614a84d8824b075c0928cff0382371200fc1cf003d07ce0f98acc812b025424d91b0835b06b402342498d42006a102c0f100e904be376812e83e7226c4ff41d1871e01d20e5c6f1040904260e581f3007d027608482ed1a9207447004061807e018457580fb013a0332123c0b10a01064e0e08cef032630b2122cc53222d090e37d883483af04940e181d719ed08f625883bc847712e40a842358e0e19cc35f422d818a01d210cc30f0c961b9416489c484273e9c01283dc817b2d6496e86eb0179080e10185a9022e1a541094203922e045c09f8a7c822f045c6418f7c83ff1b3448541ef99d611b2092c1d5024900ae2d4802a820f06bc08341e38eda08620c4cb5507c1048e1d9830081db03b42dd40bb833e43ba04cc099239101c68928070805b06240168695017500b60168695042606241dd869516e600fc4a8820f25a215840f180b1095622ac59f81231f49078e740869903fd00b60c486950d3600f414a839d16e600fc1078951155e1a640168b5c831300fc1e2818920121b7c00d41898dda1bbc038803f0dda0f1434d811a82eb26446d081891c5104063338101103e4b841cf866702ea1fdc04880f902ee3d1c29b4175873e078c04880f902ea471c033906683c74b8420f801883bb320c00d4033802200cc0d185ea8223044450141b38b8a03ac22384d7221903261c080c8835b154c111410f84660b3a084c2bb1be1037e2b38c1a818b16a4032804e81871a9c02740b78b123e8a051c10f128d01d603a8942811f46a408482c080fb01f47098d1b039a3a0203ed15f036501d609e895101ee063c09e895100ea12e449e869b0d2e028c4a58653096224fc3db859d089e2a2438b883c80eb04f410e40499bb6012403a807d0306081c104821d06aa472a03ec0491bb616a48cc920500364bbc8d986bf072e0cec2ff83a9047101d60248ddb240a0bfc2d490911b4e0e7434186270c56006c33c92ef230214aa024c04905fe16a496d85e3073901260aa80490b5246d2024cddb1cce060c04780490962356a024c21d032a01140f78eec804b3e9c1ea802507a612c4819804880cf0e3c00140499f4e0f54350869f004a012400b90b900060e3c430803e809301247d383d50d421a7c8878025016e1a745d085c5097212c42e184270a72019a024cfa707aa0f4c01280b70d421a7434f838f09622e842e2910f084e0b7c01f80490d9e170c0e984bf084d019e0a881d28093037c08d81ad018900b62c482011725009634a88c90d2a198405b86a10d3a1a7c7d383d307aa012403382550f42094c7a28235005a009419a807d00ea109406184a5098506b60ee8116821f06b407b40678b12019c5558b7d1502043c11e8dd70da242e426f40678b121bc427e811b01be045c033823d1bae42e475540b78d3e078c5a9822d0d3e02dc1e983f5040628d205bc22d0d421a7434f8fa70dce0f5451a8645069a12c424a823514f22a845ab803f166208f405b8d270b322d4425c85ce846b1e847a288a08247048c831839c845b1a7434f8b570ec229e414280bd0c761b040f18b530d422a84641802f007e2c7c27384b11661078e34a869f0d021a7c05e40938cca191418d80930405077611e865705c5074e0e98dfd08e238020e9c1d31df6139477b41d388e242ba0e3c4c7212106f6591811d0dda2cb206dc1c7174e469c06d41b793160b2c34592c5089206f2092c1d30a49048e14a9092823f011c0d7814b0b322102055ca4d22aa2b32053c699011b06dc092811f0456171c0ee81e503c61a7c48084bf011a048c8aa821d193a00e405380aa8247079434f81dd024a219c091839d0eea438495e41b78d3206dc2d4822b8d3e006a0dbc1b71b961a641158b6f0d3e081c27a82d5097200e411191891bea10045bb863f1e9d08ae0db8dcb1bfa1ac43568de10aa2380a0dbc6991bfa07ec2de85c7119106c62578778820306dc0d88e26800b0014080414b800a052a113c005059908960028258837700140dd4223800a089a033c00500cd088600282f682c300140b0421d800a2eea10dc005159108660028788842f00143654213800a291a108c0050a6108360028e4c840b001479141fd800a0e8a0e3c0050e5106fe002896e8373001416141b5800a47aa0d5c005224106a600291d282ff00146f14173800a4b520b8c0051f6905960028bc682a300142514141800a0ec2097c005148104760028b2a823700145564119800a) (ReplayFast.packedGroup 6 0x3a8428440319c4a33140428d3b02be06bc0518855112202040f28031026e4bec39a872301720b5c00183de8033053c0d780a300fe31cc6868e1f0106021c42a801904ce02048a281e505ae47bc40240879c3e028c96f8d0511da07f40468e1a80ff028c0c68cb31862021c03f92df1a0a23b40fe8ca3011b369c16d820280ff06bc051885504ce4be48a2808105ae0b6c1ef8ca3054e0cda013c0a3029e4bbc09f8f15001203c402580b300fe0b54001831d011a0434013407f8a1a01fc19b4009a36602cc07a92ef029e03c400480d30136012c199832f019e03dc0f2838d02031a8c0cd40f781e2028c0fc810d01cf039c05340cf814605041ef8867004e0a7c23a8d411d8633347538e9101ce10ac06785d31dd1034e05186b50d463d247a28fe3036900261978333029e4bbc07884dd009604fc05980f5035e028c74586a3001205046d3820301a606d40f280f715a2095207bce8b0096028c40280f71bb23a5c7578345009903de07b8101054230c416d8ca28203348416d8e8881ef17440518a2501ee349468183451a6d03de16d8e9d1baa04dc1b392fa81a70e349678620801306bc051829f038e2e5c95783df10ce4b3c7488d411d6a18840698008816714e4035c06b0166154c08e40f58002054401481fe81bf26440ba819103463592013c3df10ce009a06dc0a30c35031603a8114816b466403b8231029e02f2051c69b04921a6c05180b5003d030e3b58500816b02d403380a30d4200fc06280c301b612c425c8bd90071036e05192e88187028c061803f096217a48b4824322aa01c2062c6a10151030e34d803b00da028c01d809e816b027c051c0a3016902f646181b8816b1a8434d801a814716a4061409f8126007a036c01b002b0124124869f002a01b404f80a3018a02d419c40a3813e012434f869d0282028c05e80c58d3e012497a8120817b0cec05ac4170241028e3308233046e0b1415c91431141027e02480151f4e0f6c34e8661250a01dc8cc92ef067647d40a08b09046e1824962409b9b4e0882031c03f00e23c5c255806280c3016c01e83e100c2199c64f4075870a070c0ea824480b703dc04d818f013e01d402d803b1225016e051805b0d36246202dc029067e028c0ca84b10c76027c04d86df1286251449f84c9177e0ecc02d86650c161a5c4a540a3929a1bac04d409f81361b7c34c821c8137254434a89510096028a04ac2d5063a289a049c02902f10196332831b03123f8a014c76d0052023c29c4029805212c401f801f232a2e845ec916d01d612e447c8f5100ca0654474809c80cb007c01f80490072019c1f183390126050201cc09d043a088c2b2803880530194014809b01e2023c03a925d0eda025429d409b805212c48b4801e805300a404d803e805300a404781f0813700a43b681951a7900a604d876d0646171c014814d025618c4116409b803e2e9400b408f818a05bc032807480fb00ec1f04015841e05e400a404da5ba2aac375811a80970134012804a80d715542b48b20809701240bc801e809319840358fa70d3e1a8401286950d3a012400b90452326012c0478213003e45f46c98251067212c40a0905100f9023e026806a809301ac34f804900d6009400f916d0d42084c330869d0d2a364c8ca825123ea12c40a0818500fb0c6c452406b82e201ac7d34071824a07ca035d2eb00d61a5434f807d0cc205fc29a86a10d3a01c40cf80b102da05a43a9847f096e109c1f8817d0522087c0dd871280e323241ee91d508e600fc2c4834f039639fc038820103a23b6203ed2eb0d2a23241bb806b8d3e1a5428c404d8d3e01260128204803338841208e1e8027006400940278d32042400985c30455004e0138013004e00ae34f86990035009e013803f021207e401580491c563bb406e8215029e368c0c580751bf64a7a024c049040900ae013803f021200ac2d4804d009e012403a404d8056004e34c8027007e3e9c0fc8013009a000435383ee809b14e4020400581be086c2a78004802704241ce829b052a1714013803f002607e2015c02b0d3e006c34c802b9f4e009c01f804d00563c6c92780db02ca01ac58f855d234d01ae2c3859d168a158c5c4402b8056060a026c109004e00fc0fc8181120e00fc73380748057241c01585870421009e0d7801f80d6009c00a803f009a007c0e481cd039e4bfc0a4814f011e339c0c58101043901ae04f801e804f00fc00f80270d321a5411e401f802a4ba401f807d004e007c0ca8dc8803f01f401f806b003d01f6013807d0eda009c05a803e80fb0054013866725c201f43b68edc80fb0054973810101ea08d410e406b804e005403e84b90135013602680270eda065471a404d802a009c01f806b013e013434f910f0eda02d625c80b5011d0136013803f009a1a6411e404d80d6009c01f8129017a0134258811e813f009c3b6801501ba35f409e809f02020104000413d802a03746be820b02ae0d8c01f869f09ea1a6424e811e813f005406e8d7d007e027c09e800080d700545d0919511f201aa094c03f0b3e12c4113406b804e1db401f806b0d4204a400a80dd1afa1a8400086a7027b00fc11281870aaa2da2035c03f011e01ac01f810102531a9c04fc97f249e027a080c025027901ae013803f016a39a406f81010d3e12a403581bf0b3e05ca080c4a90295))) (q (q (ReplayFast.packedGroup 6 0x5ac00981e9002e0aa4080401781e212c48d88665060623b42888016802703c401d8001014648544bd85010352237478a8095004d0036004803b00020ce419d81a9001a004c08a8019011e03c400f88dd012a0414013c1450405007e07884dd035e00040f49245003e31dc87082d4803f02bc0209116803300240098115000200fc00c809100ea000407d802902ed0066061803e8027002401d85e90001003600083910146103426a8b9f12f61dbc7f08073001a080c31081ef032e01ba006c001014600fc7e681268013027c000808f027e03c406d800909621df425c801714be1444280802b073e0a2c01340098002028c0a0850112f6485419c4001802600640008009001a19943b68218801b004c00c80012432012c051802f07be12c4956801e8003004c02580a90026007c1048207005200c400c9219009600340518005000200cc1ef90ed20f2180486b40338012028c009804b003248640188029000a00047f1886701be32741cf8eed01b6003402980268063004c09f801e8057191425f82d508ea043a013c0a310ce01340648227008e076c3448597151d004e01580f30032009c10781c70062028c02483df10ce03ac0098214805700ac78d803700660064013820f038e002405e4037801a00ac8d58027041e00640e380310012028c03686950d320f7c4338895245900ce0198019004e1914006800900aa0b42019c02700124b6c19c802725b60064004805c80270524009402b816200cc00c8027041e071c01b8b8f00560064013820f038e00c400480a307be219c64e403780660064013820f038e00c400480a300920f7c43381ff193900ce00c8027041e071c8cc807700621914051823101d23eec0a486610f2500c600c80270012083c03b9199038e00c411880b502aa0ce2018c027003200cc332800d0636191400482cf006208bc10a8229029203f2019c027041e00343328019063601dc8ea8645001203a495482cf065a08bc11b917900622e5410a8131029202c43ff8323253e002401b801906360b5c14f80010db61e3c90985d1049e099c4d9403181d6009e0048033027600640198645001a1f4c0188019243219940588026806700c400c801f2432003405191ab006619943bf802e80670034004803300a2192a019c00d145500c600c92190055009e00480a310ce0f7c363401980321a6400c801f027e060c34a8027001205c407981591db9009e00f80190d32006401384f32391009e004833b003204fc8e4847b058e19bc04c8bb50d7d006600c80310282009c02b80332221015e02b80190282009c00681b50062002400f8029035e369c0f281e7041203f41018421015208ec004921301fe0b6c02f88ad00d1017e00480a321622b4c02f880480af00640418140806300640048141004e015c018864a80af00640a08027239200ce25c801a804f320c00f40198012009c00c80090066015607183fd067100ce02b8695001a0e6c040866500ae0064006800901460ce496d83fd0d2e037484383048033002400c8027861e2fa440f4019803e04fc02b400d801218ac00c8027001a212440f400d804e18ac4248019001a028c004864b083e009c3168141052a0e342fe8c39005a1ebc10182d9081243840764027803218b43158009069a475401382b70c961db4017804901e500be00480a307be219c61c40278c5a18ac00c800d0012207c15882b500aa0dec0db4019801a002400f813f0032009c019802e804f006400480268033003400f813f00120064004800d003e04fc03f802e8103002405183df03fa211a03fd2db067100ce96d82ac805f178c19c40278c5a18ac16282af0bc60cea00cc1410c560a6414a91990d0646042f190f4801b18b431580090146009c00c802f00fe00ec8ea88670096012494291990d3e015458a8081012e03cc006803302c21e9c0d540818c5a18ac162833a80ff00bc03f814101060204104801e8107077400f4081801201fc0a08295084200bc00f820705aa1dd495e407f805e015e00480a323e900c63b6801a805f009c004802f0062207c5cf81f5003d00c60178027003218ac00480a302820a54018833b0e2a212400480a319161ebc1a0801f19060132018c02f02820a5401380190c5a18ac3138009014648549128fb901121ebc20482d9022e007a017c027003218b4051803b23aa3e9c4334027804e00bc00f8c8300d900be00d80278012028c0258027067247d496f9215061e04d402b402781460e341ef828b0281006600c8fa70035006600f80090eda037c363804b0c5a18ac31380290412022464e84b903590026004876d0031008e05180c9009a011c19381630ef605840d3401982e203cc004c01900124bb400480190972437200cc01f0032005c00c813f0b52012c02785390012028c288810b22aa008c0f88787000200ec0024019814600640ec802703e2007a013c0091f76000478d87548033007c34c8009003214e401381f1021a028c07385390146077410b4027814600045cf803b042d006634f801f0146076405d80098012009c00c802f00571a5400a4019804e006400484ab00563c6c54a40278972002200cc00909724bba004c01f001203d47eb400981ea06bc051814f01664bbc09f804b01e2082426e8009004e00640af8cc51a763ac4018833125be0df44768e8f04ae) (ReplayFast.packedGroup 5 0x6400e80f30a6a02c4009816d0c5e120c14981e3203e08e419b401d800a001c0a0814f0d2a002434c808a803318fc32181ff0162103c7308f4b1da1001e0038677000a0dec35f8007000a0dec0a9801780ba0ce2003c00d000a005434b8006802b0014000813f0125003634a8004800f003403980a3001600540a6800701e602c42558f572061001e0068015029a00141bd80a302a6357c8ef800b0a26060c03d80010646176c94f8425067206e488b874d081a0e14411834509ca001c3768118802b003400580790002028c0088183002a07a40f58ae10041005600586450022060c002837b00e600040ad80f900260fe4009800b0002028c0b6801510ce0f7c0fb80c70b5e12ac05840158c1e2e5a009c00b01461994331903080231a64002400d800a0dec00080a3033223a40ab814f02f6083c6af8699000a0dec0d78695024623bc02c8e50800b0004051800d03320014025804902f6083c03b9199250a176c36e869f0d3a0784077842504a2004c0a7833b23ea050415c8fe301e64a7c008862103a62992009c00d000a012c8da4005801a46cc000800d22da028c000800d03f6057403685a90052027c02781e103be47d41cf81411fc6219c064804d217a1e5c7ea87011066001401180130152029a002c0a30009004e01480470b52013c26e800102ba041c915854d247e089c254811c801b00340258014801b0024036400b814600341f0800d0002002c07c885101463dac038803e8017003405183e1002e00340008179007e002405180710cce004c29a8019001601b42e486990d72293464f81110282007c322904a80170064000800d02f200fc00b80710cce004c29a82010f2200740668c9f1aee371419680431c76007c0998dbf01ae0984005401f8002414c8dc82e913560502005c00b0002199c186898906220b5c8e3401d801a028c01e4019800200340bc803f002e01c433380130a6a024419c833b0282475415988290195005e000800d1b2600fc00480a31ffe02947e6906f1f422bd40a1807909ba005c00c8141007a0194055824d0326390c7358e570016320468b825d228e1f5c06c85028033028c00683e0802f000400680a300c1003600080670019004e03a8834801b4244004801b005a1a6401f80010012028c7d08071019a00347a38062801b00040518fa1007e06f40508a25147202dc51a400981520004125800101460024006813f0972065434c803f1f42004c00e893700fa47b2009c001027e028c34c8fa1007e199c062400d80120004051803b001a48544bd8115002600fc83780748027002401d800d0002028c90a897b0a020e440d492df01e2)) (q (ReplayFast.packedGroup 4 0x348b68338800f000400280eb000e055400683fd0b9a0b5404a816f190602a425c827b04e20054101400781d6001c002800101460044338803b002605ec8cc868301da121c19d878517aa0c2a009c0052366004433b86bf0076000407580070146066402580a9097212fc2588bd9002600e401f4013840e0c7c2104011800e028c0008199000a004402580a9097212c40148bd91442004c0788203067641cc00ac1510c41004e01f806b0139004600380050002028c0bd820f1f4e28840e3816f15a6080c5e9813903de06740d0801b0c421a6405684ab112900360d980a3041e465402290b0800f45b400040058002001407c800702150016009800d002a00440028001036213cc52f870f048e050419687ac8027003400a80110026001c002800101460f7c0d884f3025a1c3c34c86068023004400b8141067100460028019000e004407080d48023004c00c801d0022060c00f8001000e028c82481f6803f007c00080070146004482481af03da034200fc1c50009007600391b48033001434c8ffb067206e400983390002001c1068019003a0c8429a895f0205007607980198026001419c8699030608341c2832302b1004e107800a800f00141bd800702820ce40008073000e05040fe800506f601e403d814f02a6051c34a80090016) (q (ReplayFast.packedGroup 3 0x34072800f0cca0c7433b80110026181c185837b0389004e0038009063a0014000816f02d6030444a8007000a19dc0088385022602b2008c32f0069003e00580050002001c001838f0722059c051922f2092181c3439077095e08fc22c8e72801b002c0028c83009e00040038003072200240b785e9001e0044235855f015a05647d9800c801f001c0028c83001200040b78a271eda02fc00780ad0dee0dda007c665000a28ac237800e8023002c003800519060024001800102de03cc0028c83009e001c004800101460ddc80a90f7025a12ac0de400d825e290a005c007001600940024007800a000400381e1071e) (ReplayFast.packedGroup 1 0x2d80050076001c002800b190600240ee8699000200140038003071e0e440058c830146)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28914 : (runProg 6 (evenMask 217) (s28914,get4 s28914 0) p28914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h90 h96 h104 h106 h111 h120 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28914 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z762,Z5021,Z762,Z762⟩,⟨Z1729,Z5837,Z1729,Z1729⟩,⟨(R u120 Z2704 120),(R Z7287 u111 111),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z175,(R (R Z4369 u32 32) u96 96),Z175,Z175⟩,⟨Z1018,(R (R Z5244 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u104 Z1962 104),Z6784,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z2926 57),(R Z7483 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z453,Z4690,Z453,Z453⟩,⟨Z1176,(R Z5550 u106 106),Z1176,Z1176⟩,⟨Z2263,Z6912,Z2263,Z2263⟩,Z3337⟩,⟨⟨Z654,(R Z4869 u78 78),Z654,Z654⟩,⟨Z1458,(R (R Z5646 u32 32) u96 96),Z1458,Z1458⟩,⟨Z2404,Z7080,Z2404,Z2404⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z5058,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1813,Z6713,Z1813,Z1813⟩,⟨(R u53 Z2736 53),Z7349,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z248,(R (R Z4441 u32 32) u96 96),Z248,Z248⟩,⟨Z1088,(R (R Z5434 u32 32) u96 96),Z1088,Z1088⟩,⟨Z2016,Z6813,Z2016,Z2016⟩,⟨(R u123 (R u121 Z3038 121) 123),Z7593,(R u123 (R u121 Z3038 121) 123),(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨Z531,(R Z4806 u78 78),Z531,Z531⟩,⟨(R u120 Z1221 120),(R (R Z5590 u32 32) u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2293,Z6955,Z2293,Z2293⟩,Z3385⟩,⟨⟨Z670,(R (R Z4908 u32 32) u96 96),Z670,Z670⟩,⟨Z1508,Z5685,Z1508,Z1508⟩,⟨Z2420,Z7141,Z2420,Z2420⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3886,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z942,(R (R Z5125 u32 32) u96 96),Z942,Z942⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6738,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7412,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z327,(R (R Z4468 u32 32) u96 96),Z327,Z327⟩,⟨Z1118,Z5478,Z1118,Z1118⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6839,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7700,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1346,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1346,Z1346⟩,⟨Z2348,Z7005,Z2348,Z2348⟩,Z3456⟩,⟨⟨Z714,Z4970,Z714,Z714⟩,⟨Z1570,Z5729,Z1570,Z1570⟩,⟨Z2493,Z7191,Z2493,Z2493⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4096,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u4 Z982 4),(R (R Z5209 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1911 117),(R Z6761 u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7448,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4550,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1151,(R (R Z5515 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2196,(R Z6878 u111 111),Z2196,Z2196⟩,⟨(R u64 Z3220 64),Z7772,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z603,(R Z4848 u78 78),Z603,Z603⟩,⟨Z1394,(R (R Z5626 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2364,Z7057,Z2364,Z2364⟩,Z3527⟩,⟨⟨Z734,(R Z4992 u106 106),Z734,Z734⟩,⟨(R Z1602 u96 96),(R Z5782 u106 106),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2634 u59 59),Z7244,(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3808,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z793,Z5026,Z793,Z793⟩,⟨Z1761,Z6009,Z1761,Z1761⟩,⟨Z2716,Z7295,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4421 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1038 53),Z5266,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 Z1966 104),Z6789,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2947 57),Z7497,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z469 90),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1180,Z5564,Z1180,Z1180⟩,⟨Z2267,Z6917,Z2267,Z2267⟩,Z3352⟩,⟨⟨Z658,(R Z4876 u78 78),Z658,Z658⟩,⟨Z1472,Z5656,Z1472,Z1472⟩,⟨Z2408,Z7098,Z2408,Z2408⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z887,(R (R Z5102 u32 32) u96 96),Z887,Z887⟩,⟨Z1817,Z6719,Z1817,Z1817⟩,⟨(R u117 Z2744 117),Z7366,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z270,(R (R Z4445 u32 32) u96 96),Z270,Z270⟩,⟨Z1101,(R (R Z5438 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u104 Z2058 104),Z6818,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u123 Z3050 123),(R Z7602 u111 111),(R u123 Z3050 123),(R u123 Z3050 123)⟩⟩,⟨⟨Z541,(R Z4811 u78 78),Z541,Z541⟩,⟨(R u57 Z1253 57),(R (R Z5595 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2308,Z6972,Z2308,Z2308⟩,Z3417⟩,⟨⟨Z676,(R (R Z4924 u32 32) u96 96),Z676,Z676⟩,⟨(R u90 Z1531 90),Z5705,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2454,Z7154,Z2454,Z2454⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z956,(R Z5148 u106 106),Z956,Z956⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6743,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2785 117),(R Z7420 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z332,Z4486,Z332,Z332⟩,⟨Z1122,Z5486,Z1122,Z1122⟩,⟨(R u57 Z2095 57),Z6848,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3158,(R Z7727 u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1358,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1358,Z1358⟩,⟨Z2352,(R Z7031 u111 111),Z2352,Z2352⟩,Z3470⟩,⟨⟨Z718,(R (R Z4979 u32 32) u96 96),Z718,Z718⟩,⟨(R Z1576 u32 32),Z5737,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7197,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4120,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z989 4),Z5221,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1919,Z6767,Z1919,Z1919⟩,⟨(R u117 Z2846 117),Z7454,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4586 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1158,(R (R Z5520 u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z2212 u59 59),Z6886,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7787,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z638,(R Z4852 u78 78),Z638,Z638⟩,⟨(R Z1418 u26 26),(R (R Z5631 u32 32) u96 96),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2368,Z7064,Z2368,Z2368⟩,Z3534⟩,⟨⟨Z742,Z5003,Z742,Z742⟩,⟨(R u1 Z1663 1),Z5789,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u123 Z2647 123),Z7252,(R u123 Z2647 123),(R u123 Z2647 123)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z808 u78 78) u96 96),Z5033,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1765,(R Z6337 u111 111),Z1765,Z1765⟩,⟨(R u53 Z2724 53),Z7302,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4428 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1059 117),(R (R Z5418 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1995,Z6797,Z1995,Z1995⟩,⟨(R u57 Z2952 57),Z7535,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z514,(R Z4750 u78 78),Z514,Z514⟩,⟨(R Z1205 u56 56),Z5574,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2275,Z6934,Z2275,Z2275⟩,Z3359⟩,⟨⟨Z662,(R Z4888 u78 78),Z662,Z662⟩,⟨Z1481,(R Z5665 u106 106),Z1481,Z1481⟩,⟨Z2412,Z7119,Z2412,Z2412⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3878,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u90 Z899 90),(R (R Z5116 u32 32) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u4 Z1828 4),Z6727,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2753,Z7388,Z2753,Z2753⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4457 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1105,Z5453,Z1105,Z1105⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6824,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u64 Z3071 64),Z7648,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z546,(R Z4815 u78 78),Z546,Z546⟩,⟨(R u90 Z1328 90),(R (R Z5599 u32 32) u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2320,(R Z6979 u111 111),Z2320,Z2320⟩,Z3424⟩,⟨⟨Z706,Z4936,Z706,Z706⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5715 u106 106),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u64 Z2460 64),(R Z7167 u111 111),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3679⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4070 u32 32) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z967,Z5157,Z967,Z967⟩,⟨(R u53 Z1879 53),Z6748,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2789 117),Z7429,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4518,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1126,Z5502,Z1126,Z1126⟩,⟨Z2154,Z6854,Z2154,Z2154⟩,⟨Z3183,Z7744,Z3183,Z3183⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1373,(R (R Z5617 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2356,Z7042,Z2356,Z2356⟩,Z3489⟩,⟨⟨Z722,(R (R Z4983 u32 32) u96 96),Z722,Z722⟩,⟨Z1593,(R Z5760 u106 106),Z1593,Z1593⟩,⟨Z2581,(R Z7212 u111 111),Z2581,Z2581⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4154,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1004 68),Z5234,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1948 u40 40),Z6774,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z7459,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4598,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1164,Z5531,Z1164,Z1164⟩,⟨(R u123 Z2225 123),Z6897,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u64 Z3276 64),Z7810,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z644,(R Z4858 u78 78),Z644,Z644⟩,⟨(R u90 Z1423 90),(R (R Z5636 u32 32) u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2388,Z7070,Z2388,Z2388⟩,Z3545⟩,⟨⟨(R Z753 u111 111),Z5010,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R Z1706 u105 105) u113 113),Z5800,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2666,Z7261,Z2666,Z2666⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),Z5048,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1792,(R Z6589 u111 111),Z1792,Z1792⟩,⟨(R u53 Z2729 53),Z7316,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4434 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1067 117),Z5430,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2004 104),Z6807,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u123 (R u121 Z3028 121) 123),(R Z7575 u111 111),(R u123 (R u121 Z3028 121) 123),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨Z519,(R (R (R Z4800 u32 32) u78 78) u96 96),Z519,Z519⟩,⟨Z1211,Z5586,Z1211,Z1211⟩,⟨(R Z2289 u106 106),Z6941,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3376⟩,⟨⟨Z666,(R Z4897 u78 78),Z666,Z666⟩,⟨(R Z1497 u125 125),Z5672,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2416,Z7133,Z2416,Z2416⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3882,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z913,(R (R Z5120 u32 32) u96 96),Z913,Z913⟩,⟨(R u68 Z1848 68),Z6733,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2761 53),Z7398,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z302,(R (R Z4461 u32 32) u96 96),Z302,Z302⟩,⟨Z1113,(R Z5464 u106 106),Z1113,Z1113⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6834,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u123 Z3087 123),(R Z7679 u111 111),(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4823 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R Z5603 u32 32) u96 96),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),(R Z6989 u111 111),(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,Z3430⟩,⟨⟨Z710,Z4959,Z710,Z710⟩,⟨Z1566,Z5722,Z1566,Z1566⟩,⟨Z2467,Z7181,Z2467,Z2467⟩,Z3686⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4086,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z973 4),Z5171,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),Z6755,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2820 53),Z7439,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4530,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1134,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1134,Z1134⟩,⟨Z2161,(R Z6866 u111 111),Z2161,Z2161⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z7760 u111 111),(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4841 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u123 Z1385 123),(R (R Z5622 u32 32) u96 96),(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨Z2360,(R Z7050 u111 111),Z2360,Z2360⟩,Z3498⟩,⟨⟨Z730,(R (R Z4988 u32 32) u96 96),Z730,Z730⟩,⟨Z1598,(R Z5772 u106 106),Z1598,Z1598⟩,⟨(R (R Z2607 u113 113) u122 122),Z7234,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4202 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1012 68),(R (R Z5238 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 Z1952 104),Z6780,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z7471 u111 111),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4622,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1169,Z5541,Z1169,Z1169⟩,⟨Z2243,Z6905,Z2243,Z2243⟩,⟨Z3325,(R Z7827 u111 111),Z3325,Z3325⟩⟩,⟨⟨(R Z648 u78 78),(R (R Z4865 u78 78) u106 106),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u90 Z1435 90),(R (R Z5641 u32 32) u96 96),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R (R Z2399 u78 78) u106 106),Z7075,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3550⟩,⟨⟨(R Z757 u111 111),(R Z5015 u106 106),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1720,Z5816,Z1720,Z1720⟩,⟨(R u120 Z2697 120),Z7274,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z781 u32 32),Z5022,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1735,Z5852,Z1735,Z1735⟩,⟨(R u120 Z2705 120),Z7288,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4370 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1023,(R (R Z5245 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u104 Z1963 104),Z6785,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2927 57),(R Z7486 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4706,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1177,Z5558,Z1177,Z1177⟩,⟨Z2264,Z6913,Z2264,Z2264⟩,Z3339⟩,⟨⟨Z655,(R Z4873 u78 78),Z655,Z655⟩,⟨Z1469,(R (R Z5650 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2405,Z7086,Z2405,Z2405⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z5060 u32 32) u96 96),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1814,Z6714,Z1814,Z1814⟩,⟨(R u117 Z2737 117),Z7353,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z249,(R (R Z4442 u32 32) u96 96),Z249,Z249⟩,⟨Z1090,(R (R Z5435 u32 32) u96 96),Z1090,Z1090⟩,⟨Z2022,Z6814,Z2022,Z2022⟩,⟨(R u123 (R u121 Z3039 121) 123),Z7597,(R u123 (R u121 Z3039 121) 123),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨Z532,(R Z4807 u78 78),Z532,Z532⟩,⟨(R u120 Z1224 120),(R (R Z5591 u32 32) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2294 u106 106),Z6964,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3386⟩,⟨⟨Z671,(R Z4911 u106 106),Z671,Z671⟩,⟨Z1509,Z5686,Z1509,Z1509⟩,⟨Z2421,(R Z7142 u111 111),Z2421,Z2421⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3892,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z944,(R (R Z5126 u32 32) u96 96),Z944,Z944⟩,⟨(R u68 Z1859 68),Z6739,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7414,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z328,Z4470,Z328,Z328⟩,⟨Z1119,Z5479,Z1119,Z1119⟩,⟨(R u104 Z2078 104),Z6840,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7701,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1347,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1347,Z1347⟩,⟨Z2349,(R Z7006 u111 111),Z2349,Z2349⟩,Z3458⟩,⟨⟨Z715,Z4972,Z715,Z715⟩,⟨Z1571,Z5730,Z1571,Z1571⟩,⟨(R u104 Z2495 104),Z7192,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4104,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z984 4),(R Z5212 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),Z6762,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7449,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4554 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1155,(R (R Z5516 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2198,Z6879,Z2198,Z2198⟩,⟨(R u64 Z3221 64),(R Z7773 u111 111),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z609,(R (R Z4849 u78 78) u106 106),Z609,Z609⟩,⟨Z1403,(R (R Z5627 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2365,Z7058,Z2365,Z2365⟩,Z3530⟩,⟨⟨Z736,Z4993,Z736,Z736⟩,⟨(R Z1603 u96 96),(R Z5786 u106 106),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2635 u59 59),(R Z7245 u111 111),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z5027,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1762 u106 106),Z6213,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2721 53),Z7296,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4422 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1053 117),Z5282,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1975,(R Z6790 u111 111),Z1975,Z1975⟩,⟨(R u57 Z2948 57),Z7508,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4741 u78 78) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1181,Z5565,Z1181,Z1181⟩,⟨Z2268,Z6923,Z2268,Z2268⟩,Z3353⟩,⟨⟨Z659,(R Z4881 u78 78),Z659,Z659⟩,⟨Z1473,Z5662,Z1473,Z1473⟩,⟨Z2409,Z7103,Z2409,Z2409⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z888 u26 26),Z5112,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1818,Z6721,Z1818,Z1818⟩,⟨(R u117 Z2745 117),(R Z7367 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4446 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1102,(R (R Z5440 u32 32) u96 96),Z1102,Z1102⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6819,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3052,(R Z7624 u111 111),Z3052,Z3052⟩⟩,⟨⟨Z543,(R Z4812 u78 78),Z543,Z543⟩,⟨(R u57 Z1254 57),(R (R Z5596 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2316,Z6973,Z2316,Z2316⟩,Z3418⟩,⟨⟨Z677,(R Z4927 u106 106),Z677,Z677⟩,⟨(R u90 Z1533 90),(R Z5708 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2455,(R Z7155 u111 111),Z2455,Z2455⟩,Z3674⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z961,(R Z5154 u106 106),Z961,Z961⟩,⟨(R u68 Z1864 68),Z6744,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2786 117),Z7421,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z333,Z4504,Z333,Z333⟩,⟨Z1123,Z5487,Z1123,Z1123⟩,⟨Z2147,Z6851,Z2147,Z2147⟩,⟨(R u64 Z3171 64),(R Z7730 u111 111),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1363 u59 59),(R (R (R Z5614 u32 32) u96 96) u106 106),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2353,(R Z7034 u111 111),Z2353,Z2353⟩,Z3471⟩,⟨⟨Z719,(R (R Z4980 u32 32) u96 96),Z719,Z719⟩,⟨Z1590,Z5744,Z1590,Z1590⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7198,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4137 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z990 4),(R (R Z5222 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1924,Z6768,Z1924,Z1924⟩,⟨(R u117 Z2847 117),Z7456,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z4590,(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1160,Z5521,Z1160,Z1160⟩,⟨(R Z2215 u59 59),Z6888,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u64 Z3265 64),(R Z7788 u111 111),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z639,(R Z4853 u78 78),Z639,Z639⟩,⟨(R Z1419 u32 32),(R (R Z5632 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2376,(R Z7065 u111 111),Z2376,Z2376⟩,Z3538⟩,⟨⟨Z743,Z5004,Z743,Z743⟩,⟨(R u65 Z1689 65),Z5793,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z7253,Z2649,Z2649⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z809 u96 96),Z5034,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1782,(R Z6557 u111 111),Z1782,Z1782⟩,⟨(R u53 Z2725 53),Z7303,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1062 117),(R Z5421 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1998 u40 40),Z6802,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z2954 57),(R Z7561 u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z515,(R (R (R Z4755 u32 32) u78 78) u96 96),Z515,Z515⟩,⟨(R (R Z1207 u32 32) u56 56),Z5576,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2278,Z6935,Z2278,Z2278⟩,Z3372⟩,⟨⟨Z663,(R Z4889 u78 78),Z663,Z663⟩,⟨Z1487,(R Z5669 u106 106),Z1487,Z1487⟩,⟨Z2413,Z7123,Z2413,Z2413⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3879,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u90 Z901 90),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u4 Z1833 4),(R Z6728 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),(R Z7389 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4458 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1107,(R Z5454 u106 106),Z1107,Z1107⟩,⟨(R u104 Z2065 104),Z6825,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3072,Z7655,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4816 u78 78) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u90 Z1331 90),(R (R Z5600 u32 32) u96 96),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2321,Z6983,Z2321,Z2321⟩,Z3425⟩,⟨⟨Z707,Z4952,Z707,Z707⟩,⟨Z1553,(R Z5716 u106 106),Z1553,Z1553⟩,⟨Z2461,Z7173,Z2461,Z2461⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4072 u32 32) u96 96),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z968,Z5158,Z968,Z968⟩,⟨(R u53 Z1885 53),Z6749,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2817 53),Z7430,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4520,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1127,Z5508,Z1127,Z1127⟩,⟨Z2156,Z6856,Z2156,Z2156⟩,⟨Z3204,Z7749,Z3204,Z3204⟩⟩,⟨⟨(R u68 Z587 68),(R Z4838 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u123 Z1374 123),(R (R Z5618 u32 32) u96 96),(R u123 Z1374 123),(R u123 Z1374 123)⟩,⟨Z2357,Z7044,Z2357,Z2357⟩,Z3491⟩,⟨⟨Z723,(R (R Z4984 u32 32) u96 96),Z723,Z723⟩,⟨Z1594,(R Z5761 u106 106),Z1594,Z1594⟩,⟨Z2582,Z7217,Z2582,Z2582⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4167,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1006 68),(R (R Z5235 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1949,Z6775,Z1949,Z1949⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7461,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4602,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1165,(R Z5532 u106 106),Z1165,Z1165⟩,⟨(R u123 Z2235 123),(R Z6898 u111 111),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),(R Z7812 u111 111),(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨Z645,(R (R Z4859 u78 78) u106 106),Z645,Z645⟩,⟨(R u90 Z1424 90),(R (R Z5637 u32 32) u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2396 u78 78) u106 106),Z7071,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3546⟩,⟨⟨(R Z754 u111 111),Z5011,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1712,Z5801,Z1712,Z1712⟩,⟨Z2668,(R Z7262 u111 111),Z2668,Z2668⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z819 1),Z5054,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1802,Z6673,Z1802,Z1802⟩,⟨(R u53 Z2731 53),Z7328,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z225,(R (R Z4436 u32 32) u96 96),Z225,Z225⟩,⟨(R u117 Z1069 117),(R (R Z5431 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u104 Z2007 104),Z6808,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u123 (R u121 Z3029 121) 123),Z7578,(R u123 (R u121 Z3029 121) 123),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨Z520,(R Z4801 u78 78),Z520,Z520⟩,⟨(R u120 Z1212 120),(R (R Z5587 u32 32) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2290 u106 106),Z6942,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3378⟩,⟨⟨Z667,(R Z4901 u78 78),Z667,Z667⟩,⟨(R (R Z1498 u89 89) u125 125),Z5673,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2417,(R Z7134 u111 111),Z2417,Z2417⟩,Z3611⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3883,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z917,(R (R Z5121 u32 32) u96 96),Z917,Z917⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6735,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2762 53),Z7402,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z303,(R (R Z4462 u32 32) u96 96),Z303,Z303⟩,⟨Z1114,(R Z5466 u106 106),Z1114,Z1114⟩,⟨(R u104 Z2071 104),Z6835,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u123 Z3088 123),(R Z7682 u111 111),(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4825 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z5605 u32 32) u96 96),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6997,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3451⟩,⟨⟨Z711,Z4963,Z711,Z711⟩,⟨Z1567,Z5723,Z1567,Z1567⟩,⟨(R u64 Z2470 64),Z7184,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4088,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z976 4),Z5177,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1905 117),Z6757,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2821 53),Z7440,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4534,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1135,(R (R Z5512 u32 32) u96 96),Z1135,Z1135⟩,⟨Z2162,Z6874,Z2162,Z2162⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7763 u111 111),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z595,(R Z4844 u78 78),Z595,Z595⟩,⟨(R u123 Z1386 123),(R (R Z5623 u32 32) u96 96),(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨Z2361,Z7053,Z2361,Z2361⟩,Z3501⟩,⟨⟨Z731,(R (R Z4989 u32 32) u96 96),Z731,Z731⟩,⟨Z1599,(R Z5773 u106 106),Z1599,Z1599⟩,⟨(R (R Z2608 u113 113) u122 122),(R Z7235 u111 111),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4228,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1013 68),(R (R Z5239 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 Z1954 104),Z6781,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z2916 57),Z7472,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4624,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1172,(R Z5542 u106 106),Z1172,Z1172⟩,⟨Z2245,Z6906,Z2245,Z2245⟩,⟨Z3331,(R Z7843 u111 111),Z3331,Z3331⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z4866 u78 78) u106 106),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u90 Z1436 90),(R (R Z5642 u32 32) u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2400 u78 78) u106 106),Z7077,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3574⟩,⟨⟨Z758,(R Z5018 u106 106),Z758,Z758⟩,⟨Z1723,Z5821,Z1723,Z1723⟩,⟨(R u120 Z2698 120),(R Z7275 u111 111),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z783 u32 32),Z5023,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1744,Z5860,Z1744,Z1744⟩,⟨(R u120 Z2709 120),(R Z7290 u111 111),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u1 Z180 1),Z4386,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1027 53),(R (R Z5246 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 Z1964 104),Z6786,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u57 Z2928 57),Z7492,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z462,(R Z4736 u78 78),Z462,Z462⟩,⟨Z1178,Z5559,Z1178,Z1178⟩,⟨Z2265,(R Z6914 u111 111),Z2265,Z2265⟩,Z3341⟩,⟨⟨Z656,(R Z4874 u78 78),Z656,Z656⟩,⟨Z1470,(R (R Z5651 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2406,Z7095,Z2406,Z2406⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R (R Z5089 u32 32) u96 96),Z864,Z864⟩,⟨Z1815,Z6716,Z1815,Z1815⟩,⟨(R u117 Z2740 117),Z7358,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z250,(R (R Z4443 u32 32) u96 96),Z250,Z250⟩,⟨Z1097,(R (R Z5436 u32 32) u96 96),Z1097,Z1097⟩,⟨(R Z2029 u111 111),(R Z6815 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u123 (R u121 Z3040 121) 123),Z7600,(R u123 (R u121 Z3040 121) 123),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨Z538,(R Z4808 u78 78),Z538,Z538⟩,⟨(R Z1229 u96 96),(R (R Z5592 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2295,Z6967,Z2295,Z2295⟩,Z3413⟩,⟨⟨Z672,Z4922,Z672,Z672⟩,⟨Z1510,Z5691,Z1510,Z1510⟩,⟨Z2423,Z7143,Z2423,Z2423⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3922 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z948,(R Z5128 u106 106),Z948,Z948⟩,⟨(R u68 Z1860 68),Z6740,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7418,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z329,(R Z4476 u106 106),Z329,Z329⟩,⟨Z1120,Z5480,Z1120,Z1120⟩,⟨(R u57 Z2086 57),Z6844,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7702 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1349,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1349,Z1349⟩,⟨Z2350,(R Z7019 u111 111),Z2350,Z2350⟩,Z3467⟩,⟨⟨Z716,Z4976,Z716,Z716⟩,⟨Z1572,Z5731,Z1572,Z1572⟩,⟨(R u104 Z2498 104),Z7193,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4112,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z986 4),Z5213,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),Z6764,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7450 u111 111),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4562 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1156,(R (R Z5518 u32 32) u96 96),Z1156,Z1156⟩,⟨Z2207,(R Z6881 u111 111),Z2207,Z2207⟩,⟨(R Z3237 u59 59),Z7778,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z615,(R Z4850 u78 78),Z615,Z615⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z5629 u32 32) u96 96),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2366,Z7059,Z2366,Z2366⟩,Z3531⟩,⟨⟨Z737,Z4999,Z737,Z737⟩,⟨(R Z1604 u96 96),(R Z5787 u106 106),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2637 u59 59),Z7248,(R Z2637 u59 59),(R Z2637 u59 59)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z806 u78 78),Z5028,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1763 u106 106),Z6273,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2722 53),Z7297,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4425 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1056 117),Z5290,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,Z6791,Z1977,Z1977⟩,⟨(R u57 Z2949 57),Z7518,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z493,(R Z4748 u78 78),Z493,Z493⟩,⟨Z1182,Z5570,Z1182,Z1182⟩,⟨Z2273,Z6928,Z2273,Z2273⟩,Z3355⟩,⟨⟨Z660,(R Z4882 u78 78),Z660,Z660⟩,⟨Z1475,(R Z5663 u106 106),Z1475,Z1475⟩,⟨Z2410,Z7109,Z2410,Z2410⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z890 u26 26),Z5114,(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u4 Z1822 4),Z6722,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),Z7373,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4450 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1103,(R (R Z5441 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u104 Z2060 104),Z6820,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u64 Z3069 64),(R Z7627 u111 111),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z544,(R (R (R Z4813 u32 32) u78 78) u96 96),Z544,Z544⟩,⟨(R u90 Z1325 90),(R (R Z5597 u32 32) u96 96),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2318,Z6977,Z2318,Z2318⟩,Z3420⟩,⟨⟨Z678,Z4928,Z678,Z678⟩,⟨Z1535,(R Z5709 u106 106),Z1535,Z1535⟩,⟨(R u64 Z2457 64),Z7163,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4046 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z964,(R Z5155 u106 106),Z964,Z964⟩,⟨Z1871,(R Z6745 u111 111),Z1871,Z1871⟩,⟨(R u117 Z2787 117),Z7423,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z334,Z4510,Z334,Z334⟩,⟨Z1124,Z5492,Z1124,Z1124⟩,⟨Z2149,Z6852,Z2149,Z2149⟩,⟨(R u64 Z3173 64),Z7737,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1367 u59 59),(R (R (R Z5615 u32 32) u96 96) u106 106),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2354,Z7038,Z2354,Z2354⟩,Z3472⟩,⟨⟨Z720,(R (R (R Z4981 u32 32) u96 96) u106 106),Z720,Z720⟩,⟨Z1591,Z5750,Z1591,Z1591⟩,⟨Z2560,(R Z7199 u111 111),Z2560,Z2560⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4138 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z999 68),(R Z5225 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1945 u40 40),Z6769,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u117 Z2848 117),Z7457,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z4594,(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1161,(R Z5522 u106 106),Z1161,Z1161⟩,⟨(R u123 Z2223 123),Z6889,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u64 Z3267 64),(R Z7791 u111 111),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z640,(R Z4856 u78 78),Z640,Z640⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z5633 u32 32) u96 96),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2377,Z7066,Z2377,Z2377⟩,Z3540⟩,⟨⟨Z745,Z5005,Z745,Z745⟩,⟨(R u65 Z1692 65),Z5794,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z7254 u111 111),Z2658,Z2658⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z810 u78 78) u96 96),Z5035,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1787,Z6581,Z1787,Z1787⟩,⟨(R u53 Z2726 53),(R Z7304 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1064 117),Z5424,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2001 u40 40),Z6804,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u123 (R u121 Z3026 121) 123),Z7570,(R u123 (R u121 Z3026 121) 123),(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨Z517,(R Z4767 u78 78),Z517,Z517⟩,⟨(R (R Z1208 u32 32) u56 56),Z5584,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2285,Z6936,Z2285,Z2285⟩,Z3373⟩,⟨⟨Z664,(R Z4893 u78 78),Z664,Z664⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z5670 u106 106),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2414,Z7124,Z2414,Z2414⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3880,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u90 Z905 90),(R (R Z5118 u32 32) u96 96),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u4 Z1834 4),Z6731,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2759 53),(R Z7392 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,(R (R Z4459 u32 32) u96 96),Z281,Z281⟩,⟨Z1108,Z5461,Z1108,Z1108⟩,⟨(R u120 (R u104 Z2066 104) 120),(R Z6826 u111 111),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R Z3076 u59 59),Z7656,(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4817 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u90 (R Z1335 u89 89) 90),(R (R Z5601 u32 32) u96 96),(R u90 (R Z1335 u89 89) 90),(R u90 (R Z1335 u89 89) 90)⟩,⟨Z2330,Z6987,Z2330,Z2330⟩,Z3427⟩,⟨⟨Z708,(R (R Z4953 u32 32) u96 96),Z708,Z708⟩,⟨Z1564,Z5717,Z1564,Z1564⟩,⟨(R u64 Z2464 64),Z7178,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4078,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z969,Z5162,Z969,Z969⟩,⟨(R u53 Z1891 53),Z6752,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2818 53),(R Z7431 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z345 4),Z4526,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1128,(R (R Z5509 u32 32) u96 96),Z1128,Z1128⟩,⟨Z2157,Z6859,Z2157,Z2157⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z7751 u111 111),(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4839 u78 78) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u123 Z1376 123),(R (R Z5619 u32 32) u96 96),(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨Z2358,Z7046,Z2358,Z2358⟩,Z3493⟩,⟨⟨Z724,(R (R Z4985 u32 32) u96 96),Z724,Z724⟩,⟨Z1595,(R Z5766 u106 106),Z1595,Z1595⟩,⟨Z2585,Z7223,Z2585,Z2585⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4186,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1008 68),(R (R Z5236 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1950 u40 40),(R Z6776 u111 111),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z7466,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4610,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1166,Z5536,Z1166,Z1166⟩,⟨(R (R Z2237 u105 105) u111 111),Z6901,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨Z3317,Z7813,Z3317,Z3317⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4860 u78 78) u106 106),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1429,(R (R Z5638 u32 32) u96 96),Z1429,Z1429⟩,⟨(R (R Z2397 u78 78) u106 106),Z7072,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3547⟩,⟨⟨(R Z755 u111 111),(R Z5012 u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1713,Z5808,Z1713,Z1713⟩,⟨(R u120 Z2693 120),Z7268,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z840 65),Z5055,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1803,(R Z6677 u111 111),Z1803,Z1803⟩,⟨(R u53 Z2732 53),Z7334,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z228,(R (R Z4437 u32 32) u96 96),Z228,Z228⟩,⟨Z1070,(R (R Z5432 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u104 Z2010 104),Z6809,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u123 (R u121 Z3036 121) 123),Z7584,(R u123 (R u121 Z3036 121) 123),(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨Z525,(R Z4802 u78 78),Z525,Z525⟩,⟨(R u120 Z1215 120),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2291 u106 106),(R Z6943 u111 111),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3382⟩,⟨⟨Z668,(R Z4902 u78 78),Z668,Z668⟩,⟨(R (R Z1499 u89 89) u125 125),Z5677,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2418,Z7137,Z2418,Z2418⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3884,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z935,(R (R Z5122 u32 32) u96 96),Z935,Z935⟩,⟨(R u68 Z1853 68),Z6736,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2763 53),Z7407,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z304,(R (R Z4464 u32 32) u96 96),Z304,Z304⟩,⟨Z1116,(R Z5471 u106 106),Z1116,Z1116⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z6836 u111 111),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3098,Z7688,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R Z5606 u32 32) u96 96),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z6998 u111 111),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3454⟩,⟨⟨Z712,Z4965,Z712,Z712⟩,⟨Z1568,Z5724,Z1568,Z1568⟩,⟨(R u64 Z2473 64),(R Z7185 u111 111),(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3708⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4092,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z978 4),Z5190,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),Z6759,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2822 53),(R Z7441 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4542,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1137,(R (R Z5513 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2189,(R Z6875 u111 111),Z2189,Z2189⟩,⟨(R (R Z3209 u122 122) u125 125),Z7769,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨Z599,(R Z4846 u78 78),Z599,Z599⟩,⟨(R u123 Z1387 123),(R (R Z5624 u32 32) u96 96),(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z2362,Z7055,Z2362,Z2362⟩,Z3503⟩,⟨⟨Z732,(R (R Z4990 u32 32) u96 96),Z732,Z732⟩,⟨(R Z1600 u96 96),(R Z5777 u106 106),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2611 u113 113) u122 122),Z7238,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4318 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1015 68),(R (R Z5240 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1957,Z6782,Z1957,Z1957⟩,⟨(R u57 Z2917 57),Z7479,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4646,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1174,(R Z5544 u106 106),Z1174,Z1174⟩,⟨Z2248,Z6907,Z2248,Z2248⟩,⟨Z3333,(R Z7846 u111 111),Z3333,Z3333⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4867 u78 78) u106 106),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1445 u96 96),(R (R Z5644 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2402,Z7078,Z2402,Z2402⟩,Z3575⟩,⟨⟨Z759,(R Z5019 u106 106),Z759,Z759⟩,⟨Z1724,Z5822,Z1724,Z1724⟩,⟨(R u120 Z2699 120),Z7283,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z791,Z5024,Z791,Z791⟩,⟨(R Z1760 u106 106),Z5872,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u120 Z2710 120),Z7294,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u1 Z186 1),Z4412,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1032 53),Z5265,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 Z1965 104),Z6788,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R u57 Z2929 57) u59 59),Z7493,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4737 u78 78),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1179,Z5563,Z1179,Z1179⟩,⟨Z2266,Z6915,Z2266,Z2266⟩,Z3351⟩,⟨⟨Z657,(R Z4875 u78 78),Z657,Z657⟩,⟨Z1471,(R (R Z5652 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2407,Z7096,Z2407,Z2407⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z885 u26 26),Z5101,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1816,Z6718,Z1816,Z1816⟩,⟨(R u117 Z2741 117),(R Z7359 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z251,(R (R Z4444 u32 32) u96 96),Z251,Z251⟩,⟨Z1100,(R (R Z5437 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u104 Z2057 104),Z6816,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u123 (R u121 Z3041 121) 123),Z7601,(R u123 (R u121 Z3041 121) 123),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨Z540,(R Z4810 u78 78),Z540,Z540⟩,⟨(R u57 Z1248 57),(R (R Z5593 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2299,(R Z6968 u111 111),Z2299,Z2299⟩,Z3415⟩,⟨⟨Z675,Z4923,Z675,Z675⟩,⟨Z1520,Z5692,Z1520,Z1520⟩,⟨Z2424,Z7148,Z2424,Z2424⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z954,Z5147,Z954,Z954⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6741,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2784 117),Z7419,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z330,Z4478,Z330,Z330⟩,⟨Z1121,Z5481,Z1121,Z1121⟩,⟨(R u57 Z2089 57),(R Z6845 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7724 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1355,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1355,Z1355⟩,⟨Z2351,(R Z7028 u111 111),Z2351,Z2351⟩,Z3469⟩,⟨⟨Z717,Z4978,Z717,Z717⟩,⟨Z1573,Z5736,Z1573,Z1573⟩,⟨(R (R Z2503 u111 111) u128 128),Z7195,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4118,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z987 4),Z5219,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1917 117),Z6766,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2845 117),Z7453,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z4580 u106 106),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1157,(R (R Z5519 u32 32) u96 96),Z1157,Z1157⟩,⟨(R Z2210 u59 59),Z6884,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u123 Z3255 123),(R Z7779 u111 111),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩,⟨⟨Z637,(R Z4851 u78 78),Z637,Z637⟩,⟨(R (R Z1417 u26 26) u32 32),(R (R Z5630 u32 32) u96 96),(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨Z2367,Z7063,Z2367,Z2367⟩,Z3533⟩,⟨⟨Z739,(R Z5002 u106 106),Z739,Z739⟩,⟨Z1659,(R Z5788 u106 106),Z1659,Z1659⟩,⟨(R Z2639 u59 59),Z7250,(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z807 u78 78) u96 96),Z5029,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R Z1764 u106 106),Z6329,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2723 53),Z7298,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4426 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1058 117),Z5311,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1990,Z6795,Z1990,Z1990⟩,⟨(R u57 Z2951 57),Z7527,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z512,(R Z4749 u78 78),Z512,Z512⟩,⟨(R Z1203 u32 32),Z5571,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2274,(R Z6929 u111 111),Z2274,Z2274⟩,Z3357⟩,⟨⟨Z661,(R Z4887 u78 78),Z661,Z661⟩,⟨Z1476,(R Z5664 u106 106),Z1476,Z1476⟩,⟨Z2411,Z7114,Z2411,Z2411⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z895 90),(R (R Z5115 u32 32) u96 96),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u4 Z1827 4),Z6726,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7379,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨Z277,(R (R Z4452 u32 32) u96 96),Z277,Z277⟩,⟨Z1104,(R (R Z5442 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6821,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u64 Z3070 64),Z7639,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z545,(R Z4814 u78 78),Z545,Z545⟩,⟨(R u90 Z1326 90),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2319,Z6978,Z2319,Z2319⟩,Z3422⟩,⟨⟨Z705,Z4934,Z705,Z705⟩,⟨(R u90 Z1544 90),(R Z5712 u106 106),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2458,(R Z7164 u111 111),Z2458,Z2458⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4069 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z966,(R Z5156 u106 106),Z966,Z966⟩,⟨(R u53 Z1874 53),Z6746,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2788 117),Z7425,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4514 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1125,Z5493,Z1125,Z1125⟩,⟨Z2151,(R Z6853 u111 111),Z2151,Z2151⟩,⟨(R u64 Z3174 64),(R Z7738 u111 111),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1372,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1372,Z1372⟩,⟨Z2355,Z7040,Z2355,Z2355⟩,Z3488⟩,⟨⟨Z721,(R (R Z4982 u32 32) u96 96),Z721,Z721⟩,⟨Z1592,Z5752,Z1592,Z1592⟩,⟨Z2576,Z7200,Z2576,Z2576⟩,Z3724⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4140 u32 32) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1002 68),Z5232,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1946 u40 40),Z6770,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u120 (R u104 Z2891 104) 120),(R Z7458 u111 111),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z387,Z4596,Z387,Z387⟩,⟨Z1163,Z5529,Z1163,Z1163⟩,⟨Z2224,Z6892,Z2224,Z2224⟩,⟨(R u64 Z3270 64),(R Z7800 u111 111),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z641,(R Z4857 u78 78),Z641,Z641⟩,⟨(R u90 Z1422 90),(R (R Z5635 u32 32) u96 96),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2382,Z7069,Z2382,Z2382⟩,Z3543⟩,⟨⟨Z748,Z5009,Z748,Z748⟩,⟨(R u65 Z1698 65),Z5795,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u123 Z2659 123),Z7260,(R u123 Z2659 123),(R u123 Z2659 123)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z5041,Z811,Z811⟩,⟨Z1791,Z6585,Z1791,Z1791⟩,⟨(R u53 Z2728 53),Z7305,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1065 117),Z5428,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2003,Z6806,Z2003,Z2003⟩,⟨(R u123 (R u121 Z3027 121) 123),Z7574,(R u123 (R u121 Z3027 121) 123),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨Z518,(R (R (R Z4771 u32 32) u78 78) u96 96),Z518,Z518⟩,⟨Z1209,Z5585,Z1209,Z1209⟩,⟨Z2287,Z6937,Z2287,Z2287⟩,Z3375⟩,⟨⟨Z665,(R Z4895 u78 78),Z665,Z665⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z5671 u106 106),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2415,Z7128,Z2415,Z2415⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3881,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u90 Z908 90),(R (R Z5119 u32 32) u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u4 Z1838 4),Z6732,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2760 53),Z7393,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z301,(R (R Z4460 u32 32) u96 96),Z301,Z301⟩,⟨Z1110,Z5463,Z1110,Z1110⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6830,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u123 Z3086 123),(R Z7657 u111 111),(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4819 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R Z5602 u32 32) u96 96),(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),Z6988,(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,Z3428⟩,⟨⟨Z709,Z4957,Z709,Z709⟩,⟨Z1565,Z5718,Z1565,Z1565⟩,⟨(R u64 Z2466 64),Z7179,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4080,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z970,Z5164,Z970,Z970⟩,⟨(R u117 Z1900 117),Z6753,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2819 53),Z7435,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4528,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1129,(R (R Z5510 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2159,Z6865,Z2159,Z2159⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z7759,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4840 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1384,(R (R Z5620 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2359,Z7049,Z2359,Z2359⟩,Z3495⟩,⟨⟨Z725,(R (R Z4986 u32 32) u96 96),Z725,Z725⟩,⟨Z1596,(R Z5767 u106 106),Z1596,Z1596⟩,⟨Z2602,(R Z7224 u111 111),Z2602,Z2602⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4201 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 Z1951 104),Z6777,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z7470,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4618,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1167,Z5539,Z1167,Z1167⟩,⟨Z2242,Z6902,Z2242,Z2242⟩,⟨Z3319,Z7823,Z3319,Z3319⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4861 u78 78) u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1430,(R (R Z5640 u32 32) u96 96),Z1430,Z1430⟩,⟨(R Z2398 u78 78),Z7073,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3548⟩,⟨⟨(R Z756 u111 111),(R Z5014 u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1715,Z5814,Z1715,Z1715⟩,⟨Z2694,(R Z7269 u111 111),Z2694,Z2694⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z5056,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R Z6689 u111 111),Z1808,Z1808⟩,⟨(R u53 Z2735 53),Z7339,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z243,(R (R Z4438 u32 32) u96 96),Z243,Z243⟩,⟨Z1076,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1076,Z1076⟩,⟨(R u104 Z2013 104),Z6810,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u123 (R u121 Z3037 121) 123),Z7588,(R u123 (R u121 Z3037 121) 123),(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨Z526,(R Z4804 u78 78),Z526,Z526⟩,⟨(R u120 Z1218 120),(R (R Z5589 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2292 u106 106),Z6944,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3384⟩,⟨⟨Z669,(R Z4903 u78 78),Z669,Z669⟩,⟨Z1500,Z5680,Z1500,Z1500⟩,⟨Z2419,Z7140,Z2419,Z2419⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3885,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z938,(R (R Z5124 u32 32) u96 96),Z938,Z938⟩,⟨(R u68 Z1854 68),Z6737,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7409,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z315,(R (R Z4466 u32 32) u96 96),Z315,Z315⟩,⟨Z1117,(R Z5472 u106 106),Z1117,Z1117⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6837,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R (R Z3104 u122 122) u128 128),Z7693,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1341,(R (R Z5607 u32 32) u96 96),Z1341,Z1341⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),Z7004,(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,Z3455⟩,⟨⟨Z713,(R (R Z4966 u32 32) u96 96),Z713,Z713⟩,⟨Z1569,Z5725,Z1569,Z1569⟩,⟨(R u104 Z2491 104),Z7190,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4094,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z980 4),Z5208,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),Z6760,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7444,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z366 68),Z4544,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1146,(R (R Z5514 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2194,Z6876,Z2194,Z2194⟩,⟨Z3211,Z7771,Z3211,Z3211⟩⟩,⟨⟨Z602,(R Z4847 u78 78),Z602,Z602⟩,⟨(R Z1388 u89 89),(R (R Z5625 u32 32) u96 96),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2363,Z7056,Z2363,Z2363⟩,Z3505⟩,⟨⟨Z733,Z4991,Z733,Z733⟩,⟨(R Z1601 u96 96),(R Z5781 u106 106),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2613,Z7239,Z2613,Z2613⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4360,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1016 68),(R (R Z5242 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 Z1961 104),Z6783,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z2918 57),(R Z7480 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z440,Z4670,Z440,Z440⟩,⟨Z1175,(R Z5549 u106 106),Z1175,Z1175⟩,⟨Z2254,Z6908,Z2254,Z2254⟩,⟨Z3335,(R Z7849 u111 111),Z3335,Z3335⟩⟩,⟨⟨Z653,(R Z4868 u78 78),Z653,Z653⟩,⟨Z1447,(R (R Z5645 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2403,(R Z7079 u111 111),Z2403,Z2403⟩,Z3577⟩,⟨⟨Z760,(R Z5020 u106 106),Z760,Z760⟩,⟨Z1726,Z5835,Z1726,Z1726⟩,⟨(R u120 Z2703 120),(R Z7284 u111 111),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3787⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28914 ok28914)
