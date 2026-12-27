import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s20591 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16912539772) (lf 286725) (lf 286725)) (node (lf 1515689) (lf 1022420479841370138) (lf 1515689) (lf 1515689)) (node (lf 114912858300559) (lf 7010483408616565243930) (lf 114912858300559) (lf 114912858300559)) (lf 8523800679)) (node (node (lf 1006739467) (lf 98962489393204) (lf 1006739467) (lf 1006739467)) (node (lf 62125695688749) (lf 140754334285892) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108004270018969750) (lf 6936768496512700645414) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3260681)) (node (node (lf 10182836929063844724740) (lf 16912449612) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1531963) (lf 5682272792713718054926) (lf 1531963) (lf 1531963)) (lf 13208400242012121219142) (lf 3490133)) (node (node (lf 4228128795) (lf 981901273442500692) (lf 4228128795) (lf 4228128795)) (node (lf 97926681079912863791333380) (lf 7674566191972782178324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584210991) (lf 94567060471852))) (node (node (node (lf 1597575) (lf 125353251864672) (lf 1597575) (lf 1597575)) (node (lf 33538393350181) (lf 1022431475360464928) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843418185) (lf 6789140497428692369440) (lf 62127843418185) (lf 62127843418185)) (lf 17248985305)) (node (node (lf 9887797121270329483268) (lf 98962489573428) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1080961229026295952) (lf 1152999579327774732) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698504347) (lf 1153035865627951152) (lf 14698504347) (lf 14698504347)) (lf 3326231)) (node (node (lf 117657878806662) (lf 131955623329876) (lf 117657878806662) (lf 117657878806662)) (node (lf 9224218816401005428890) (lf 6493974567954688507918) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1974441) (lf 3457381)) (node (node (lf 516119) (lf 1022399588180606988) (lf 516119) (lf 516119)) (node (lf 118211393151171) (lf 7674692292762348781588) (lf 118211393151171) (lf 118211393151171)) (lf 1657386792662171696) (lf 954862082686615559))) (node (node (node (lf 188423) (lf 116559775957036) (lf 188423) (lf 188423)) (node (lf 8707655931444491223180) (lf 1022431475763118118) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430150867) (lf 7674674284960909033504) (lf 14430150867) (lf 14430150867)) (lf 2056411)) (node (node (lf 5435957263) (lf 17046683702) (lf 5435957263) (lf 5435957263)) (node (lf 33538661720085) (lf 6493974566855176880140) (lf 33538661720085) (lf 33538661720085)) (lf 6107619407) (lf 3473717)) (node (node (lf 10805780629) (lf 15301640288) (lf 10805780629) (lf 10805780629)) (node (lf 12685058221) (lf 1153018271159943182) (lf 12685058221) (lf 12685058221)) (lf 1941675) (lf 3482023)) (node (node (lf 99517413499043) (lf 1022401787338113038) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399367) (lf 6789122477532624715798) (lf 14027399367) (lf 14027399367)) (lf 111830139851395718072385586) (lf 12483354682))) (node (node (node (lf 1187975) (lf 102266258800686) (lf 1187975) (lf 1187975)) (node (lf 131403519221927) (lf 1022435875017654328) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564368533) (lf 1153040262600785952) (lf 14564368533) (lf 14564368533)) (lf 1153061709118619886)) (node (node (lf 14027202705) (lf 927843783054819386) (lf 14027202705) (lf 14027202705)) (node (lf 9002839869819446395028) (lf 1153022669072302092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 843875) (lf 3350935)) (node (node (lf 1319067) (lf 1080983764853276748) (lf 1319067) (lf 1319067)) (node (lf 12819316910) (lf 6124994653782087483412) (lf 12819316910) (lf 12819316910)) (lf 7315693645) (lf 3383707)) (node (node (lf 1384489) (lf 140752723279892) (lf 1384489) (lf 1384489)) (node (lf 14698504331) (lf 7231952421693516349462) (lf 14698504331) (lf 14698504331)) (lf 9224480056518695862450) (lf 14630469637)))) (node (node (node (node (lf 155659) (lf 6443073543) (lf 155659) (lf 155659)) (node (lf 3959808043) (lf 1022435873004388378) (lf 3959808043) (lf 3959808043)) (node (lf 113813078204559) (lf 6936768489915630878746) (lf 113813078204559) (lf 113813078204559)) (lf 7986667575)) (node (node (lf 11476770955) (lf 837768493180338228) (lf 11476770955) (lf 11476770955)) (node (lf 11215841098488869093392) (lf 1022435876628267088) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691760790363645214744) (lf 7010609516003201613862) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3244301)) (node (node (lf 10182981059645284720644) (lf 119860592590926) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 94905178124558541550600218) (lf 6789077437138304417806) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16577781927) (lf 3277145)) (node (node (lf 270359) (lf 9371927891819419615318) (lf 270359) (lf 270359)) (node (lf 125908377182403) (lf 7674584206371291693076) (lf 125908377182403) (lf 125908377182403)) (lf 17114734831) (lf 837765197128482862))) (node (node (node (lf 1335443) (lf 783720896786710572) (lf 1335443) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 1022413883442593828) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553901350691461298454544) (lf 6494001599448057430048) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2105561)) (node (node (lf 774698310208405636) (lf 1026919677798645812) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959857203) (lf 6493920523659648335884) (lf 3959857203) (lf 3959857203)) (node (lf 2072789) (lf 1153025970560024632) (lf 2072789) (lf 2072789)) (lf 3260709)) (node (node (lf 3825410071) (lf 14362083414) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860085) (lf 7674566188674247294990) (lf 68723570860085) (lf 68723570860085)) (lf 893003) (lf 3424615)) (node (node (lf 1335331) (lf 1022408384273760268) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 1153029266679037972) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 132507191877809) (lf 98965106982964))) (node (node (node (lf 1237127) (lf 125355869110316) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 1022420481317765168) (lf 1433647) (lf 1433647)) (node (lf 14430134467) (lf 7674692299359418548256) (lf 14430134467) (lf 14430134467)) (lf 14020088513050675347516)) (node (node (lf 3288604689) (lf 126450683084854) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447603) (lf 7969732107153134878732) (lf 103916265447603) (lf 103916265447603)) (lf 745551) (lf 3178809)) (node (node (lf 14563942553) (lf 17046683744) (lf 14563942553) (lf 14563942553)) (node (lf 1564735) (lf 1153022669206519822) (lf 1564735) (lf 1564735)) (lf 1958059) (lf 3473779)) (node (node (lf 125906229502117) (lf 1022424877082640398) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564270277) (lf 7969714098252183502870) (lf 14564270277) (lf 14564270277)) (lf 2007251) (lf 622597))) (node (node (node (lf 1187973) (lf 117659421818926) (lf 1187973) (lf 1187973)) (node (lf 105015105904807) (lf 1022431477239513148) (lf 105015105904807) (lf 105015105904807)) (node (lf 5973401623) (lf 7010555471708161441828) (lf 5973401623) (lf 5973401623)) (lf 17249067261)) (node (node (lf 1812111379) (lf 927843784262795322) (lf 1812111379) (lf 1812111379)) (node (lf 31339772698647) (lf 7674737324360576057356) (lf 31339772698647) (lf 31339772698647)) (lf 1859747) (lf 3342661)) (node (node (lf 1548443) (lf 1144040757645852748) (lf 1548443) (lf 1548443)) (node (lf 17047216302) (lf 7231799298206673846292) (lf 17047216302) (lf 17047216302)) (lf 7315497005) (lf 116557158711303)) (node (node (lf 3288670245) (lf 1022408384944848918) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 7231970436092025864214) (lf 44535388872717) (lf 44535388872717)) (lf 7852564565) (lf 1089632)))) (node (node (node (node (lf 548883) (lf 1080980467727859796) (lf 548883) (lf 548883)) (node (lf 11611234443) (lf 1022408385615937568) (lf 11611234443) (lf 11611234443)) (node (lf 8781587041621250719886) (lf 7969786158045244817434) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 17114783975)) (node (node (lf 13624270987) (lf 117659824472116) (lf 13624270987) (lf 13624270987)) (node (lf 132503030849709) (lf 140752723837016) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564384969) (lf 7010609521500759752752) (lf 14564384969) (lf 14564384969)) (lf 3162383)) (node (node (lf 14295670933) (lf 131955220676686) (lf 14295670933) (lf 14295670933)) (node (lf 105016045559963) (lf 5903651735997144842254) (lf 105016045559963) (lf 105016045559963)) (lf 1892581) (lf 3473755)) (node (node (lf 1812127759) (lf 1026940568519573594) (lf 1812127759) (lf 1812127759)) (node (lf 1026937276495052932) (lf 7674593213570546450452) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16040911055) (lf 963865986829303854))) (node (node (node (lf 172037) (lf 98967589650476) (lf 172037) (lf 172037)) (node (lf 103915728511141) (lf 1022431475628900388) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912791167120) (lf 6936768493214165762080) (lf 114912791167120) (lf 114912791167120)) (lf 1153056760913395896)) (node (node (lf 783705509597364358) (lf 12482723894) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 7674512144379207122956) (lf 12148170899) (lf 12148170899)) (node (lf 8523620443) (lf 1153029269363392572) (lf 8523620443) (lf 8523620443)) (lf 3457325)) (node (node (lf 5972893717) (lf 138552827412566) (lf 5972893717) (lf 5972893717)) (node (lf 11658900734477227950124) (lf 1153011674090078222) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 811083) (lf 3391851)) (node (node (lf 12013838499) (lf 1022421578413490188) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 6789095455934860443670) (lf 1646665) (lf 1646665)) (lf 16174948529) (lf 102263507337270))) (node (node (node (lf 598023) (lf 1135001672419475500) (lf 598023) (lf 598023)) (node (lf 34637770711055) (lf 936845487771353136) (lf 34637770711055) (lf 34637770711055)) (node (lf 1744981) (lf 7674728328156437577760) (lf 1744981) (lf 1744981)) (lf 1711436585663037500)) (node (node (lf 10805715087) (lf 117660227125306) (lf 10805715087) (lf 10805715087)) (node (lf 99517816152213) (lf 7231916387398939181068) (lf 99517816152213) (lf 99517816152213)) (lf 1040471) (lf 3359035)) (node (node (lf 12550627475) (lf 139653278580836) (lf 12550627475) (lf 12550627475)) (node (lf 4228341807) (lf 1153029266276384782) (lf 4228341807) (lf 4228341807)) (lf 2056363) (lf 3219847)) (node (node (lf 8412526040113556504708) (lf 140754333843470) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1777865) (lf 7010510428015306260502) (lf 1777865) (lf 1777865)) (lf 2023635) (lf 13825515598))) (node (node (node (lf 1253521) (lf 138550143057966) (lf 1253521) (lf 1253521)) (node (lf 131403384938639) (lf 1022424880303865918) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441649815) (lf 7674674287159932289060) (lf 119311441649815) (lf 119311441649815)) (lf 141304291885296)) (node (node (lf 14161191059) (lf 13825065036) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 1153040261258608652) (lf 1515577) (lf 1515577)) (lf 13134568224772871192612) (lf 3342663)) (node (node (lf 1319053) (lf 963883576398102606) (lf 1319053) (lf 1319053)) (node (lf 13624713411) (lf 6493947549655459119124) (lf 13624713411) (lf 13624713411)) (lf 16980484325) (lf 11543830572)) (node (node (lf 11879653543) (lf 1022421579084578838) (lf 11879653543) (lf 11879653543)) (node (lf 12249124496039062568972) (lf 1153024868766679062) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2007269) (lf 15301927012)))) (node (node (node (node (lf 1597573) (lf 1144031962157006934) (lf 1597573) (lf 1597573)) (node (lf 12550758563) (lf 1022421579755667488) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 1153025968546758682) (lf 1712209) (lf 1712209)) (lf 2023641)) (node (node (lf 1155085) (lf 131953475846196) (lf 1155085) (lf 1155085)) (node (lf 132503030833297) (lf 6051171644292049518604) (lf 132503030833297) (lf 132503030833297)) (node (lf 977398781112287384) (lf 1153029268558086192) (lf 977398781112287384) (lf 977398781112287384)) (lf 3277077)) (node (node (lf 84023517546404981246148614) (lf 119860995244116) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015911211163) (lf 7674539167076483022862) (lf 105015911211163) (lf 105015911211163)) (lf 1974501) (lf 3514795)) (node (node (lf 221199) (lf 1144046255204073568) (lf 221199) (lf 221199)) (node (lf 98531217785703672605851654) (lf 7969786154746709934100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040714415) (lf 12080701492))) (node (node (node (lf 1220741) (lf 102266124582956) (lf 1220741) (lf 1220741)) (node (lf 103915460010125) (lf 1022420480646676518) (lf 103915460010125) (lf 103915460010125)) (node (lf 131955422724240) (lf 7969786161343779700768) (lf 131955422724240) (lf 131955422724240)) (lf 1007707)) (node (node (lf 1187857) (lf 786486) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 6789077436038792790028) (lf 1482805) (lf 1482805)) (node (lf 794711) (lf 1153040264479834172) (lf 794711) (lf 794711)) (lf 3211569)) (node (node (lf 10268893333) (lf 126458467762266) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021045) (lf 6936768483318561112078) (lf 139100906021045) (lf 139100906021045)) (lf 1958125) (lf 3285391)) (node (node (lf 8338730055520019054755) (lf 1022435872064864268) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416069) (lf 7969687076654419230742) (lf 5436416069) (lf 5436416069)) (lf 958563) (lf 119855827861558))) (node (node (node (lf 598041) (lf 9298140892434703007788) (lf 598041) (lf 598041)) (node (lf 105015240155307) (lf 1022420481854636088) (lf 105015240155307) (lf 105015240155307)) (node (lf 12544308434414017740820) (lf 7969885240535582031904) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2089087)) (node (node (lf 11879456909) (lf 126456320278586) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025301) (lf 1153018271025725452) (lf 134702591025301) (lf 134702591025301)) (lf 6510223393) (lf 3506491)) (node (node (lf 14698373275) (lf 139654083887216) (lf 14698373275) (lf 14698373275)) (node (lf 69823216672815) (lf 1153040261392826382) (lf 69823216672815) (lf 69823216672815)) (lf 8389533805) (lf 3441021)) (node (node (lf 783718705347707014) (lf 1022418280415428628) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893198019) (lf 7674638250666331865110) (lf 13893198019) (lf 13893198019)) (lf 2056371) (lf 14228185172))) (node (node (node (lf 1646745) (lf 927837187193028654) (lf 1646745) (lf 1646745)) (node (lf 8781505959783715651726) (lf 1022425980218163268) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1108004270019068102) (lf 1153025969217847332) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3383707)) (node (node (lf 12013756563) (lf 786508) (lf 12013756563) (lf 12013756563)) (node (lf 1405154423310975000) (lf 6493920524759159963662) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 16443547813) (lf 3211601)) (node (node (lf 1548429) (lf 9371927887421373104206) (lf 1548429) (lf 1548429)) (node (lf 8338874188302428700867) (lf 6493974571253223391252) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1957999) (lf 981879282806915079)) (node (node (lf 12416524453) (lf 140754333909014) (lf 12416524453) (lf 12416524453)) (node (lf 44535523106831) (lf 1153035863883120662) (lf 44535523106831) (lf 44535523106831)) (lf 16980549813) (lf 16107217008))))) (node (node (node (node (node (lf 90119) (lf 17046683653) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 1130507970409906202) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 7674566195271317061658) (lf 131405666967751) (lf 131405666967751)) (lf 8523800631)) (node (node (lf 1812045835) (lf 1026919677798301748) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688745) (lf 1022431477910601798) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108003719927611542) (lf 7010591501604692099110) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293449)) (node (node (lf 10182981044251920580612) (lf 17046683724) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638710399003) (lf 5903633721598635327502) (lf 34638710399003) (lf 34638710399003)) (lf 13208400242012121219110) (lf 3178841)) (node (node (lf 270363) (lf 981902372954128470) (lf 270363) (lf 270363)) (node (lf 97926681115941660810297348) (lf 7969714097152671875092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8523735143) (lf 1026915281966759980))) (node (node (node (lf 1204363) (lf 125353386082400) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 1022435873407041568) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 6936714450018637217824) (lf 62128917192781) (lf 62128917192781)) (lf 17248985273)) (node (node (lf 9731940491) (lf 927840485727911988) (lf 9731940491) (lf 9731940491)) (node (lf 1080961228892078224) (lf 5534689831825006821388) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1126020317460381850) (lf 1153040263674527792) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211553)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 6789122473134578204686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1080990369708572840) (lf 3506533)) (node (node (lf 516111) (lf 1022401787203895308) (lf 516111) (lf 516111)) (node (lf 127007486173379) (lf 1153024868632461332) (lf 127007486173379) (lf 127007486173379)) (lf 13577312605488510795824) (lf 954862086109429812))) (node (node (node (lf 319495) (lf 117659287601196) (lf 319495) (lf 319495)) (node (lf 8707709976289488486540) (lf 140752723427366) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916739) (lf 7969822190140798730272) (lf 14295916739) (lf 14295916739)) (lf 2056379)) (node (node (lf 2214731789) (lf 139646433067062) (lf 2214731789) (lf 2214731789)) (node (lf 93089501971846011145191444) (lf 7674566187574735667212) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8523571287) (lf 3424567)) (node (node (lf 12416393365) (lf 15435874400) (lf 12416393365) (lf 12416393365)) (node (lf 16980091061) (lf 6936804512115580141582) (lf 16980091061) (lf 16980091061)) (lf 1958115) (lf 3359091)) (node (node (lf 125905692565667) (lf 1022405085873045518) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270279) (lf 6936696430122569564182) (lf 14564270279) (lf 14564270279)) (lf 2023669) (lf 954865384510095418))) (node (node (node (lf 1253511) (lf 11677564974) (lf 1253511) (lf 1253511)) (node (lf 105015240155279) (lf 140752723574840) (lf 105015240155279) (lf 105015240155279)) (node (lf 9002984002601856041108) (lf 6936723459416915230756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9445881521099734106302)) (node (node (lf 7674638256168252850316) (lf 981886979388571706) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857884217955877012) (lf 1153024868095590412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1876195) (lf 3547567)) (node (node (lf 1269909) (lf 1144034160575987788) (lf 1269909) (lf 1269909)) (node (lf 139650796044462) (lf 6493929535256949604372) (lf 139650796044462) (lf 139650796044462)) (lf 7315693613) (lf 3408255)) (node (node (lf 2751782949) (lf 140754333892628) (lf 2751782949) (lf 2751782949)) (node (lf 981897982089117834) (lf 7674674279463350894614) (lf 981897982089117834) (lf 981897982089117834)) (lf 8389566565) (lf 14630821978)))) (node (node (node (node (lf 286731) (lf 125353251864652) (lf 286731) (lf 286731)) (node (lf 11745468587) (lf 140752723329050) (lf 11745468587) (lf 11745468587)) (node (lf 131405532684431) (lf 7010555466210603302938) (lf 131405532684431) (lf 131405532684431)) (lf 2089207)) (node (node (lf 13624254603) (lf 12080218164) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914660876304) (lf 140751447810128) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12691792317210438467608) (lf 1153024869840420902) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3260685)) (node (node (lf 12147925139) (lf 13825212494) (lf 12147925139) (lf 12147925139)) (node (lf 94905178115550791936065562) (lf 6936651389728249266190) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 15503777959) (lf 3342681)) (node (node (lf 4228128783) (lf 1026938369496318038) (lf 4228128783) (lf 4228128783)) (node (lf 954873085387358340) (lf 6494001592850987663380) (lf 954873085387358340) (lf 954873085387358340)) (lf 16175194319) (lf 11678031918))) (node (node (node (lf 1597603) (lf 6862972516317008347180) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 1022418281489170468) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461164236816) (lf 6789149504627947126816) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2105529)) (node (node (lf 5301985295) (lf 1035926877187604532) (lf 5301985295) (lf 5301985295)) (node (lf 3959873587) (lf 6936642381429482881036) (lf 3959873587) (lf 3959873587)) (node (lf 16913219796) (lf 7969930289725995352120) (lf 16913219796) (lf 16913219796)) (lf 3309861)) (node (node (lf 5972893719) (lf 125358687682646) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860077) (lf 1153009475066789902) (lf 68723570860077) (lf 68723570860077)) (lf 892971) (lf 3457383)) (node (node (lf 2617548835) (lf 1022413881831981068) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 1153035863748902932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17248952557) (lf 1026919680013271092))) (node (node (node (lf 1368199) (lf 131952938975276) (lf 1368199) (lf 1368199)) (node (lf 34637904994343) (lf 1022424879364341808) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134419) (lf 7969840204539308245024) (lf 14430134419) (lf 14430134419)) (lf 1711436586065756220)) (node (node (lf 5436088337) (lf 12482871354) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740197) (lf 1153011673955860492) (lf 101716973740197) (lf 101716973740197)) (lf 1040475) (lf 3227961)) (node (node (lf 7969822190145161576596) (lf 126459138850916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638576148527) (lf 7010609502809062080526) (lf 34638576148527) (lf 34638576148527)) (lf 1859787) (lf 3252619)) (node (node (lf 6641602578041397330052) (lf 1022425976594284558) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646789) (lf 1153009475603660822) (lf 1646789) (lf 1646789)) (lf 2007219) (lf 1089612))) (node (node (node (lf 1253509) (lf 119858445107246) (lf 1253509) (lf 1253509)) (node (lf 96218744414351) (lf 1022435875286089788) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106488855) (lf 7674638258362913259556) (lf 48934106488855) (lf 48934106488855)) (lf 141304359002353)) (node (node (lf 10134659219) (lf 8855364999165921312826) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 7969885229540465754124) (lf 34638307581975) (lf 34638307581975)) (lf 1876069) (lf 3162439)) (node (node (lf 12684894357) (lf 1135039055815114828) (lf 12684894357) (lf 12684894357)) (node (lf 1597507) (lf 7674521155976508391444) (lf 1597507) (lf 1597507)) (lf 16175177957) (lf 810742494416699399)) (node (node (lf 3825541157) (lf 1022413882503069718) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386436) (lf 7305757412386998288406) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7852564533) (lf 1106016)))) (node (node (node (node (lf 1138821) (lf 117656670437462) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 1022413883174158368) (lf 11745452195) (lf 11745452195)) (node (lf 1071971074416656526) (lf 1153018271965249562) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 17114783959)) (node (node (lf 11476885643) (lf 119858847760436) (lf 11476885643) (lf 11476885643)) (node (lf 132503030849705) (lf 140754334449752) (lf 132503030849705) (lf 132503030849705)) (node (lf 14564384921) (lf 1153024870511509552) (lf 14564384921) (lf 14564384921)) (lf 3178773)) (node (node (lf 7822230218758660702340) (lf 138552290541646) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916399648923) (lf 6493947546356924235790) (lf 103916399648923) (lf 103916399648923)) (lf 1974503) (lf 3490139)) (node (node (lf 4228079639) (lf 1080983764853325914) (lf 4228079639) (lf 4228079639)) (node (lf 1026937276696404100) (lf 6789194534027151147028) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16040911023) (lf 12080021509))) (node (node (node (lf 303109) (lf 810742496027377708) (lf 303109) (lf 303109)) (node (lf 97318390243469) (lf 1022435873675477028) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080978823360086160) (lf 7010555469509138186272) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2056315)) (node (node (lf 927820697673220230) (lf 622646) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550824099) (lf 7969660049559096819724) (lf 12550824099) (lf 12550824099)) (node (lf 794715) (lf 1153030368875036732) (lf 794715) (lf 794715)) (lf 3440943)) (node (node (lf 3825475609) (lf 139652339056726) (lf 3825475609) (lf 3825475609)) (node (lf 1423205656064065580) (lf 6936723447322287325198) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 811051) (lf 3441003)) (node (node (lf 11476983971) (lf 1022424876948422668) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 6936669408524805292054) (lf 4899528773) (lf 4899528773)) (lf 141303419117745) (lf 1089590))) (node (node (node (lf 204817) (lf 927836087681400876) (lf 204817) (lf 204817)) (node (lf 91277957943850287122169894) (lf 1022435874480783408) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 46734814781461) (lf 7969876233336327274528) (lf 46734814781461) (lf 46734814781461)) (lf 17249050813)) (node (node (lf 11879456911) (lf 119859250413626) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447589) (lf 7305703363693911605260) (lf 103916265447589) (lf 103916265447589)) (lf 1040463) (lf 3391803)) (node (node (lf 14698111123) (lf 138553901154406) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705583) (lf 7969885230639977381902) (lf 69823216705583) (lf 69823216705583)) (lf 1663147) (lf 3375485)) (node (node (lf 56628540203047) (lf 1022405086275698708) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 6789194535126662774806) (lf 1663051) (lf 1663051)) (lf 2023603) (lf 13825531982))) (node (node (node (lf 1384593) (lf 139649654702126) (lf 1384593) (lf 1384593)) (node (lf 7010555477762724118670) (lf 1022431477373730878) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804250415255) (lf 7969822192339821985828) (lf 135804250415255) (lf 135804250415255)) (lf 3416479)) (node (node (lf 10403111059) (lf 14227767372) (lf 10403111059) (lf 10403111059)) (node (lf 11511025036863824265240) (lf 5534689832924518449166) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 107598678076771388835266596) (lf 3440973)) (node (node (lf 1548449) (lf 9371909873022863589454) (lf 1548449) (lf 1548449)) (node (lf 14161584323) (lf 7674539170375017906196) (lf 14161584323) (lf 14161584323)) (lf 15906676909) (lf 954857687928700972)) (node (node (lf 12416524455) (lf 1022424877619511318) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531337228) (lf 1153025968278323222) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2007253) (lf 15436128358)))) (node (node (node (node (lf 1138823) (lf 119855827910746) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 1130507970812559392) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412365) (lf 1153029267081691162) (lf 53331750412365) (lf 53331750412365)) (lf 2023609)) (node (node (lf 42334217707533) (lf 138550545711156) (lf 42334217707533) (lf 42334217707533)) (node (lf 1080961229026328744) (lf 6493893502061884063756) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1794139) (lf 7674737344151785357360) (lf 1794139) (lf 1794139)) (lf 3293461)) (node (node (lf 83573018345606) (lf 14227865684) (lf 83573018345606) (lf 83573018345606)) (node (lf 9224227824150620029098) (lf 7969687072256372719630) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1876169) (lf 3375461)) (node (node (lf 516123) (lf 17181925475) (lf 516123) (lf 516123)) (node (lf 98531217821732469624815622) (lf 1153018271562596372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1974385) (lf 98965106819124))) (node (node (node (lf 1351813) (lf 9371783753541599313964) (lf 1351813) (lf 1351813)) (node (lf 130303739076749) (lf 1022421580158320678) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 1153018272367902752) (lf 1728595) (lf 1728595)) (lf 1007675)) (node (node (lf 1140973581) (lf 15301640246) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286629) (lf 7674521151578461880332) (lf 33538930286629) (lf 33538930286629)) (node (lf 8523620431) (lf 1153035866567475262) (lf 8523620431) (lf 8523620431)) (lf 3244337)) (node (node (lf 10805780631) (lf 131956025983066) (lf 10805780631) (lf 10805780631)) (node (lf 12685107373) (lf 7010555459613533536270) (lf 12685107373) (lf 12685107373)) (lf 1941731) (lf 3375473)) (node (node (lf 1351717) (lf 140752723214348) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 1153006177068728342) (lf 5973286981) (lf 5973286981)) (lf 958515) (lf 125353251864630))) (node (node (node (lf 598057) (lf 1135001672419639340) (lf 598057) (lf 598057)) (node (lf 97318524510351) (lf 1022421581366280248) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564368595) (lf 1153030366995988512) (lf 14564368595) (lf 14564368595)) (lf 14093884496544902529086)) (node (node (lf 14026940557) (lf 131953878499386) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 6936804511016068513804) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 53332287299617) (lf 3522875)) (node (node (lf 120409073868947) (lf 139654889193596) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341879) (lf 5682272796012252938260) (lf 8523341879) (lf 8523341879)) (lf 7584194637) (lf 3473789)) (node (node (lf 8486285992611741450374) (lf 1022420479438716948) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698537163) (lf 7969786155846221561878) (lf 14698537163) (lf 14698537163)) (lf 1859795) (lf 14362001413))) (node (node (node (lf 1646761) (lf 1080959575597514798) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715618958) (lf 1022431477776384068) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 972895731106496662) (lf 7674728330355460833316) (lf 972895731106496662) (lf 972895731106496662)) (lf 3178761)) (node (node (lf 14161240211) (lf 15301640268) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 7010429358823966933006) (lf 12416622761) (lf 12416622761)) (lf 15369543845) (lf 3244369)) (node (node (lf 846764701211852940) (lf 1026933971449806926) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1613893) (lf 6789122476433113088020) (lf 1613893) (lf 1613893)) (lf 7584211047) (lf 981879285827190828)) (node (node (lf 1384613) (lf 1022405086678351898) (lf 1384613) (lf 1384613)) (node (lf 5436465167) (lf 1153040261929697302) (lf 5436465167) (lf 5436465167)) (lf 16443547861) (lf 16107233392))))) (node (node (node (node (node (lf 155655) (lf 17046741118) (lf 155655) (lf 155655)) (node (lf 3154485291) (lf 1022424877887946778) (lf 3154485291) (lf 3154485291)) (node (lf 114912858267791) (lf 1153009475872096282) (lf 114912858267791) (lf 114912858267791)) (lf 7986798679)) (node (node (lf 9597722763) (lf 1080962874132054068) (lf 9597722763) (lf 9597722763)) (node (lf 62125695672361) (lf 140754334302278) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287348821) (lf 7305739406784581795878) (lf 53332287348821) (lf 53332287348821)) (lf 3326217)) (node (node (lf 83418980840614172431630340) (lf 116562057658446) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665770) (lf 6124994650483552600078) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16040911047) (lf 3211609)) (node (node (lf 2214780943) (lf 8412697199984778100822) (lf 2214780943) (lf 2214780943)) (node (lf 97926681115943860034904068) (lf 1153009475469443092) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 7449927727) (lf 1144008872278605868))) (node (node (node (lf 1335435) (lf 139647037456480) (lf 1335435) (lf 1335435)) (node (lf 33538393350157) (lf 140752723378208) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192777) (lf 7969732118148251156512) (lf 62128917192777) (lf 62128917192777)) (lf 2007257)) (node (node (lf 11610988683) (lf 954862083492184116) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 5682263784414951669772) (lf 1466419) (lf 1466419)) (node (lf 1794261) (lf 7674692312553558081592) (lf 1794261) (lf 1794261)) (lf 3244321)) (node (node (lf 1677910037) (lf 139652204838996) (lf 1677910037) (lf 1677910037)) (node (lf 1548349) (lf 6936696425724523053070) (lf 1548349) (lf 1548349)) (lf 909421) (lf 3359079)) (node (node (lf 1297089471455625232) (lf 1022405085738827788) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127008023044291) (lf 7674701299961603538964) (lf 127008023044291) (lf 127008023044291)) (lf 13577312605488510795824) (lf 981883683739484212))) (node (node (node (lf 581639) (lf 119858310889516) (lf 581639) (lf 581639)) (node (lf 8707709974640019669132) (lf 140754334040102) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916691) (lf 1153022670414479392) (lf 14295916691) (lf 14295916691)) (lf 2072701)) (node (node (lf 3288473613) (lf 113256140750902) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337380) (lf 1153009474932572172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 745559) (lf 3473719)) (node (node (lf 14563877013) (lf 16107044960) (lf 14563877013) (lf 14563877013)) (node (lf 16980091053) (lf 7010591488410552565774) (lf 16980091053) (lf 16980091053)) (lf 2056431) (lf 3391859)) (node (node (lf 125906229436579) (lf 1022408384407977998) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646791) (lf 7010483406417541988374) (lf 1646791) (lf 1646791)) (lf 2056437) (lf 981886982274367546))) (node (node (node (lf 1384583) (lf 113261375242286) (lf 1384583) (lf 1384583)) (node (lf 131404458762415) (lf 140754334187576) (lf 131404458762415) (lf 131404458762415)) (node (lf 1761367) (lf 7010510435711887654948) (lf 1761367) (lf 1761367)) (lf 1153061709118619838)) (node (node (lf 1204243) (lf 102261024456762) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 7969849200743446724620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1892579) (lf 3227973)) (node (node (lf 12684845197) (lf 139646433230924) (lf 12684845197) (lf 12684845197)) (node (lf 17047216314) (lf 6789077440436839301140) (lf 17047216314) (lf 17047216314)) (lf 8389501005) (lf 3473791)) (node (node (lf 3288670247) (lf 1022401787874983958) (lf 3288670247) (lf 3288670247)) (node (lf 44535388921869) (lf 7969822184643240591382) (lf 44535388921869) (lf 44535388921869)) (lf 8389566549) (lf 14630838362)))) (node (node (node (node (lf 548875) (lf 963883579015348302) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 140754333941786) (lf 11611234467) (lf 11611234467)) (node (lf 1071971074416656582) (lf 7231916395095520575514) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2023655)) (node (node (lf 10403045515) (lf 113261777895476) (lf 10403045515) (lf 10403045515)) (node (lf 97318524526761) (lf 140752723771472) (lf 97318524526761) (lf 97318524526761)) (node (lf 12691792317210304249880) (lf 1153025969352065062) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3293453)) (node (node (lf 117110136283283) (lf 125358150811726) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124557991190806554) (lf 7010438366023221690382) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 9076870067985174806694) (lf 3359067)) (node (node (lf 270351) (lf 1135024762163822678) (lf 270351) (lf 270351)) (node (lf 1026930679425286276) (lf 6789149498030877360148) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175194287) (lf 11678048302))) (node (node (node (lf 7158066364012550996100) (lf 95669054717996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 1022420480512458788) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178595473) (lf 1153012774809681952) (lf 132505178595473) (lf 132505178595473)) (lf 17248755897)) (node (node (lf 81605370723237347941498886) (lf 1080962874132398132) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550840499) (lf 7010429357724455305228) (lf 12550840499) (lf 12550840499)) (node (lf 6510305367) (lf 1153035866164822072) (lf 6510305367) (lf 6510305367)) (lf 3162407)) (node (node (lf 2214797333) (lf 126458199326806) (lf 2214797333) (lf 2214797333)) (node (lf 68723570810925) (lf 6493992582353198022670) (lf 68723570810925) (lf 68723570810925)) (lf 909411) (lf 3539303)) (node (node (lf 11208532131) (lf 1022418279878557708) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 5903651740395191353366) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17248952529) (lf 1026919680147488820))) (node (node (node (lf 1630343) (lf 138550008840236) (lf 1630343) (lf 1630343)) (node (lf 26941189316623) (lf 1022425978875985968) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569923) (lf 1153024869437767712) (lf 14698569923) (lf 14698569923)) (lf 1711436586065690684)) (node (node (lf 5436219409) (lf 113262180548666) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740181) (lf 7969741114352389636108) (lf 101716973740181) (lf 101716973740181)) (lf 8523538511) (lf 3277113)) (node (node (lf 1269787) (lf 131956697071716) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 1153024868229808142) (lf 4228341815) (lf 4228341815)) (lf 1859755) (lf 3449251)) (node (node (lf 8412490009117514285188) (lf 1022431474152505358) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564335817) (lf 6936714444521079078934) (lf 14564335817) (lf 14564335817)) (lf 2056439) (lf 1105996))) (node (node (node (lf 1384581) (lf 11677728814) (lf 1384581) (lf 1384581)) (node (lf 105015105904783) (lf 140752723607612) (lf 105015105904783) (lf 105015105904783)) (node (lf 5839052823) (lf 1153018272636338212) (lf 5839052823) (lf 5839052823)) (lf 17249067249)) (node (node (lf 10403094675) (lf 1080966172667281466) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 7969930265536739541004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 13134604257418382426180) (lf 3211591)) (node (node (lf 1319061) (lf 1144046255204073548) (lf 1319061) (lf 1319061)) (node (lf 4765294659) (lf 1153003977911222292) (lf 4765294659) (lf 4765294659)) (lf 16980517101) (lf 837764092583575559)) (node (node (lf 3825606697) (lf 1022420479572934678) (lf 3825606697) (lf 3825606697)) (node (lf 12248998395249496195084) (lf 7674692293861860409366) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 7852433461) (lf 15301640197)))) (node (node (node (node (lf 1204357) (lf 117656804655190) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 1022418281220735008) (lf 12550791339) (lf 12550791339)) (node (lf 1071971074416623758) (lf 7674674281662374150170) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16577781975)) (node (node (lf 13624369291) (lf 12080382004) (lf 13624369291) (lf 13624369291)) (node (lf 132503030849681) (lf 5460875833932270125068) (lf 132503030849681) (lf 132503030849681)) (node (lf 14564368585) (lf 7674701315354766327856) (lf 14564368585) (lf 14564368585)) (lf 3195157)) (node (node (lf 1237015) (lf 139651802185806) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 6789095451536813932558) (lf 105015911276715) (lf 105015911276715)) (lf 1892553) (lf 3539291)) (node (node (lf 221207) (lf 1144034160576036954) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 7305703368091958116372) (lf 1630279) (lf 1630279)) (lf 17114718415) (lf 12080685108))) (node (node (node (lf 565253) (lf 837764092583657516) (lf 565253) (lf 565253)) (node (lf 130304007577765) (lf 140752723410980) (lf 130304007577765) (lf 130304007577765)) (node (lf 131955422773392) (lf 7231916398394055458848) (lf 131955422773392) (lf 131955422773392)) (lf 1024123)) (node (node (lf 927837190414786694) (lf 13825065014) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12550824083) (lf 1153002877862707212) (lf 12550824083) (lf 12550824083)) (node (lf 6510272591) (lf 7969930291925018607676) (lf 6510272591) (lf 6510272591)) (lf 3457327)) (node (node (lf 5972959257) (lf 14630518874) (lf 5972959257) (lf 5972959257)) (node (lf 103916399665325) (lf 7674593210272011567118) (lf 103916399665325) (lf 103916399665325)) (lf 614443) (lf 3457387)) (node (node (lf 12013854883) (lf 1022425976460066828) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 7010456384819777716246) (lf 5436416071) (lf 5436416071)) (lf 9445818464107209818288) (lf 1105974))) (node (node (node (lf 335889) (lf 7896161321232462676012) (lf 335889) (lf 335889)) (node (lf 91277957943850287122137102) (lf 140752723509296) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48933972254741) (lf 1153029267484344352) (lf 48933972254741) (lf 48933972254741)) (lf 16980484285)) (node (node (lf 14026940559) (lf 12483035194) (lf 14026940559) (lf 14026940559)) (node (lf 101716973625493) (lf 7674638245168773726220) (lf 101716973625493) (lf 101716973625493)) (lf 6510288977) (lf 3440955)) (node (node (lf 12550627467) (lf 139653412798566) (lf 12550627467) (lf 12550627467)) (node (lf 8523341883) (lf 1153030365788028942) (lf 8523341883) (lf 8523341883)) (lf 9224444023323630321834) (lf 3391869)) (node (node (lf 88858040197222780681601030) (lf 1022407285298987028) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302231115) (lf 6936768487716607623190) (lf 5302231115) (lf 5302231115)) (lf 2056419) (lf 14227767301))) (node (node (node (lf 1646737) (lf 927837185985052718) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715651750) (lf 1022435875420307518) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118211661586583) (lf 7674692301558441803812) (lf 118211661586583) (lf 118211661586583)) (lf 3514795)) (node (node (lf 12013723795) (lf 14362001484) (lf 12013723795) (lf 12013723795)) (node (lf 11511025036863824265240) (lf 5682263785514463297550) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 15906676933) (lf 3457357)) (node (node (lf 1220749) (lf 981897974907617358) (lf 1220749) (lf 1220749)) (node (lf 13624729795) (lf 1153006176934510612) (lf 13624729795) (lf 13624729795)) (lf 16980484269) (lf 963864887317676076)) (node (node (lf 1384615) (lf 1022431474689376278) (lf 1384615) (lf 1384615)) (node (lf 1695823) (lf 7674728322658879438870) (lf 1695823) (lf 1695823)) (lf 2007221) (lf 15436144742)))) (node (node (node (node (lf 1204359) (lf 1080983766262743130) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 1022424878290599968) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843434573) (lf 1153035864151556122) (lf 62127843434573) (lf 62127843434573)) (lf 16577667257)) (node (node (lf 9887652990688889487364) (lf 139650057355316) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8855234388183685070992) (lf 6936615359831718608908) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12765696388194831515674) (lf 7969885249331675054128) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3326229)) (node (node (lf 963853893275631750) (lf 125358553464916) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150620029082) (lf 1153006176531857422) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1876137) (lf 3391845)) (node (node (lf 4228046863) (lf 1022395190134030348) (lf 4228046863) (lf 4228046863)) (node (lf 98531217821735768226848774) (lf 7674674278363839266836) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 62129722499121) (lf 927840488345157684))) (node (node (node (lf 1613957) (lf 11543347244) (lf 1613957) (lf 1613957)) (node (lf 6936768500368374268044) (lf 1022424878693253158) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 6936804522011184791584) (lf 5839167571) (lf 5839167571)) (lf 2072827)) (node (node (lf 2214731791) (lf 15435874358) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286613) (lf 7969669056758351577100) (lf 33538930286613) (lf 33538930286613)) (node (lf 794703) (lf 1153040264614051902) (lf 794703) (lf 794703)) (lf 3309873)) (node (node (lf 12416393367) (lf 138553095848026) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021037) (lf 7305703364793423233038) (lf 139100906021037) (lf 139100906021037)) (lf 2056429) (lf 3408241)) (node (node (lf 55528894341157) (lf 140754333827084) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352521) (lf 6125039690877872898070) (lf 5973352521) (lf 5973352521)) (lf 974899) (lf 139647037456438))) (node (node (node (lf 79791760605869320014184452) (lf 98967723868206) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155303) (lf 1022424879901212728) (lf 105015240155303) (lf 105015240155303)) (node (lf 14295916741) (lf 7969930276531855818784) (lf 14295916741) (lf 14295916741)) (lf 141304358953151)) (node (node (lf 11879587985) (lf 138550948364346) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 7305739392490930634764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1859683) (lf 3244349)) (node (node (lf 120409073868939) (lf 1144027563506122828) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341871) (lf 5903633724897170210836) (lf 8523341871) (lf 8523341871)) (lf 7584194605) (lf 3539325)) (node (node (lf 1035920284480454790) (lf 1022424877485293588) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197963) (lf 1153018271696814102) (lf 13893197963) (lf 13893197963)) (lf 1859763) (lf 14362386518))) (node (node (node (lf 7379454317793767374980) (lf 98961147215924) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959233624260750) (lf 1022435875822960708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108004270019068054) (lf 1153029267752779812) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3211529)) (node (node (lf 7748434236364146507923) (lf 15435874380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 7674512145478718750734) (lf 12416622745) (lf 12416622745)) (lf 9003074083391570215076) (lf 3424597)) (node (node (lf 2214813719) (lf 1144027563506270286) (lf 2214813719) (lf 2214813719)) (node (lf 55531042086981) (lf 6936696429023057936404) (lf 55531042086981) (lf 55531042086981)) (lf 8523751535) (lf 94566926254124)) (node (node (lf 12416589993) (lf 1130491477735243802) (lf 12416589993) (lf 12416589993)) (node (lf 5302181903) (lf 6493974574551758274586) (lf 5302181903) (lf 5302181903)) (lf 16443547829) (lf 16912449541))))) (node (node (node (node (node (lf 548871) (lf 17046757502) (lf 548871) (lf 548871)) (node (lf 3959791659) (lf 1022431474957811738) (lf 3959791659) (lf 3959791659)) (node (lf 131405666967695) (lf 1153012774407028762) (lf 131405666967695) (lf 131405666967695)) (lf 7986798647)) (node (node (lf 10403029131) (lf 102266661453876) (lf 10403029131) (lf 10403029131)) (node (lf 62125695672337) (lf 972891875365814352) (lf 62125695672337) (lf 62125695672337)) (node (lf 103971162662587912732344344) (lf 7674674288259443916838) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3195149)) (node (node (lf 10182981059645083369476) (lf 117661569302606) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 94905178124558541550665754) (lf 6493929531958414721038) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040911015) (lf 3227993)) (node (node (lf 4228128791) (lf 9298140915524447191126) (lf 4228128791) (lf 4228128791)) (node (lf 117111478853827) (lf 6789140490831622602772) (lf 117111478853827) (lf 117111478853827)) (lf 8523735087) (lf 95666571755566))) (node (node (node (lf 1597579) (lf 1080990363332509798) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 140754333990944) (lf 33538124849165) (lf 33538124849165)) (node (lf 101553310987325458780586000) (lf 1153011675298037792) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2007225)) (node (node (lf 11611021453) (lf 981883681256456244) (lf 11611021453) (lf 11611021453)) (node (lf 3691421747) (lf 5903624713299868942348) (lf 3691421747) (lf 3691421747)) (node (lf 2072795) (lf 1153024871048380472) (lf 2072795) (lf 2072795)) (lf 3195173)) (node (node (lf 2214797335) (lf 119861129461846) (lf 2214797335) (lf 2214797335)) (node (lf 33539064504365) (lf 7010483402019495477262) (lf 33539064504365) (lf 33539064504365)) (lf 893027) (lf 3408231)) (node (node (lf 10805772432) (lf 1022407284762116108) (lf 10805772432) (lf 10805772432)) (node (lf 127008023109831) (lf 1153025968144105492) (lf 127008023109831) (lf 127008023109831)) (lf 17248952559) (lf 98962489376775))) (node (node (node (lf 1171591) (lf 11543511084) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488437388) (lf 1022418282294476848) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698602707) (lf 7010609512704666730528) (lf 14698602707) (lf 14698602707)) (lf 1711436586065756268)) (node (node (lf 5435957261) (lf 119853210615862) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025196665124454420) (lf 6936714439023520940044) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 8523571279) (lf 3522871)) (node (node (lf 12416458905) (lf 16912449632) (lf 12416458905) (lf 12416458905)) (node (lf 1135011022429913260) (lf 7674674275065304383502) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1958091) (lf 3424627)) (node (node (lf 99517413531813) (lf 1022413881966198798) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399365) (lf 7674566193072293806102) (lf 14027399365) (lf 14027399365)) (lf 2007267) (lf 1026922978548154426))) (node (node (node (lf 1646727) (lf 116559910174766) (lf 1646727) (lf 1646727)) (node (lf 131403519221903) (lf 1022424880169648188) (lf 131403519221903) (lf 131403519221903)) (node (lf 5973401671) (lf 1153012775078117412) (lf 5973401671) (lf 5973401671)) (lf 1148555360443678910)) (node (node (lf 1543675923) (lf 1080966172667117626) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 1153029266142167052) (lf 34638441930791) (lf 34638441930791)) (lf 1859779) (lf 3260741)) (node (node (lf 1269901) (lf 1144039658134208588) (lf 1269901) (lf 1269901)) (node (lf 139650796044462) (lf 7010438369321756573716) (lf 139650796044462) (lf 139650796044462)) (lf 8389500973) (lf 3539327)) (node (node (lf 3825541159) (lf 1022405086409916438) (lf 3825541159) (lf 3825541159)) (node (lf 42336231399437) (lf 1153022669743390742) (lf 42336231399437) (lf 42336231399437)) (lf 8389566517) (lf 786437)))) (node (node (node (node (lf 286739) (lf 1026937272199315540) (lf 286739) (lf 286739)) (node (lf 12550774955) (lf 1022407286104293408) (lf 12550774955) (lf 12550774955)) (node (lf 936862535504150670) (lf 7674638252865355120666) (lf 936862535504150670) (lf 936862535504150670)) (lf 2023639)) (node (node (lf 11476787339) (lf 116560312827956) (lf 11476787339) (lf 11476787339)) (node (lf 97318524526737) (lf 140754334384208) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564384981) (lf 1153022671488221232) (lf 14564384981) (lf 14564384981)) (lf 3326221)) (node (node (lf 12147957909) (lf 126457662455886) (lf 12147957909) (lf 12147957909)) (node (lf 105016045559987) (lf 1153003977508569102) (lf 105016045559987) (lf 105016045559987)) (lf 16175128805) (lf 3440987)) (node (node (lf 516129) (lf 1144031961552781398) (lf 516129) (lf 516129)) (node (lf 8412670170696942895236) (lf 7010510426915794632724) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 17114718439) (lf 954858787440328750))) (node (node (node (lf 106501) (lf 9371729710346070769708) (lf 106501) (lf 106501)) (node (lf 95119232770189) (lf 1022424878559035428) (lf 95119232770189) (lf 95119232770189)) (node (lf 131955422773448) (lf 6789194540624220913696) (lf 131955422773448) (lf 131955422773448)) (lf 1777849)) (node (node (lf 113811198697611) (lf 1144013269855109172) (lf 113811198697611) (lf 113811198697611)) (node (lf 12148170915) (lf 7231790286609372577804) (lf 12148170915) (lf 12148170915)) (node (lf 6510305359) (lf 1153025970828460092) (lf 6510305359) (lf 6510305359)) (lf 3260711)) (node (node (lf 3825410069) (lf 131955757547606) (lf 3825410069) (lf 3825410069)) (node (lf 1423171021246464044) (lf 6936714440123032567822) (lf 1423171021246464044) (lf 1423171021246464044)) (lf 909355) (lf 3359083)) (node (node (lf 11476967587) (lf 1022420478901846028) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489772093574) (lf 6493947550754970746902) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 17248952497) (lf 1080962875676033076))) (node (node (node (lf 204807) (lf 139649520484396) (lf 204807) (lf 204807)) (node (lf 34637904994319) (lf 1022431476434206768) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569875) (lf 1153025968949411872) (lf 14698569875) (lf 14698569875)) (lf 14020088513050675347516)) (node (node (lf 9731956877) (lf 116560715481146) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995749) (lf 7010555458514021908492) (lf 103915996995749) (lf 103915996995749)) (lf 712783) (lf 3309881)) (node (node (lf 6107389979) (lf 138553766936676) (lf 6107389979) (lf 6107389979)) (node (lf 69823216705591) (lf 1153025967741452302) (lf 69823216705591) (lf 69823216705591)) (lf 2056395) (lf 3187075)) (node (node (lf 8412526037914533249156) (lf 140752723230734) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1712329) (lf 1153011674626949142) (lf 1712329) (lf 1712329)) (lf 2023651) (lf 13825064965))) (node (node (node (lf 1646725) (lf 125356003328046) (lf 1646725) (lf 1646725)) (node (lf 105015105872015) (lf 140754334220348) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441748119) (lf 6936804524210208047140) (lf 119311441748119) (lf 119311441748119)) (lf 17249050865)) (node (node (lf 12013707411) (lf 1144016568389992506) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730988573316399126) (lf 1153035863212032012) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 13134604257418382426148) (lf 3227975)) (node (node (lf 12684894349) (lf 8043744299713359953998) (lf 12684894349) (lf 12684894349)) (node (lf 13356277955) (lf 5903651739295679725588) (lf 13356277955) (lf 13356277955)) (lf 16175177901) (lf 11543814188)) (node (node (lf 11342766245) (lf 1130506870629826582) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386380) (lf 7969840199041750106134) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2072821) (lf 15301910628)))) (node (node (node (node (lf 1335429) (lf 1080981567239487574) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 1022420480244023328) (lf 11745452171) (lf 11745452171)) (node (lf 1071970524325265550) (lf 1153024869035114522) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 2105591)) (node (node (lf 7453250302387237781643) (lf 125356405981236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030833321) (lf 5903597691702104670220) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564368537) (lf 1153025970023153712) (lf 14564368537) (lf 14564368537)) (lf 3227925)) (node (node (lf 5838921751) (lf 117661971955796) (lf 5838921751) (lf 5838921751)) (node (lf 105015911276699) (lf 7010456380421731205134) (lf 105015911276699) (lf 105015911276699)) (lf 1892521) (lf 3318163)) (node (node (lf 4228079631) (lf 1144039658134208608) (lf 4228079631) (lf 4228079631)) (node (lf 98530627489893313900199942) (lf 7674638249566820237332) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17114718383) (lf 12080021511))) (node (node (node (lf 1155205) (lf 1144008871808253996) (lf 1155205) (lf 1155205)) (node (lf 130304007577741) (lf 140754334023716) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080978823360086160) (lf 7674638256163890004000) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1040507)) (node (node (lf 927837190347636870) (lf 14630469686) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 837768498751226002) (lf 6493929530858903093260) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8523620439) (lf 1153035866433257532) (lf 8523620439) (lf 8523620439)) (lf 3522863)) (node (node (lf 5973155865) (lf 125358956118106) (lf 5973155865) (lf 5973155865)) (node (lf 12685107381) (lf 1153012773601722382) (lf 12685107381) (lf 12685107381)) (lf 109412288176133264657432618) (lf 3506539)) (node (node (lf 12013887651) (lf 1022431474018287628) (lf 12013887651) (lf 12013887651)) (node (lf 5973286983) (lf 7674539171474529533974) (lf 5973286983) (lf 5973286983)) (lf 974965) (lf 113258757996598))) (node (node (node (lf 598033) (lf 9298122878036193493036) (lf 598033) (lf 598033)) (node (lf 91277957943849737030778894) (lf 140754334122032) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308436063486623812) (lf 7674737335355692335136) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 9445872513900345131196)) (node (node (lf 10805715085) (lf 125356808634426) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025317) (lf 7969786150348663422988) (lf 134702591025317) (lf 134702591025317)) (lf 6510288929) (lf 3473723)) (node (node (lf 14698111115) (lf 138554572243056) (lf 14698111115) (lf 14698111115)) (node (lf 4228309039) (lf 1153035863346249742) (lf 4228309039) (lf 4228309039)) (lf 7584194661) (lf 3416479)) (node (node (lf 127005338427555) (lf 1022413882368851988) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107537483) (lf 7010555464011580047382) (lf 6107537483) (lf 6107537483)) (lf 2056403) (lf 14228168788))) (node (node (node (lf 1384601) (lf 95663954690094) (lf 1384601) (lf 1384601)) (node (lf 8781442908838841073806) (lf 140754334236734) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804116066455) (lf 1153024869706203172) (lf 135804116066455) (lf 135804116066455)) (lf 3547567)) (node (node (lf 14161207443) (lf 14630469708) (lf 14161207443) (lf 14161207443)) (node (lf 1405154423445192728) (lf 5903624714399380570126) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 15906676901) (lf 3490125)) (node (node (lf 1548437) (lf 8855419053356566134862) (lf 1548437) (lf 1548437)) (node (lf 14161600707) (lf 6051252713483388846100) (lf 14161600707) (lf 14161600707)) (lf 1135039063399366828) (lf 981879285692973100)) (node (node (lf 11879653541) (lf 1022435872735952918) (lf 11879653541) (lf 11879653541)) (node (lf 5436465223) (lf 7674737329858134196246) (lf 5436465223) (lf 5436465223)) (lf 16980549861) (lf 16107044869)))) (node (node (node (node (lf 1335431) (lf 1144034161180262490) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 1022425977802244128) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 1153040262198132762) (lf 62128917192783) (lf 62128917192783)) (lf 2105589)) (node (node (lf 9887797105876965343236) (lf 927840484519936052) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1080961229026328720) (lf 7674485122781442850828) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698569883) (lf 7969930285327948841008) (lf 14698569883) (lf 14698569883)) (lf 3162391)) (node (node (lf 117657945956486) (lf 126458065109076) (lf 117657945956486) (lf 117657945956486)) (node (lf 9224227824150619963546) (lf 6125039686479826386958) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1974473) (lf 3424613)) (node (node (lf 188431) (lf 1022398488668962828) (lf 188431) (lf 188431)) (node (lf 113812943986883) (lf 1153022669609173012) (lf 113812943986883) (lf 113812943986883)) (lf 1657386792662171728) (lf 954862085975212084))) (node (node (node (lf 122887) (lf 113261241024556) (lf 122887) (lf 122887)) (node (lf 8707709976289488486564) (lf 1022425978204897318) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 7010591498306157215776) (lf 6107603027) (lf 6107603027)) (lf 2089211)) (node (node (lf 3288473615) (lf 16912449590) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 1153006176397639692) (lf 31339638464533) (lf 31339638464533)) (node (lf 1040481) (lf 1153040265822011472) (lf 1040481) (lf 1040481)) (lf 3424565)) (node (node (lf 14563877015) (lf 139652607492186) (lf 14563877015) (lf 14563877015)) (node (lf 16980091067) (lf 7674638246268285353998) (lf 16980091067) (lf 16980091067)) (lf 1941707) (lf 3457393)) (node (node (lf 88253503491431971867082756) (lf 1022399588314824718) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 6493974572352735019030) (lf 13490512069) (lf 13490512069)) (lf 679987) (lf 12483338298))) (node (node (node (lf 1106053) (lf 11677384750) (lf 1106053) (lf 1106053)) (node (lf 97318524477583) (lf 1022431476971077688) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564368581) (lf 1153035864554209312) (lf 14564368581) (lf 14564368581)) (lf 141304358887615)) (node (node (lf 14027071633) (lf 139650460008506) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759956) (lf 7674674273965792755724) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 827491) (lf 3309885)) (node (node (lf 981886983751221386) (lf 1026940568519524428) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200551866543) (lf 6051207677487115059220) (lf 140200551866543) (lf 140200551866543)) (lf 8389501029) (lf 3359103)) (node (node (lf 1035923583082487942) (lf 1022431474555158548) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698504387) (lf 7010591492808599076886) (lf 14698504387) (lf 14698504387)) (lf 1728691) (lf 14362402902))) (node (node (node (lf 1138699) (lf 954862082686631988) (lf 1138699) (lf 1138699)) (node (lf 1450033) (lf 140752723673156) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 1153035864822644772) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227913)) (node (node (lf 1220629) (lf 16107044940) (lf 1220629) (lf 1220629)) (node (lf 101716906541208) (lf 1153002877996924942) (lf 101716906541208) (lf 101716906541208)) (lf 1892455) (lf 3473749)) (node (node (lf 2214813711) (lf 9372026966613175435342) (lf 2214813711) (lf 2214813711)) (node (lf 97926090784102505085681668) (lf 7010483405318030360596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7584211023) (lf 94564442800135)) (node (node (lf 1450153) (lf 1022413882771505178) (lf 1450153) (lf 1450153)) (node (lf 114912858300615) (lf 6789122479731647971354) (lf 114912858300615) (lf 114912858300615)) (lf 16443416757) (lf 16912523388))))))
set_option maxRecDepth 524288 in
private def p20591 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x137c31985d71a0a118c1bd84ed0e3e1d343ac86469ab3356441c832910613566195832d110d29de2e685c50f0e18c42d885130a4213ac52b8a930f2201f4682812305fa051c09e89e3144e27e401880e70192010453b8d5903ba0b940158a37071e07a454083bb08aa1a06340805c94ef18fc32181df06c6291453b82eb0496217a3c8ca9314ae175c2e685510a8a0124023804b009a27e44e88a4504ee2a1423f824d08d61e426b1cd630206359e3828d658ea21a526b0c51f0a0220843c385b10172036c06f80d51ac1358e1dd848c9ac3178c2af84df0c66295c5498a27137a274409a802f010200fc323875b0e821c8427784ed03d2088c1dd805d013a357e675867c99c71a940d247878c821e1c2168d5f091e12aa3c3c62f0b621484671849700fa15140238551009609dc0248a6514ae27e44e88a4505d209343c34d5f8c7e357c260c4c1095a12bc2588972898335844be84c1131d358626184c712e1357e320863f1abe26544c1c975099a260a6afc6410c7e25bc6aec989096a25e24b7c4b7097625ba6aac13f023520866aa863f0c8620844ad46c38e9a1b0a6aacd5514ed1d1e3a687470b81356e3a587068d231d3c3484d598c7e15442a2864306ca09d26abc36314ed208641088dc9a0f345436b4ceb8ea21a1a4c2c14912f7037403e4821869e22fa280c5190a3e1484410850119d6253c3218a6f12f60a644c24ceb904214042a885450c8616d44a78a6f12f6036c121898591ae0cac424497b8fde1fc403e4823814e090a410c5010bb2173432185c50a3229bc410863114ca051416f89e3057a225a410c519129e1464675832911ad14066ab85c50b9a140431885191046341c410897b19c617342e286310c82123c4c884c3131525ee26c8a8e9043147c2908641104212ac320848f096e12c44c2482192f62082683c5c50b9a1404318849719c50ebe1d783f71509338e32084aa9047146431f895090432084411807c90171a9c33e45018a26147c28c86430a02341c52b85b1101635641a38291046228dc0f18ce31489356617e82d3146e078c5228cfb052a338a683c1e503d2291451b82d305c925ee320863f085a25ec4cb84c713211406317851f0a3214046838d5782e6289a683ca931a0e11440bb89e308aa2a041c9c03d0725341e52b80c9152604d40bb891d13c600c454985d70b8a118c01e838d06de2a140b48045076e283402e80e90d031a0408187390d31266e246805d1a0e1c22280c5190b62202c4cd894f064a14026a8c7070e961bea280c62f0a26147c10086330fe2252c28087610ea6192c32685e71aa233ac392c29900f9140631f89510c02160c32089370bae17343928501072a130c23c892a90172a3c01e8037150226f41f4880a9aab18fc32183649aa7035403e4d51929e159c4244d4f840e0cac1844d238c7e165c6914d4d8db61b8c38a4d4b8c7e18442c78662822f182408b4d4981ba069a6a3c6e30db535163628d158e821caa3afc63b069e345232dc63b05560d3418245bd8ebe1b4431b865b0b7a0c126a1c4350ea535062ee85549a7f346c2aa4acf844e2b3a69ec0d30165045e08b82ee9a770f2c03e4d399a0e0172365c74b0d9534de2ac85a48d9f1c5c36747358e6a14da69ac5890cc134ce2c682749a3f184c33047558c86177c15982b51a3e128a339c6730ea934c6321821506be165c18d85d30ccd1c363b0870c9a13017468482f8890303cc090429f88861114016429b853e01cc14d447b8902174423d4d2f8b0e18dc30183590cb534b62c585549a570f741ec802c9a5318dc32386b71a4f18dc30085830cb534962728591074e185428646518aca17943284d2386be198a397c4e509d2076a33cc6790e5e14da389c5370ea61d8439746758cea1c4a690c3e11a3f0f7c0164d1d867a15d411f4d1b89ce13a401646f58e821bd22d0c5a11a331d543ab873c8e5318dc32d46b79a1e1d7a33bc6770d6d1ace28186b30e9a1ca2398c7310a6d345e29b87110e821cd268ac2ab0609344e10482ab061934463868d0f8ec21d4a35ac7410d69343607581129a170bdc02e8d098d9a341e39c86808a0f0dbc1d542618096141c13081da85cb00ec0f781ad039d0b6e01a813108aa0422078c2db0b960b92077c0f101de178262cc5d30bbe11e262bcc5718b20ed462e4c57876e0ef462b4d058072050c03e4d038a160f1467b4d01835a073267fc5f505bd33f60f881ef047d33ce1058cf299ef012c67b4cfb809607cc03e4cf986c2165c1b24cf783ba00ac1d64cf58b5a10e2679c59304ed33c602683c500f933be17f8ced8bea0b8a353c7510d4d33960258ce499cf07bc6734ceb85fa146444b4ce9828e069a673c04b035a0772672c1dd002e01f2671c04b03e2077a375c74f0dd5193e33c87530c9d338631e85710bee195a293c5270c9e1d4c33c86d10e860c1429985c08a4f149c29585c1060a1d1c3a686d499bf01c424c4cdd8dee14dc33a873699b7166420b44358ec21b42217c42f00ea10d2661ccc30945333e26f85eb0ac6333a66cc2ad05c5335e3208ccc99ab179c2b3832d0c91334e3b187570da533461548304999f06f42794ccd87b6111c2514ccb8c6e161c102865b0a6e1d8c398c7570e613326155830a998f0dbc1df85f10be60e3a662c7610ebd330e226844f0059330603880770545) (ReplayFast.packedGroup 6 0x1ab63a786ac8b831d242e047338e86170229bc7370a6d1a16399853680bb1a1402e46838d06017233ec67d00b919ee33d805c860b18ec182430d8c760c32183c63b060d0c2e31d830a8c8f18d4323464d8c6a193224ec639093913be26f84ee89e3137c27844f389be13ca1bac04d06e91f4602687d08f7b011c3de4c6580923552215c63f0855318e0238d3c83b718f40ed4c2d8c7e34d2603c63f1a3d09860f88260979b00e46864507809a141a5c7c20f1a3912060248480959707bc6804a9383ea340a0ecc04b03b1077602581dc875b01341d643ab809a0eaa1d4c04d0751199631f86648cc718fc33146618c7e1982333c63f0ccd077e02581de839b00ec0e643238c860c8a251c641094506e627481b886f3139c1bc40b7808e02da286c4e50a190476024811c82430124090411f8092047a05ac047016902c602380b08167011c05940a9806e02a2089c0390225046e024811a839700ec0e541cf8076073a0e8c03b03a10e3601e838c871700f41c54391807a0e4218dc64306350c76321831c863f190c18f43218c860c82542c63519a913f627184fc8caf18f432b480b808e202a319c56f0c651cbe025872e950300f46634a77844a08845654a458162023c51bc0910aa927e66038c2d02fe2cda4c2c95710e20a044264377875a139c1bb85e092f7153410d82190bc22086224844b005920362a6880c8df704c401a86fa901b152c04b8d1a9017035420087bc8fa30ffc1bac37507551ef604880b28f73011c02582768e571cac026847a8f6f13a42a681cf04811e1e2f984970c611e1630785f3091e18c2395c60f08f611f41bb83aa8e4311042314707827e04f431846db8be61b4e22e85e08d67081c1a7875f0db61b8c359464f8c6a193a281c4e10b0a181c28146d18bc60824358c3530d61140e0e985028d63161c2dec6350b7911be2e4846f0c6119fe2f1855f0c9318d432440178ffe18d428c81db002e18cc33f87ef0f2a1dbc2af85e30f661df43df820706561ac421588050c9e1d7a215c60b08551ac615586330ede0cac10385190fde178c2af863506921b4233fc0170c661ffc28c803b05721fbc3b7832d037a19fc00b86b1100a1b163058d228d631ac400b85190fde18cc3b781bd0f6600ec1ad8c788d63005c0ed87ff057214643f786330ede06f400a806b00be046c03682ff0f660cb4034803b00de144c67286b106221c1a358cc6f179a0ba463146958e821ac200bc519007200ec0ed80170e421a543f7878b0f7e1e5426f858704120d4c3d985130c060aac3f981d30a061c9c39587570e821b4c362875f05da0c9417880f08efb0cdc3bbc039007617d466c47218eee1a5601c803b0f2a17d434a40178a32144c390877d0cb201ac15c806d05fe017c00b81d9007200ec1b1878b0f7e1ecc3f9835303a61e123bec77d0fdd1e166418b8f057e31923bec7b30f161fcc0e9805f00da005c0ec803b075e1dbc0de8c668eef201430583610855192e31a864a8ea30824668472183b620143058d348e0f132c26984d10fc61f4466687dc8b7b192468785bc8da30c14327c64f0da11bee22a8d628d6b18ec104834b06091ace3b38d26875f00dc01d83ae8d2b0ab419b82e28cff0d1c63b4633806e00ec148820b048117362a485b48b8b1ad436b42558b0a181c0e986b304a916266af805c8a9f01746af80a0875f083c1d7442b8b12198a1d7c33b0489076e0ed8037007615441d785b1048216c42154501891e11e2215c6410c7e10ac3c2877709621df2215c03700760fe2214c7410e410fe652b8a37044626f21d7c1db006e00f43e58a8f15020fa44de438f86b622c216dc74b0cfe01720edc2db0b8a173428f85210a8a1e1c2da85011042153c3c8851309d618cc2ec859b151e289c1d7862f07f201f4249813f028a125c4f1842b150a0ed4343803113f201045328133151e032c2a285b50852087c14881db005606a41c78695146e07ac15f86f980ba202c0df4695950227e45328a8f05ca08cc52289bd05d20fa445946878bc6157c26f82e105be06ec19284ef0c92119e38f874d0eb110a632184288857278c01880cb0bb2190c2e283ad00560dbc54083b903b60a440e682e108530d1c6ac8a6e83b727e40208a650266076c52282e903ce342a1fcc0d3052a274431f86430316355a1d7ca8f0b8a17343c88a27019618c454983bd026a136c21486fb0df21d2c3a887070d0e12342458465075e0eb41b78a81006a0df422a89e31a0a05d406989bd13a2020404f43af88ce2a1216dc5c50b9a147c29085450f0e16d42a787910a26166c1fa8a8f144e032c3db8631152604d426d83af151e2a4c1de83f50bae1734232848b0e0e1c143a587510df61a5421582db07f211fc069813d00f90b6e1d58507004e2a041f489bd01b202a40bc823302ea29bc51b89e305820b6a3dbca8f0f6e124c03e80d307f627423dbca8f07ea0eba12ec25d03b51e464c287910c611a7e3a7869e8f23051c4bd454f8a8a153c023804d08221e4431787b707f21ee23a2c7570e8a17021fcca8f150a0fe44e847b98bae012402685cd08fe2034549846b15091ede02489f88f23153c0238545009a104402486410c7e1e444fc87b705d229923dbc04b14891e463dc87b7098e1ef23c3c5011042148428f85b10f0e358453b87910b9a171431885e30abe)) (q (ReplayFast.packedGroup 6 0x2d5c09d80df00fa33ec0f78b49057e2cc2027c45508ca00140278051057217e4082869d0e16121c26b84d516562d5c25580df086239960b08cd69cc7395c2fa81389cc301141e28b548707001c0278051090e0e0c37387089cbf388c08d4e5d87b6104a72dc47508ee178272bc043166e01145aa89d1139e2a4c23a84770bc206d472b8e5983ea077272bc04516aa010c2858b3699ef388c0904a9380862cdc0228a9316a92f3603c807719ed07ce0f981dc827304e45e64c8184a2320272acd4f0a1921d6211841f10e9394e0688d1e8eab177c3aa421b8aa6086410d873e9ca3180c3944dbf888236fa727c13b023939363ad8e4b8e2e167a724c07102351d5625183e10ea9391e22384789c8b0e9c30a847899c70b6c6714e438ae6090a6fbc20d042237da3b3cd470ece1ca235cc0c50512027467586b89adb35b41c5836f08f11c4621487109c831bdc3914e3f87960e4a71ec3cb071938ee2be855b0846167a71cc207060935ce2ef8e1f1ae60c8271bc1c90ae608fa38cc7190e7938d60a48e3381be069a718c2b102160b7a717c24704860704108802c8d8f179c19486488c8f179432342ef8a06074c39686c705dd38b607b8c649c5710bc21c80d5082d03de07a80f71c53189430c85e09c4f0afc0df4e25823a388e07b80f50bc1075e10981d70b2609d2710cd990a45387e15982190641387608082f31c371b3c34d4e1187660db40818e1106fd38660a380d11a75385e2fe84fc882b11541b6837e881f103c20a4e158b1e199a370c37f0d1f1b843474e1381c210e26e3c0771b8d3846370869c8b4315642d04e0f80f60a82689c1391a25383624c85f30c1a1782705cd150b81382627a838c9bd3033c6f44e0781f21782702c0e70205380e0d881ce89f313e40e746ab83de076202cc05900ae016c0df86ab0d361a34700c101001202726ffc1af039937f607481029bf73594081450f8756143c2194df98d561a6a6fbc2b1005902b604080ac9beb021406780b29be71ca4669ccd3060937c60fb81ce8b4316843234def81ba33a269dc03d1a7537b627d83929bd7356444d884d064e23726f4c0850151379e223847c996b32d426c8c4a9bcb17fc14f84629bc7119c2764de1817e02f461b4ddf819603045904ddd810a02c23a4c3bf0e91376e0d581be9bb308cc0e64d418c8608542cc8d410641375e107831e9bab04ec08f4dd38b2215526e8c191164d373e2fc8339055a195c2a083209b9b129c49d4d95854e3652666c5e5199936be2b08dae9b9702746e4c68b0d31371e03882a09b8b0f5c1f84da58aca1932680c0f3023923ae10a8da51a010c6e107833b0635239e475841b11cd370e1b086629b8315d432b4dbf8bfe17822f5c1bd0bd613ba6dec3290e7136ee20d88fe9b7317bc3184db78416090a6dac20b0aa936ce0a7830a9b63165c1af86669b5f0df42794dad83920b8a6d5c62b05bd36260888d889b5307dc1504da78b1e14326d2c1690645045e0e981169b4734ac2aa4da192f60c826b7c5911add367e19181690635367630586649b3702140164d998c1a14326cbc1c901e135162b2864885db35141764d9589c2181c3a34d938bfe04442314d9184360c7a6c7c6dd0d2e04026c6c121090203d418e4d8b86de118a646c1d3191934fe2a9824286330aac183415d827e047a0adc15d02b60c6469f4d898bfe0b7a6c3c0710871361615682de9a170cec6854d838276046a6c0c1c91aff15cc27e4d7d841e0c6a6bdc2ad0bc135e63b186730c8d35de2af85e30c8d02de04780b69aeb08646b9c21b053d35c60e0823e9adf0e9c2064d6d86e60e2a6b5c6110b1e19826b4c6b70c91072e0d881ca9ac70aa46b0c3291aad357e1b783a89aaf19246a183068dff1bd437f4d55823611fa6a7c1f503b134f62f28a4480bb0dfc370805c9a6b1d0c20847458e8a1d8a68fc08d016134762f783d10c61344e075811a9a2303cc687c13d0235343610085229a17083c1904d05866e0c82681c1fd05fd340610a831a99ab023405b474f8ac21d3a668cd110c9133362b3864888af0df4242843d0bd2115a664c08d18c5331e04680b29987165c641c60b0cc131e62cb8c0698df13b4633c4570e021c8a522c5650c8d1ede2ca8c068ec307fc29146bd81e6046a145c6830d7a0a2a3abc5651a511d4623d84790896046a3a7c37d09d91d36305874b8b2a1982207c547081d1d261b783ac8a9f00bc2a746878c6a1a1a293c6350a4d1d0e0238a448e83138c3db473f8c82330a12ac4e104a911be2e8846e8e7318ec3a8425d8096097239bc63b1a9d1cd609e82fe8e670d2c68943098c760c22276c4df09d904060188100837f00cc0df4381806a0e021bfc03506fd0e0e01a8382813b00bc04e409f805e027a050c02f014104660208118820b00c408240ad807e02b20eac04303a904260188108870b00d41c241078062041a081c03102051c7631d8cc8873301141cc439b808a0e6a1cbc045072d0e76022839c8e331d5c38e46ef8ec21cca373c7390dcd1abe39c86ae8d531ce4354468b8e721a2a372c74b0dc91a5e3a586968dc71d2c37746c78dc61b1a380c7190e011bde38c86f68e3f1d0439a47178e821cfa35fc74d0d7d1bf63a686fc8dd31d3438f46e18dc21ba2385c6e10e151bc637086f08dbf1c5c36f46bd8e2e1af2355c7170d55) (q (ReplayFast.packedGroup 6 0x2fa41dd85048a1f09b42aa41b7836e2fac1db85059d7e2fba1ffc60f090506de0db8bb317da0ffc202819916150ffe1b783b1071a2fb428780df01aa2f0c0bf8b0a812b02540498554836f3aec1ff89ef07620dbc5f6840313da38242aa803d009a024c01681b71cda0e342fd86d3076227521ffcbed06de0ffc04a84a107c5100e282840307553aee1b783b113de27b4736838d0bf6275407d4bed97da0ef475d8bee9d7f18a45f84ebd855e00b275dc45f1cd93ae601581cc8d5706b43554eb781aa10c275ac56507ae0faa616c66d185935ee3218d7a9d670abc1588d2a9d6305540a88d1a9d5f034c3a14ead87aa0faa755c5c90ba218c2237c47b0c1e11bc23c427b89ce13942ed85cf08f20f041d5427384f615241394ea989c215ec33c4ea79a96148a752c75b085213ca276c55709d93a8e0688cc69d43084404b4e05824a3812703cd390e12122a07dc0fb1c0d3a760408e9c9d3f01dc03981a69d3b02ec04f4e9b845e155274cc1ab03a93a5e2cd842e880310046fa4e9581063982749c2bf05f13a461e5838a9d1f0404123c69b0d9e0be211ec23d0a82091a6f2c023003a00540148de49d0f186c2f048af879622ba244c4891bf61c12284c50903b93a1628581dc9cfb0f141d64e6d86de0efc1c54e61818e0fa404f4e1b8106027a700c613115137f61da83969b57080403e4d8f99ea2ce26b3c14919eb03440d3442b8cda10aa66fc6a303492cde0fd8cf094eb1a5c0844a5b802a007403e4a3b83620ada16bc2d705961782508cceb1c01282670d810893e30dc41c649d58c1e18341d649d3879e33d216cc2cb039d0b3608982cd05b21782045c12d1bf90226044808b0aa926de01881a50d461a946b282db000a040a457c4fb07191a060188680915704fc68044018802101c2aa48a98b2a199a453c3730721102e204840b0aa9096e12d82670aa9229607482bf0201222603880790861221601581ce9107040c6b38486910303cc632487d80ea337a3d7c441091e17cc23147ad936e136c4dc47a194ea136c539468d811a346a26eca0909b6281a198c54d0d190b5619885750b8e0d1432b86690cde15342ee8645094e12a43d084dd048a37c4747816305aa043c0858d0b09ca339c3d7811b06ca1eb452d8a3b13e20ba446047af8c52138c2728761078a0f3c7368b36871f0e3c3d6c8df069a23021c7c355071d1e8e46a8745869e22e226ec7a10a9a3a0c2ed85dd0b8e087c0b380a502ea08cc68582e313a61d1468d80fd09ba07f439a474589c6139c1c880670f461eb43d787a90f362d5473044dd8b8e177417189d509ba138c27287610c520f3c43e8881111222a445788ab114a229c31d834f0556349c30185e9087e1d12440ce7b1b1e297c26d8a6090fb138c2738391110621fc442887d1cc222024eac4e309ce0e4473589dc93a708cc31589cf93aa28ac52c82c113b11e862a68243047e05d47478e628e8302f44e643318aea0d142a6833102e2090c19880dd0aea0d142e387410bba05b467482de8e8315340b8868d848a37c41214331868a285c2ba85c70cae19bc2a684e309ca13a4273821f0c8a12a41c88a1d139e1a2434686df0e82058c0ba89fb048a090c4d281f71be20ae416a8331142a0c0c50c825d1422010c0f38629142a00d427184e514460eec09b876105b60f3c0638a208e83273c344869709c6139c1c8854d0bba171c4e987a102ce09141218df105720b7c3168a230e8204c408449cf89c6139c1c88a1d0a9a17742e389cf0f42059c12282431b5637c23d0c9d313f603a43d08a0f1cfa18ac50a4e7d942e0b042a684e509d2087c09781eb02021a643548e871d0a28423d0c9d309c6139c1c88a1d142e3a3c3d08e7d14293a3e2ee85c71b55273e2a68e83043e058c0ba89fb048a090c4d281f71be2020c746810b013a288405c80bb1c2610bc15089c300ce273a746c3e9018e0282745c2bd025e0402744c3cd1c25363e4ea85c70bba0b8c6c780e50f32346a743c2c11bb53a1667e81dc9bbb033c6ee4e83807600dc1224d8f825a27546c783329d03030c73fc083013937c627184e91be1275673f89db0576275273fc2bd057e28b273ec2bd1cd539ee53484db14d539e601a8033145d1be60d586f88dbb1a5c36e4e759cea19f273bc0c3019626da700cd651c0139d66b281089ce700c401a89dc9ce3034c13182a09cdf0b543d049c5808600fc4e24e6d89b2135c5444e6b911e225c1be888a8f43138c27487a09cd3173c2ed847c9ccf14d424e4e6389c613a40fd81ce98df15841be8c6e9cc3108c1be8a7a8e83287422a8a2281b701a403980db01c21d02548ca91151a136c5124e57878e0e3267dc3c716a92f3627184e500ce01942914b5581b610e259bc5cf0a86152c2ed8479081a25c2549c0db0861273e0578d1a93071ab433d497189a2134c4b847a183f2073a3b4c6590982260a335c20105fd189e27184e5070701e403b852283df19ac616410582ae054c016404f80822c3c022804316aa2cdc2858043166e01145aa89d1139e04140ee8029036a013c72d8bcd0239013e2f9804e820b010c0fa8b3680a31104222811c809f395c0228b55009e2a045a8404f9cc62bfc730804516aa2a4c2388b5908ca395c0218b3708aa1da402787a100a20e0c27582e516620afc3138b4880a3012426b84d51656) (ReplayFast.packedGroup 6 0x192204cc43f013139561d18e549e9b180c3af4f4b87b6128a7a4c5590c8d3d1e2ca840c9e8b0f0c1d64f4382da118a411c56f104503ee04a80fa9e8303741514f3f9b9238126d5c3cf1b553cf630586690e953cee220848f08f93abe30586668df3078c37c438181a63abc1c080b49e73047c08d860f1c453cde6518b9b08aa326271cc0d905450c6e1b4831a8bff0cdc08885ff1b0937de71c84671aed0dc61a08111185a0dc468b83891bed3cd607386809e670ca444e4daf8bd236ba3a7c5e90e9d17ae2b185ea9bdb011c6f642d983620b621b8c5730682044461681c9048a345c1c480a517d1024604883709e630f34218465b8ace196a37fc66119f219921f8c6ff07e10c361a6830c9d8b15c47624cdd87aa3372756c41b1d593cbe2bf841f0b3d19de2bd859e84af19dc12b4f2d883e2422298c43f069a14c235ac2ab0d69365e0888d969e5712944494f2986de0e322d2c4230ab61692428c55b10a13c9e2b7823e92d7107c4b54da38b16368a748c63b040e157438f4ccb87ae332a44fc423113d14ce31e85329c87390c44d4e458416163414882749c870d04426475f85560d3c29286490ebe35a2115c22b046a1552705c4e11c16140a6dac20f1c8517f62b585fd1d2135a62928d688ebf1d4c29784350ebd14ce2cc8db48a630aac31c814f0a6614c47224edb81ea0482327c64f0609336e32083db19ae3b6c136821319b60e84082465b8656196a792c3a106f1341e10387668e671ccc68385029ccf15f45f543a7888e0e9c66b4e459cce0c3230ac94906b622e21d3c615074e3914791c881090514ce1a682ab029e14ca6f9c3530b0e08246f94f21886a1c6a2fcc5f90686195a78fc4a7126933360c68b4a8e6f0cac39b8ccc9e3b15241214f1b89a6242a78cc15707c2128a78bc56f04851ac619582070ace1ac2325c3290c9536ce21a8db29e2b02540bd4f1386a21b1a451c0d10165228645188a0915b056468548a3915a10744514f118c261782787cefb19f2301a32dc2070cb51cde6a187369d233b147484f0d82d2128a785c44709453c260ac8cd69e0f00ec01c82e29e0b184c3334975874e18542c88e548e731ce426984cb12e91ce64ca84c912f9192e32587389e072d340c68c4c9e0332e46588455174536f62c68dbc9dff0f1423d4efd88fa11ec22483aa9b8b11f423d85d70bb6112c224804d1b893bee30986649c1f01d47074ef9969a067c5f84dc59b8a155277bc3c7072535f619e8d7c9deb05240d34db58aea0b546da43c987920e4a66eccdd1d593b1601e803b09f93a467628e909de7056410a8d049a433484778c54b0bc1149e15585e50a4d34861578d209ddf2fa42f04605887a1812293c43d0a4d34161568d049ddb0df47564eeb89ee15da04cc37d0131149e30485269dd3012c026850c9dcf184c7234ee581d20402771c031006a1162302c4e10c09371610b82130059026622c8dc501fe02640bd4ee1888e178276fc49d0a6a0c2276ec57f0e293b6e2cc83db0aa93b662cc840c8e2b10742cf470f8e32167a298c6d5093a14c43a346058c0a1d1a0dcc2af037114ce31d870f0e2a1d1c6a3853306191c4631d814f07ae1c420dcc20d03713b1e29f8553048936b62718573185a3b1c6d64ed7807600dc11e43e587ca1692748ce911c2d3b560c68b3a86e70dcc7484dad9d2230b207dc0fb02bd345e2fe8dac8e23345c3884ed397fa06545df4ed1838209125e1cb25033e2f0a1b8c37107c514160c485049d9f3b3c5e0819f16453b3e0c4818d16113b3622a8c3495ef2d740cf8af69d9706245e9431f842a0c7a10dc21b0eaa0c82279c5e906fa13cc388c43f0e213b26307847c8e230f5c24e44f38e2213ca763c3710aa93b160e2802c8227051408943a5809a0e940164ec38a8e128a69ac5490a9a154c69a4ec183fe0a8a75fc43f09393af607082a29d77316463284829d0b034c1514e5184361d541914d71841a35c271cc55f0bc613ba690c5df05623484251415b87b6056a713c02d009a2fb20dcc1c1037138761568d0a8cb719246a1865a9c33083c11f4b0b8ea614bc5854dbd841615bc2aa4d699ad21ca2176c60703a60bb428146c78d8e350c6de432785520c9c71c49b7825a26da706c4e51c1936863218da082b7190c0ad4beb8ab22faa244c13109110b360a182cc9c2b04bc70e497b8c8625ea1bbc04d06ed1d9e30187668d1f0ee434742ef8c0e0bba5f6c58f17d938262be8e50914b04bc4524ded8402386220ac3b7082937960f58e2693df03644f74de1879e3822201c3c5080513e60fd84f8821b04346f242d983f20b626efc1f51d09376e0f18dda81b714ec06d43318a760cc2056c0bb015937660fb8dd89b0303046f04d79819a377a12ec1f104b91cce31d873293db033c4f6404f807e013a6afc6111c2930b62fe8d8097df0efc6af47d187821f420edc53d03b5141e1df8506959700ec5654767869e1d9c3af4bed8c2239525f5cd791ca12fa61588ebc910704c4441464b9a8e1d743254bb38c1630b2585c43506091496292852b1be527be0fb823305451a3e06383e9070a1a3c05049ed810a37d42cc80b093ab01ec03a85990703162c150405580b60154050868f070109c610b8271146d1b962cc841086ff0f2c6f64007806a1b9416d800706fd1b4e0698d1e8a0b063458541b7836e)))) (q (q (ReplayFast.packedGroup 6 0x29ec0b78a5d025e00c427284e70d261a6434f8d3907620ed453c83ad08ca04641748f87147900160008a7b02de297409780310092002c02c869905ce00144e4803f0cfa1a9c12e8a2f057e22940808a0501ca003c0df80871366089c739408789d2139c01b808684bb05bc52e812f00b21a6407f85dd0b8e398c15c82df020203a40b48a04800b016434c804902de29740978005145e00ec3468a0501d2040415c8e62800b016434c825d1496000453d82e7001601240b78a5d025e00c415f88a502022814002800f0d1a19f401b86a71366088c0df425d809205bc52e812f01fe08c451782bf114a040450280e51bb21a3202cc0010d5a01620f8c1f104be1cba02cc031000229ec005816f14ba04bc69c8043147a05bc52e84e300b20b9451782bf0f2d016607f85dd09ca171c67382e080170ec41de83b50d9229f2000c001140a03a40b78a5d00b20ae4005812f1d1d01660008a0501d205bc52e812f00b2040434d86cf001605bc7498a5c82cb020c062809c80b305bc02c8a5c800300040b08a1c8003000406180bd1366272401b80470d1a06244f9400182de2974005800101b70ae402cc2bf1cc628ba005c4e309ca07840f68a4b0b620f3c291400182de29740c78a7109ca13a436586890d76036c005825d147a000412486d3031a2722005c16f01fe17742e382e1145e29740978a4b02ca002c0b389b2801700c4111809d14221dac00580590cf905962a6853b0482059411f40db82de03fc27184e90462292c70a81d105ca087c06d8a3d051209241268d1f139138560b780ff046229742ee84e309d2171c16f8f6f1c2a00240b289b3013a087c6b44f6f862200ec2a1854d09ca339c51e82e913e60124346827706c11b2e0b78a5d0d963a4e09782f89cf31a94365812f03d63a4a739c16914cd3766035811a9a13098c68f4a7f81d23e32356ca7b05cf031c06589b302e228720eac62b0cc105be3158a7e82d705246a4400194fe075427184e503fe16bc31485230c4e3d9c53e83cf026e00041748d1313e5000653d82f10bba138c27485c702d60ae400080cb018e28744d98dd902de0b720eac2f10b9e138c27285c70462075417489f305ce0ec473c87610c6216c47b78a7b076a29e2173c6ad143a0bc411881d505ce29c44ee8a2f057e17742e382e1025e39cc0f3804310ba098c4e480bd1a1139e627184e507623e3a364cf6f14f11ab6178823103aa0ba44f982f581ba0bce09d81a6846317742e3823105be37c20eac9dd025e079c51781ab057e075435686c905e505ae0f38df1145e06ac0ea86ad0d920bd450e816b1cf2277409782f29cf337c417a816d14390bd653d80cb026628bc0d58e7903ce010c27184e503aa1ab433d83b11f2105ae15c8df1145e0afc0b5400194f6079c02182f50d921b3435681d5000206ac69c8a2f076a00ec0fb8cf114f105ae15d89dd02d6299a7c8ca7f1f1f07fc2d785229f1b04b40804f8b83ce0ba40ea49c7817a03244e345eb8fde17ac3b749bf9f1605f40bf89be943316bc76047a18f4228627b0c5cf09c613942e38f609f17279c0c889c29f13123c49240ed807213a4273808d01da00b235cc0830d71193e103864e9d833d9c7604f8789ca13a472c4f6380f201ec17f4ea59ec625626bbc4e309ce395a2afc55f0bc63a946bb4f8589ca13a40f94e0788d6381a7c1c9b3137211544cf4f8183fa3af27b6c4a90ce127962f489e49e9f3db45294eb18a9a17747584a5b827a296c68747918c5608042e784e309ca171c68687911e9d3c862f58f21064d269e51889a707d228ba7bfca130442285a7bec95b1ef73ccc46f4f4f8a8614ec31585b494d326bc53383e914d127962af8f4e938327944e0818513f51ba6374875915093de65078a150576285a7bbca471456088c4d64a2983d607b45144f758dd60e5a7b9c37b08c53dc62e785c70b5a18c2392c4e309d200ec0fb872503993dbe27284e708e20eb2758ceb1064139ee73d8a16966f07ec59b83d11c413db64eb8455149526ee51a8a55044626ea7b5ca3514c60afc4f04f6983ea1cba7b3c4e309ca3d9603a80730a453d6627284e71eb13d8e4398281109d08c627184e9046207dc0e64f618c620f443b0468d81e61a327afc3d10a4510b627184e500e610b42914d53879a354a63fc86b05022112290cca118fe088c577451f8a3e148403e44838c26111c2414eef87b63bba7aec58f0c223ba259bc03b166d120e024804d09053aee2e98eba9e0b3c144a284b902b2335c4974f05922212f44a247d78fae1f6403e4ef19e16151c7824d5b9ab61232129c58504a536460588d1f1b213bbe2ca84169a430f041d64cd38552179c32743e18bea19042a583e11ddd1c4e3208ef1094516f62fa8641088e184c6908f0a87e7137c2af87130cfd0fb61f9852907d916ee69e84671b5d16de2de85b70b76334a2dbc7290b6e16f2770c34f1c1117162b685f884a70d2c35a81d30b8a094a6b4c1fb039935765f881851699021e043802c9617190477045258a4a35a4585864899fb13046ae41df99fa077a37cc0430df1350e6a1867e87930f6c1e44f5b8656213a7acc3c50755378e2af8de31aed3d567aa874e9eaf1d6469e4979897a25e27aac4671a793d4e1d0840c8ebf0cac3af4cdd86fa33721e4c3a106f20f247734f519b8e35227a7c74f08ce) (ReplayFast.packedGroup 6 0x15d476b8b8f04820c943df82030ece1eca00cc2c1057e2b6a009c0130ffe00641928014803319bc02f84670b0e08e43ca801906721efc68387b2847305043f7805f007606f463b8239067e1efa11cc4670472180428987f284730aa46f94229867e005202fc05f00261ffc00ac56d0bde005202fc01300be1ffa035c0130ffd017e1a2876e803315b42fa80158cde195a009c4670c660054035806900da01bc3eb80130afa17945f587b2802b1fa425b8039007a1ebc3ee40138026114c4088039007a1ebc40b84c3094a2072009c51908ce0ebc3b7801308a600542e28a850ea6331469787ba802b00541968794802b08142c387cb08a618dc33f83f30eb60f5c214801507ce333c3d2879e802b19fc3ad86950f9608142b28229037a1e52009c0fd0f160ebc3e580130efa15942c380150f061f1c102832b0b6d005622983af0f96004c3be80150ede178c26f85650d621ec4252860306b2332c3e2401581fa1e3c3b9880f04721f0a009c05f002a004c00c85fb0bf90ebe01c803b075e17d42c1833519b1160e1d7856f08a6160c3df803d185a1f2c2b280fd0fde1b443c545838bea19140358069007200ec01e806d00de0c9478380f10bbe005c31684630fad0ebe3e58565075e119c2c186c70f29160e2c187be875f03f41d783530f150ebe2b780fd0c660ebc3c4463386b21eca2dbc3530b6d17de19585b68b8b1e7c2fd87aa88a7114c3d945838ade0eba229c0fd08a61e2a233c0fd0f15114e2298d2e858f15f41ad8bea84eb0df423340fd81fa09d416385f70c66193c35087b30ff21efc3ff8ee108a71adc22940fd81fa0b1a229cd3d0f950b1e13a864f0d421dbc3d98583058e1ffc40986030ebd0b1e3b7864f00d200dc01e806d02821fbc16387cb08a60df4113822115ce2b4433782a2858f09d43d986af0f7e1a843b78d070afa0b1c28987f88b0717a42f287ef02821ffa163c6a10b0615f413a88270cde171213ac64f0d4201ac034803b007a01b403787950bda1aec16387ef028214642f884fd0a221ffc3fc82a30a7215043f98289069209d2163c76f037a0b1c3ff84538c9e01a401d803d00de1f2c1be8c7d0cde1fa421c86c90ff10b1e3b781bd09be193c350832d0cfe1d6c3ac875308521afc66787b30bda18dc30182a70dde114c16346bb8d761fbc42a87ca8d7700ec01e86ba90ab215407e87fe90ab3d543274467950a119c66748138efa1efa0dfc041037d1f8e2f18a448c9f193c01e80390f5e1a8426884bf10251e9625287a48f2f108c72645fb807600f42fd856b09f91dde2ac864c8ed30d7c47585d31b611d060ca8b028de30fa474e46cd98420b0461e46cb980237445e246a1900a1b3437886cb00d6005408d86290d411cbe0b48cd68de3165c60386ca8d9b1fa425987e28d971f7425c87e88d93108c63d46bb8be235fa357c3390eed1a863098de68c9f01bc035806d00d21f5a13acce504e917de19a87768bab159c32744338bd231ba1e1c2a90bda15946b043ad86fa333a144c5591a5105062fb8ec481fb0d1410585751d0502fe1df8f28813703541e08405086501666f28df91149015e1aa886080a7181c7054005800a05d40028167000a002c2ed85dd01fa014c02b89c3018202fc1448a2080af05c40024053806e13a42738058800b002c029800106f6176c2a6853b0b8e015c06283ad028239a400283c3149a284c4f58a5308d63d0c0b6817313ae3d3c12180e71c22026c42a43c382de05061d68057018a02ec063800b017200041bd85db0bba171c51089f5139a293c54481f1148233a452f82e9034e050423189df04620b8422a8a31057e21fa1d6c3c300ae031c00583ad14410f0e05c8ef507850eb60a483ac8787015c062800b051305bc5094057801626940b68289136a268400589a500ae02e42e785db07863bd423e43c3933e039c000837b0b9e17742ea84e50b8e0ddc1e18f83137211b6234848885132684144899f01ce1abc236819f133911b6236800106da002c4d2805300ae02e47298cc707ea0e5c0d086f113621a84137811913520ba467489ac8d5f06544d143ad8172069a144c00b02da2692005c289001605bc73b42898016032c05c86af051202140b38a07075a060453946af82de002a1d6c263016105be1e7816e822b0db41cb400b8192176c2ee89c7075a011c04280371a36002c08a816702ea03f2005c9eb0016060c4ff408b8186022c356cdc91c351a9e1da8d388d1b04246b28cde800303fc000468181a634222b1c0e90d01116627184e508b1121e1008d3a88b33dc42914427877a109c6a88486875b032406189aa85ef04d409389f685cf01140218a3e85bf04cc530428981961d0212ec4e309ca3e3a11cc56306561b420dfc1251e6905be27184e50b621d8207fc4e309ce38f2076c43d08b103962cd852281b725bc3b440878bc6378a005c04901e6021a000c00113ba344c4f9800113ba05b40058a1c80b3011c6cd400b800227740be8185140a002c4e4400f82520ba47c582f70d5e1b32005c04701d9001627284e71a410006000816f14ba03fc0f681eb149608c45174001800205bc52e812f000a27cc073800f1366016408086ad001501660b78a5d09c613a415c82bf057a28bc533823903a1003e00289f301ce000453d816f14ba04bc063800b01b60402005c0e70082)) (q (ReplayFast.packedGroup 6 0x3163e18ab1018a2e5a3e1c0c7019a2aa23dfcbcf16620614613433983d20bac19c44c38f2a130c4c784c513290ade01182b6854f012c0fa807c80a70a9c02947bb836207423d9c7af017e0a723d8c87b083a21e23d5c5e909dd1e9620e88528f3f183c79d406980d2239c476406980d2239420f88e084430884597822315391e5625f84b9096626223c9c1a117750d6626c84d7197d0d3e415835910690d2e1a7834a8f2312f425c8972898312fc4b840db8982036a3c7c07b00ee126206dc0db19fa26521a9c26d101615521a5c837069620ba1a7c353069e20a23c5c5e706523d323c4c2af03990f861ef83e08f072adc0c28a9a870f0e1c24a84628efb160433c476f887e0f5c1be8daf0ede1c8c26a87738dee0faa3b7c37d18ce36ba3b3c0791b0d1d7e55a83e917551d560bc8173158a31541f48c5e8e7f07ec10082e08e2b0d046c446f98ab6108c33b46e98df21c5437484a5095a24fa39ac17302c21a0a38fc51912a11c5622086e912651be637489488987130c49446e98df21ba425284c3898624d237cc6e9088224a2374c4b10dd11bce19588ca8dd3110425284b7124d1b861118e808db3039c74546d1817639fa1f2c55b0e2e0f9438f46bf818e386a32ac6690f6d16fe700811c8abf39841f486e089e323fc140886287e3138c2f885e087db0f042028eb6860f16fc18342c3879e10e2076c55f0ffa03b43fb866f002a00bc01881790db103b636887e10abe1ff42f7863d01da1f6c3f384f10caa194c3e483ed0de61afc16187d50bf20fc42f6879285870c943078035000200cc01884410f0a178417882c9054a0b0c3c944f18dd233843f684f10f911ba633484b110051b462af84a70ff9157e3f386d10dd2157c3fb46e98f920fb437a875b094a3d243ea46d18fce12cc3f0455f8abe14643f644f189e239041f640ed8fce03b43fe84b71006182c33484b50e961f3a1f6c02f006a0fb2076c6d10fc21f2407684a50fa91b4625687e687e300bc01a83d70ab60fc436844f18aae13c2077c0ef02251b660bb8ab481db179407686fd1ead157e01980350abd03b601a803101d913c6019803509e10fb621183ec8da310fc77143398066010c4c183388d93232c194888a83f307e41204589818a07942c481648027004c6a946c780263ac235dc0130f21147e009851e8b7b004c2de43e180260f821b8c01306e11ade0098da28d6b004c66d421b8026086a358c0131b890e9600983a482b7004c0ad46af8026389a353c0131d651a860098be8820b004c0824695802638ba343c0131ae91a0e0098d728cff004c3aa467580263682327c0131041192e009897a8c8b004c4064637802634aa14fc013053d18ce009873e8c03004c678402d802600b203ec01300f917f60f281ed190d088611282211531161e11185868bf72b8c1118c768bd718fc78845c58bb617442eb85c919ed0f2622383c888cf0114233411786ae045a007c1e7001d16de1948cd28b43177c75d458780661be22a8c5611dd914c62f2853082031544080405786ba015a22cc3cf08b113ce2b084f2800f0494003450981d23a2a08ac3b302290f760fa850880db0f74036442d80ea10b2224c4491e49160e2fa8d848a0317d46bd44f98bea38c216ec5f505b90ffe22083fe893b17d427c41018a8234d201cc5f50d0d00362f3864a800f039c080400387d2001c344809f0006003401c446781961a9a129c3e904a5114e2298c4f03462caa229c18f031a2d3a19ac0131c3a0cd42fa811102aa33640e0829e8857004c0ac8e5087ff0134024848f0c1e11fa1f9c04d0092111c1ff406380c601840d341ab81e6392468f405983560162170c5f505c10f9e0688ce8876b0ed457683b715d10ed61da83bd15d50ebe0098daa867307a41258e9885db00bc063868285c70ee401a80cb026619f214ec4410c1e1402129c0c31c3509462bf87170e29090609e80fd8e6a02be2fa8f3880df17d415882e280db085c057809680d3108c20e88e880bb1b646a386750eba1274294864c807b004c0ff807c807717946688ebe807300d41f483b900b9005e29c85490489004e036801301fa01bc402878b0f66182c155834b002e0bc417687f30b1e18ac6e1401780de03f43c580170f6601a401e8039007603c41928d430d6901be03687be807b01b43df8017007a01bc61687ee80df005c01d803d00de385c3f7406f8ede01a4195806d0fde15ac288806f0ff101b63be801680bf2c841288c28806f0ff464d401781fa1e2c0368017050209fc3ca805f006e00ec3ff876f0ab208f4789833b0f7d08e62ac8f12802f005c3fc406d802e1fe403487950bce119c2c085a080d7062c0ce8bbe802f005c3ca406980be1ffa00bc05f0ffe004c402851900be19b400b856f0ede1ba42f5405f80be01ac07e806900da17bc00a86570aea0a743c5876f0ff20a0402f806b006e00ec0a0cc9315b2089c636405f8cd2017a037c0fd0f161dbc14080fd0f161fcc3df87b30412094a035c33f00be19a40a080fd00da01bc1b0842b1d4d017e402801388ce18cc233801300d61fe407e806900da0a842c38659006e00ec02f876f050208e435787bf0f660d8c6838acf18d108e63f481410fde1fe407e806900da0a8401d806f0f2a06f43e58439084631aa02fc467002601ac07e806900da0a842c380370076) (q (ReplayFast.packedGroup 6 0x841a084a502ca18fc00882cf0c2e25cc220800f107600e442284ad108500e6140886b095a21a2007c02100220b3c0b2863f0222185c4b98441088a110c2ed84a506820d0c19285ff04fe165c0b981690db600cc007877504d2212401c885910b612b442b400f84fe176c22184450066165c12484410c2e07ec0dd863f0bea11442cd8285050e0174023808f0b8a03b473e8269039a148c4bc81a907620f3c0078423128e00e44a0400f8ac6003a134c4f7038a1ae401640ed8a2a1444286857708160ea2047c047011e06bc14f405d8b2e110421d8277040606bc10b85c5053e1bec3e087b50fca200402e871c80672b2c2888ce6801f2e745b5800f172100460108343094a0d04192811105720b842ef8d9306f609a4019851d101e044417085dd0b36177c010834106860c942528d9306f609a4019851d0aee059431f8597079627c42aa80bf00e6274c28b81f503c201dc032816902e60ac443a827f0572114414380ed0aa609b408d86e1084a0bb42448011044631cc0998c2485db0bb408486990d3634e4367804500860be464242ed8b0e1e0402082ed04461b3c17c8b868dc320bc2df86e08f03161c552817d154d16fe09688788aa7165c1588111057211442838ecf06721bec09982f914121dea134c59b107626142ac864d0eb61bd42a9883d04d221122a9c59b050213c4435826988463ad2019c59b0042044417085df1b260f2c1bd816902e60ac42ee85d302ca18fc2528341068621d413f82b908a2165c2a980bf13e2148c2bb850d0aaa09a4135803300e2038c21785bf0f02203e42480871c851e0614287410ff21dec4088bff030e2ec23bdcaf516de06145ad403393a60a9c37281230066212404388590966216a019c28500661dec370c1090d321a6c34586cf05f2310456f8c150dc231c23bdcb8116e606045d24033850e0a144c184250066088c3bd81090d321a6c69c86cf008a0be456e477b955a2a940cb8a948aa7177413f851109ea0e243e786b90d42011c03083ff0f72274c2a9804d0dca1f7a3bac7810eea12b43bd47df8fd61f7c25a87d28d73085c51b827682cb00841a1880e804318a42cd811101e236242ef84a5095207ec0dd82af0bba176427c85ff10ea0ae42288d93079613ec16c88af017e27c4291821f0042009c43b80710ce22fb42c78e2102be02bc0bd80df01a21b944c182490d720594098812f195521de1e5859b0a46087c4f880bf13a601f4091867117da163c710887702c204ec0b2840d130725e42fdc423083a242a0b2c2491d5e09bc35c81090d321a6c34586cf02ca17ec0f682f88d732e745b98ab103da1ae20b2cbb702ca2aea417c82f16d521de0af817a90eb18ac4bd47b18b3621d43d888768ac706fc5e38bb7025a158a3d2c9830f4a20f24c1c59b050213c420e8864845f18a4117497b82f218a42cd822f822203c46c485df095217640fd85dd1b2613ec1e582d913e2148c117823b0aaa163c3384979920237dc47d49738bea364c07f85e092e312a4338863f0c1618b40a388e7023525be02683bf00f91096210842511f123b658c8185176d23ae26d87c491d304f408886710c7e34440bd82c90c16239c08e8dbf01fe1eba473c5f5021a03fc71141ad809606b2003c109000e04c45fd458795462d7c2c38b608233039c08c48e190920a0443748a79796067c595487f8ba21d2c374487b8102198a0d6c6a1005a06b46764879826204945e4482b90f220ac5794879830a062c5b3485596da061457f48538372029414f483b908e0a04436468d825a1a3241bc0d50fd1209e06f8826906b09bc355482788721fa4413482f96e6064c5d2482b830e2bea171cd6505c520a65aa8cfb104f0f3423145078bbe3194090811b1b2616843b385070d4e104a049c09304ed208627c811a903b037c3b381a6902f09241b04813827633d2408c12f048e0422407c59b0ce12036259897885a317d416885e0900b396c2e24803857a0cba3ffc76702351ff615a85a08ff32ed46008185162d1fde1ab88608e831d040cb818103262c0a3a0c6cb02fe05f458646fb83060ce619c81990e810ce6588819f1759004655e8ad715662b345648ae5024a0ce2004c6fb08aa0024008855e8fe7089c59647ef99d2069c0a486308cd7108c41e46639e7e02722fdcb47032230521b9c5e10db60dca1bcc7ef0bf6051c0b086690c1617bc0d38def02da05c40b9807500e60184068865719c2005429c853f0a82198c04b8d0d0bde195c2ba85410a7e14e4670866b1b9e0d8413b8acb0a1633bc2ef83790d411fbe254866902e6338471f47d596ae32ec0cb8c1c80070ee400145fb8cd217bc30586311a3a05cc25486570faa14e46034141828229dc2fd47ed8b2a3d4a3bec2090ef91fa61e384388fcf156c72547e186c2352a3eec20b0fb7138c2b985548bef081c2fb4013808e004a3ebc3c71c2512260988135026e2dea16cc4fb1d7222ba0dac04b036a1f3c0ec828f0a2a01f2130c4fb05b2178422088a6845706b413083cb09f62b2c4f8822a87530ea45f7844308c511ae23580e709111f560a48498869f2c4c5fe8185175d0ade01282b686970d2c1a747cf836a07723e5c12f02662d722b1cbd917ee2fd45b580c9008a0ecc2b147c99d56118a3e3c4db18391e9621187a4869f0d3c41d47c5877a12323e1c0d300f9) (ReplayFast.packedGroup 6 0x143e5d4875f12f10ffe09981090d321a2c1998e8d013a02045a843338266042434d86df07fe2b8c6fb833281472cac5628081014513ae07d87e0870b0eac0504253808e1f0a0e6c0b90182011c03e409f8c5e027c00781110c522e6c04f800f08be18a428781110572114428e812d02121a6434582531b1203c415781fb039a32842758451025a042434c86e70c522b6464c83b907d20e12129c62902d232846098ad904a6326228ec6291875143e00781671bd200ca278c16502fe303a083cb6302fa2dc204fc62f0b3607fc71c8111020e05ec15180b91d0a0a6c124845f094a12a415c84510bfe362427c80f1055e07342758629013e2e8c5d58ab517521d7c34786f31201027e1fc809f07ff04b408486990dce2b9c57783b907560e121fccc45158a317c595812f04db059408440fb8b2e03ea04fc09f110209b204fc12d02121a64345815f00fe027c1d5c4230d190b4e70281090f962f020b2c6930d321a4434582d30159041e2cd81ff1d0a38e4088816907f218b40b48111071218b40b4845f057211440b280e9020e1a6434584250755059660283ff025a05921fcc59b1d0a38e422f8629071218a415c845107f204b408486990d1610961ff817f16ae2d441298aa087ff307455f8b1d0de2306a1fcc629057211445628c4518aa317c6028083025e059473043ab958a1d5435f8c5e87531d043fc818b030e2c021c4cb8515fe05fc5ba437395522b5c55b846b15a50d3e67c850f06c102ee05d80c7167d0d2e702810902622f6a17cc1f703fa03c2176ce05021204bc5e942d3883a3a72167c2cf0186032c56a42cf9582031c61b40c1859e0b4c06380c1152d0b4e56180bb16510b3e06180cb017a2a7a143c287059e06140be8b1c859f2eec0bf8b0e850f3014595819117950a1637d877a84ef30ec5a0818517b909b65ab818517f10986099812716c9071602380cf00f9025e37d834e811f36046bc8b3e810f2c840cf8bbe80d701ac0c28bd680df2e6c5ee8ad90cc602045a0405d986605fc59d4033968230ec0bf8c12801f04442fa859b04fe003c02e82010c3618bc0378033068205c40b0823d1c3a0b2c0e481c1010e1aac04484410dd2148404780750fdd023e29183a917d902266c98973079602fc167408782c205c410582430a7214ec29e853f0f72178414f83e7012d00ce037805d0c5e186c00781110bea00cc143808708c61ba439a86fe810f166c007805d006620ec037816102e205cc30d820104fe04442fa80ff08ba37b416c8501104e05041b0866b0fa900ce037817300ba18bc30d8201001e09fc08885f5010e118c08685d70bbe176c22186e919da1fbc1f380610065021e037816102e205cc02e862f094a186c100800f022217d42cd80ff08ba37b416c882719da176404383ff048211fc1b7826900da1a82043ccc30bea021c2888e3d011e036a043c7490fde037c20780da80df017430d800f0222166c03785df08861114043845d01120d046168ced0382330c0e2817b0dfe055419a86af00ce34320e2c05d00de177c0888089068233b4007808719861aac220861b02ce214c70e85210fbd028e5628b850cc62f2a044c08700ba186c00784a90b3609b44c2883b0ab20224192833705a605e432685210eb610bc38b8f2f09e102262cd84a900ba09b44c28287010e01bc2ef82fd040209fc0888ced037637dc470851b09ee071403e829f0112028c2ca817b085e0982136c087001e330a043c6e900df0174317861b05fa003c2fa8d9301fe01bc31f83730562021c3db8d5504d30f2c1b780bf0a220eaa043c05d0c3617d43178d9301fe0444037863f06e60abc164850107960bf4100800f04fe166c6618521085e0ea45f6852307121f7c03e83710d42021c1344261811a038a043c287010d01be02e861b0c5e364c07f8501022208040078277050a0ffc037808704c20dc43d9426186c609fc16c883b02820d2c62784d71979021e02e82fd040218bc6c983cb00fa0dec08884a90b36029c05182d9130a33b404386a107122382037c05d05fa08043178d9307960a141ff807d001e186c07f827704fe17d4037820b014e08f4121853d04c101be14283ff001e017430d862f1b2603fc25482770a020dec088820104fe0b64676806f05da05ec0a0884d010e212428883890f9e09b2176c05d05fa08043178d9307960ffc03e861b01461a841b78d5484ef09fc08882b905a60b240bc81690db6278c51389bd07f228340648a7f0106372a136c6a1011a0d9413940898bb6175c0448f1484d3038c046817a80bb017422d826c8067165c019827704d237fa167c5451c4109b6167834100ba17fc0078111057211442cd8425092e1e1430c82ed05f20abc6a7851d04da14862ca8dc28a3b3a941b18057195203b45d344f184fe1e94290883e891313c441e4425801e330c212443b97022dac0c28afc884b003c3c2828485f318641e8873f1c1a0fc429142ed93c603b453242cf801e1e146c485d30bfe129437f84c2850f1e341408770850b1294261426d8b3610bc3d28cad175617f440841a9973e2f9c570887b1691059653a868881db07b440840958b263ba2047c5d30b263ba41d186a70819017600781110bea18c43e485d305c2362439f834105b1003e315800e80730254350400f8c52003a010c095053d004627a8576801f))))) (q (q (q (ReplayFast.packedGroup 6 0x325c1b380fd0bfd01ae3db8c3b168205fc6808c128073166c0088767006604442fa803908c60434220811d00bb001c007805b810e06340c48b068073004401c859b095235dc3b382d30ce100e62cd80110fd202e46bb8cfb08ba10bc1fa800700661294254800f022217d415c84510ce218fc30585e10a020ac4043805b02f600e416b815f00fe029c02e834b0389017634986990d221a2c04e805d035201aa02ec7f3167100e63f48061085e1a9c2ca83c701e213ec05f8e2a802300cc088800f000e0ae422880390c56004202dc00f000e05a404b40118bea00cc088801108c6177c003800f1b1205a42fa84630882171404b4011801e001c0198111057211440088039811e328c61d8ca11736008626d868c8023001c01080e306f6000422e8033095204442fa859b0ce2182c31f85e105620abc008862b079600e2008c01106f6000422e85f50b3612a4338863f0c1617841578021000e1294088805b04e618ac1e580f1115e07ec27d836f17da148a02dc11102f60dec00085f50ce218fc30585e10562140432f83610126057a008c37b000211742fa859b095219c431f860b0bc20abc15880070042038c007803302220ae422881690796025c00881f51cb20a9c28581d909fe14440918249071a0dac090846500ba042402d8c3715aa13c459f405d96f22dc40bf8af880b700c408486930d3a1bac385805d04b623ac02d839b19390176560816516410046007800700220dec000845d0b3612a433885f50c7e182c2f082730a0205a404b82b10242380402e8c37181e05fc59f405d8b361ec4034835100ba302a008c37b000211742fa859b095219c431f860b0bc200cc16483cb055e0ac4003802101c6044400880399cb20a9c285814b0b420482008c59b095219c432f834106f6000422e85f50c7e182c2f0801102d21404003800f012e012415782b106c2048428386b9074a0a72010c37b0002166c25486710c7e001c0078179045e0bf40b380af012d001e0608def018207f401981110b36001c02380d31d0a0a841a0837104be06e4010817b011a0a7c6c9859b03fa034c150826704be08d2010c25f008e12940888285046e214c0488d92800f030401981110bea166c00380390fae10bc7c08e1308c60d0403389d50bae177c676802102f500e60038277018207f401984a5095204442fa859b007203ec14d82a11c1e0d0468b80611ece33b40bd8d0d013e07043068d4f0112175c374833509d503ee01c800704ee030401981110bea0ae4228824901f603fc23185d10dd2348c37f40ff8bea117407f8e8681f7289c4de89e3025a27441368a8e8073001c06081fd0066129425481110b3617642ee85df05920abc1658d9302f603ec120803881f70a6c15081d9002e01841b882348073166c16582c90bb207f417e8039002e3b1c0da820b0fb608d201cc5f50bb2174c2ee82b1055a03ec151801100c20be4134836f0b3200e217cc5df0ba611fc06d86a70dc908d61e580bf1c4103ee07d815f09ea009c71e400784ee03040fe8033022217d415c84510b36059c4f780d91c720a1410f85df1b2620a41e58a5b05fa25bc15382350f7e215400386990d52376c4fc423598b6315c5e58c6108d62e12010c5db046a0704010428582f227bc67642778c56030212dc69d0e161a64475846716a6059457540c18b3617d408880c102e636242ef80331b2617742e985d901e20be406e84a91e820a846cb80bf04ee18c2048c5dd0bb2011c12d86a7012109de3388597079608ac7104233806239d2060c033022217d42cd80c10fae384c231807b0bbe1c5475e40c1806617d413b80c11b12174c31840c1806609dc2cd811104660d040b480c103fe3a12060c0c1183a317c0bf8b5681830e2402780c10b360a6c12482b908a200c41fc812d02121a643458425050a34e40f085f50c62174c16c82e0850b0ef42108b591d3a2bc213bc033095204442cd86710c7e182c13b8d8901e217742ef8d93079613ec1158761017e369a13bc4a90b3619c413b81ff06823b046608e8502d20b4c14286fb11d90a166018b2903222f1a13bc4a90b3619c40ff83411d8233047428169022209dc14282d38c7e02ba13bc0330952166c33881ff06823b046608e8502d218fc15c8451015e01bc084869d0e160ce447586fb1772061458d423382f227bc078409f846a3baa037c12f025a04945e040338b3600cc316809f079a10e406a80b91c2617d4088845b104e1d9c414800f08a2123c30e823302f6340452b8a5500de0b5c0a042338b3600cc316809f079a384c2fa845b001e0b240e6ca5714aa1782019c59b013e0f3421c85f50222003c22d88271c2603543148767091e00cc0b484f9023a09da019c59b079a10e406a8e13006507165b1818515f106a640b80ac814f1e0c56040a382fa2ada04fc62f013e05840b8817308be003c08880a30c52324c6508c8f19322e6c56c8c130a12031c1f486ac814705ac04fc62f08be027c6168341043e12a40078111057211442cd85ff1b1213e407885d3038e0f443148523091e1e1c08e80a3014e06a45cd82cf05da1a643458ca1070a2b620d4cc37186a2de45608e8d1b920b4a053c62907a20d040b380a7038a0a9c03e8cf30f823d741b48c9318260c0c64b40a38376087c1198253039a06a4051850f06660ffc5fc887b16ad) (ReplayFast.packedGroup 6 0x14145e14287829a1bea142c4bf0f2109de0b38cd684e715647974119824a0462137c3d90fd909b60fd82d884cf0f1c1c54261890616f212fc3d9089102662b0809884b70dc46d6423b92fa10744b24239944e060c506419396762c1c0c98b12845f060c0c78a0283fb1ce425f880c83eb3b5461941d98a96150c20941cb8e1e13ba0aec28f051a01f2034c069180a06545e540ef81aa347a034c18300d100ce01986291906150c31f860b08c2058c2a4862501de341437f403382ba00ca0e2c1fd1839065e0c68189161d00ce314874d006637d40cb8167050d065e0b8803281ff0d4c3a140338c5e18a401980ff0b0607d207fc6290066330c19b83611b3900ce31480ff0b36330c0198e0f1b8e126207fc62903b2320c29c8625032e18a40ec88ab01fe330c3a6803319aa18fc64185390a92150c0b482430f1e12ac0ac849f1c52072c0e241fd83322d5a0ecc0ff0c521d34019887d19860f4424c813f016a0a1a07fc03301fd01a60c48bba806700cc3148c8303b2367445584a919861d3466a860b0be6150c31f845b0bc20c5c2cd842f00d22d5c0cf8bf883b300cc31f86291906150c30585f308b617840ec817b1b3a0c3c0fac60b0dfd07663148c830a86166c2a485391ad6182c31f81730be6116c2f0845f092a125c77a8d4900e6090c0e584fd0a4501ae0358ed2838b05040db8d59109906de6ae8c4c836b01cc17f41a98bde065e0b4865682ff26fc4e041658bde3702032c847065a225201ec0650079036606c803c82bf17ec478841f11f104a628b807c824730cc0c98bfc823b1ef4251410d986206245ea4037806e2cfa049ccff0f1203c2034c59b01461ec403482390125041e4e78e6a81ff21f477a40fd9e1a12aa035c18900d5014602885dd0a861c4c1888eae80a318fc2f0805106263b0c75740fb83fe094a071c24b049e2c7a062c53b0a9a0912060c22d046e155205fc53f1a7d01be29c8f1c80bb017403740bb869a1fda059c637082102be45984231171013e0278a3b07e102b611d8e9a802300445bb8b7b05762df2050c0ad01422e8415f8c74815b028415e82bb1711029e2ac855d10a1028e4808423128d02866388b9d0582329204fc031006a00bc557406f80de2d740948b7a812f025c0c0817d17ad025e6058187175d024e2cd88a1083e227a048c04300822ef2044c3a90111023e0f681e5171902360f681e51855021e0d286a31aca381404381088117063458040898d961d04588819d1759021e15e81b7136d01ae0c18bae80bb04b413040518c7e197418785e0809f1eec0e884e90bc100e60f682bd1021008615b815e80231b3415e82bf1845003e5a281871611001e01c8011102600cc008804f0b3617d40888089000e003c15c845119462e6c6508c3b01960082027c039002212a42cd88130ce200442cd804f0072001c019800f02220ae4228859b00a2327c5cb8c3700ba0b3c26b868c80bb293c0bc822f05fa0b4a028c0390022001c01984a9001e044415c84510b36014416788e900ba01ac5bc818316e10176252816900b901ae04583bd0262042434c869d0d161c2c04388eb091a01ac560408b9872304456b83ab0115014601980390c7e182c4738011008e033c042897b05fa0bec03e811d0882014201cc011000e00cc00781110bea11442cd80390112328c5cd8bdd19420ef4073846c811310bc06a87e910fe118a01cc59b00223db401c804f81aa0b0a01cc011000e00cc00781110b36013c0b9817102c200e45cc8b97155203145b883bd01060f9c06880470222362407885df03f6364c69d82d9115e13ec1c1821f004e0dac1b784ff013a02cc5ca868907ea1b8c1cc4039809e00441f384510572003c003803306960044068816102e205cc30580470222166c6c480f10bbe07ec6c98d3b05b222bc27d81230706087c013836f0162163c286803904de02246078bd903263252044c69d0e161a6434580c71cfe028460884230f89013e305863f0022001c01984a5001e044415c8451009e02240b4862b00b90226167808d011e0d2c34c869d0d161c2c2df8088811f041c5bc408d986e303c0be8bd88113021c0448e1b08461f1461c817d17b502260518ac0810f30444758bfc80bb02342ff84f902bd013e023811102f2033c0428de9009e0bf417d807d00a2110c22281ad10a5014608885f512e60e1c350404f82223624078814b0bbe071c69d8d92802304442fa859b0022021c09d804f00a2209a027c05d002205840b880070066003c08882b908a2013c6518ca117362d046098ad9026204240b2819704920da464b404f810e0174008816102e2001c019800f02220ae4228863f194632845cd8a55009e2d046098ad9077a04c4063810902ca08cc12481e1032e325c12085ff06c101fe03f8c0b033a2eba043c05d00220584003800f1682304c0c88bdc80bb00440b9859b00ba04ec4b8882080ff065c0c88bd680bb00442cd881d001e001c008817102c200cc0b9862b00b901ae21186be80bb044415c84511b1203c42ef81fb1b2622bc16c836f043e00e405d805d0d121a5c1768af9033e2d8a02ece7f013a02045894039876a0dca008c05d0072166c008842f07ea1d9c0038033001e04442fa82b908a201ac3748d931052328c61d8a57173629545a087e915b204c408480730d261a44056818b0492)) (q (ReplayFast.packedGroup 6 0x139406d81ef008600142e385cf0c62002c0ff85af04ba2f341e2802f04f6286401a81e3000211ac022821f05aa03140dd803f144628844fd8a1f018e0fa4746808306da153c34480550abe1b8c6fb848507f237f201fc33109ba042c32281811ce21e8201ac03f03e20b9a017c00b000a171c2e786311432010c0f7817506620444066400b88d615342ee81ef0642010c002804509c614ec274800b03e639ec13d824303c635a416e8137006a288450a8f79141e3dfc509876b005d00d62358001006a13740d4817d0106089c0a1809d02721a2425282db0ef2053c3b6427b82ea010a0f9c00503de002c2358043008a00041bd854d0bba138c29d84e902ea090c6b482dd026e11a43bf88090f4e3ddc4d382bb14d107be0bb8042828727d426d89f68087010c002812b8bba33fc73189cf070e00042718e6a81b73dc417f40438b8e173c00286310ca60c4a002c0db02c618ac06d800502ea39bc0bb80c50a9a177419081430a76171c32b816f1f0a010c157812b021637aa095c3af01aa1912021c001006a29ac50082f7135e28b45248a390776088c0218588800b036c0b1862b02562a4406d8e6f000906a651984db146104ae0ba80db8c56036c29d81a909c607cc0b780db02ce153429d84e902d2090c6b48a6d070e0b7c0ac84aa81b710e429d85c701b618ac32b40db8872139427181f30b9e194c17f8201079e129c09581ef01b610b452d8e690f29036e13d854301b510e62e785c706270e1c2ed85dd0e2612aa06dcc8301b507ce095862b1521078e3d689a482570e1c066c00109c60c4a005c00b14420334509400589ca13a40f98d13025610e40f1800508d611a600080350cfa338c6758a2113f63a544d241e3946a078c52142f7942e04d453542df8bba33b42a6853b047e37aa09bc469145207a4515412b85ee04aa022c13705be288a01fc045007e272a236c4e309d2398c1a08d6888d700041dc83bb151100261dc8008826f04dc09a8a1488d328a4523412b944604ac4f34439808601044f4412380ce018421c4097812e048c5df437186e2307a233c0250036008c10886b68823139432083db1ba500f601e8032849f093c20844638f5e09a414e445f8a82173222dc47d08b6177c33a442787d2109a127c24b049d11766448c91049a2d2a210c4211969116e2e185c908f9112626a8c388887110c62e83bb18a1110e1de83b918a50fee1fd83f7167910965c981e7171504a628a8128883f179c733424f849e2cca17ec2d5083d064e0c982fc87130e240af89448843135c26a8c48883f083c2ba806f017e1552208cc8116710ffe4b0841b12ed0fe620d896a87b331fc49d41cb8aae072a158c047009a0ac21dac56510790eae14088688753137c66e43a58bca179c4474307860e3b7a1cdccb908d22fc2128c55b04a10e667b285230c020f3c20743918c120aac3a3438d9076251219ec33d1bad0a2e6a3875d0eed08961a58c0103422eb2017c02f03da0894145438982be36ec48843878b8e176c7b98000836b3d8c3b381b5087100665558019158d0e162d987e886e724c4468832911210d661ac838486e31f1c602428b819a0dcc211828a86b30d641b8438586b231821b9c0cd03da153a06fc0df19d10b0e07085b105850dc626a8c5e869706540cd8bc4868f03544e943398b6619c2199c4c1131e133c4be432d879e2d5203dc393072201ec44243278b321f72164c61f0c2e17820c9c19305910c4e4a0891b06fa23e2181c84110920df441e42ff9eca0b0a17ec19313310be6106802c85db371c68142d991260cb442242d7928e2354194889485a7035479842cf8ade34b2165c53f0a8e16d2164c96d083625fa15fc2bf044620ca15bc8c5098e231a158c58b082d004e07d80130b690abe024804702fd0a9e423889511f209d44a042a38c6e104a14ac6690d890a4e149829500f90a5e14b829900f90a7e62784d91975016602c8bb3053e00f44a2429f853e016415085470c52301a14fc059176600f4147c4b31275016602c848f1236016425f8f8880b308e42538059091e252414f8f1a80b312fc02c848f064a256c2f2829f120624542b2841b0c921d6c37a85510e3d0996258891a847712fc26589808473065c0ae41c5864e21120cbc4bf099624d20aec949096624fa02cc48f007a0574253803d00b1057614f8959128a12ec488405992b20164265899280b312c449d403d80b200f427184e50b3612443b040518f46252201ec0510ca6166c02c8051068a124466080fb0b3601640288345092217bc01e8cc102d2057201eccc101ba00f47a04051891e05a4147848f00a1057611c819680a301642cd84ab088e071431086710c26120c028849109260a841f08547068e3abc0ae8360838b0994255844700b23c64631816902be07120c9c1930476107c4ae42a1888e3c32132c59b1d12016212cc25904ca1552143c199164d016614385db0a960164329848f01f905e67b58e6a80b305a42cd82870c4e0f447b382a709c6150c59b862f02ee05e45318a43146a282c4f089bb00b10a1e0b982868327108c11d407f80fe064a143c1690c4a0a1c249848f054212ac31e8f388543190479c42878c5201a2045c28706720624045423988e608e472f429f8e5e12aa147ccd7095508be11789fd0336286a0cbc197114d000e0638002851b) (q (ReplayFast.packedGroup 6 0x103c3e942db82c23d2a16ac60b0cd236e2168c4470c82183c1f842cf989e060c60c42af8e920aba160c4d908910a2e2fa86a101b509be103832b05160c120bbc17705b909b62f6860480c70b5c13682cf1bd60b0403182d107b6190470083a705fe0c9c1b04063859e0f6c03182c112ae028c400889b1bd60c94320826d094a16544918e5d0bda0b4466b8e011ade09bc13b81530d02254c071823d0af61f6c0dd81cb129d0b4625c8372859f018c25e891285832ecc136c4bf1ef9084613783a101de3bba082c4a5119d018e082832904223dec0318bb311b5018e36481050652018c46684a5119e34f43ad87590e2e1bf416b826d074e14441b9845711ad09b637c88d880c7156408285e700c62912082c89b110e09b45d9888711360414136cf33042312fc16b4105848e224c25282d71132226c2ac888f0c8e1d6c38b810504e62232082c89b1132156416b888f0c8e1d6c37a826d048e224c32087991bd60f6c2ca86c908460aec16087db042218cc082825f09722242160cf55112d09b616b8899048e224c320889b1bd60834364826d074a29143ad84290e2e09cc44683db0b2a1f6c44b8e6b09d909b6795824789660b5a0d4cd831baa184c07e413f985a0f2c3148d6c824f036426140f381e6360a040c1271876020409f8bdd032a304a09fc12702c230ea097c2bd048e1b62096cdfb0dd9035e3078631150211ba040c08102c2304a040c13b10260bcc7198ca11682035c56c8081025a1a2473086d11932087c0b9826d028104b60b68b9b14ae3a7c0d48c8f025e1a5c09f812c835b356c352413f94ae3b9428482c1191e06b4636412d82e6324a093c12703122f72093c12d0306304c0b180f31a1e323c65184d7024e04fc167816715b10b3e5cd80c3034a1a3473c84511e6e0dfc636413f9736323c15e8169192504b609f81830d7a304a093c127025a2f746898b9a800315bc000420184021802060c2371c3e190c31b80c11a8216541b442cd89b2135c6554151856a054468542c9996e136462642bf81fa048215dc37b1cda0fac1e982af882e20dc20642a3868a00520bfc60f02fd05de0bb82e0852f129c47b42938c1e17cc22080da850f3cb41ff427b8f822004195877081c7084417c405f81c6017a138c567076909767ad88de80ab313c0c48bf2808b015402242598652224a121c6371ea600b2120c4e11b2a1a12119cee1116d08c619b85828077053c2f282a90652192401d87530a6a36ca115c70702f100060008466844f0004168422580020b22060c001018107e600082ce83e7000412c40ff800203fa0f8c0011c4902b600080ac83df000440241e380020d3a0ecc0010d7107460008352839b000411541ad800207e20d4c0010481060600085ea82ff0004585417980023ce20b7c0010701052600086b6828b000435a4143800236f209bc00104e104ce000850082570004205411380021002088c0010599041e0008e5a81fb000471140f7800203da07cc0011c5903b6000874281c300042aa40db8002178206cc0010c8617cc3c2879f027a3ce2066c59505450316013802b07be18ca04ec3db1db102661ad8e08810f062c5ef4083835a06e203bc3ab10850116022822503122ed2031cd191db901560c78224809301240cd818f03462c42024c049050e3002024c183031a2c5a022c1830695010e0708384807f0aac186403589223bfa017c12f010d00862f48098803b17a43b7401381f20082005c5670bed001619585d4800300040318004800300140008e3500160014000845900ee38ca005c00501be000600586c7000a00040a48d49000a05c40b6854d0bba138c29d84e9048618bc67f81d1003a02746f5400180161774009800502da33fc2ed85c700020dec7a18e63010500762ee8cff066200041bd8a4913b628b44d78a69057e2962009c0050d7601d4674400b82e600160028629007e002c2ee801d19fe004c023804902c605fa00ec013000a00740178461022500be0178df1001605bc009804703b200fc4e7879d0f521e6c017816f08362a32009c02f001600141e88f61007e004c2ee8cff05ba05143924013805e37c42e3800b02de00fc29d8657000a139427484e70026125c249814509563d140828034802700bc6f885c7001607fc0b7800507a23d8401f853b0cae150c28f8013052e0a4c06c80b903b23da47ac89c5008a010c2308163027205fa021c055139e11443638deb142e276c52c8a2d008607ac119402f800a18a4017409d85aa00042ee84e309d233fc0e889cf095239aa041c4e3020d00be017803f0a76171c32b80050c5e00042a685dd09c614ec274846102c60c840ba82431ad20b746f58a2d149226bc111830280ab13a427384ab020a05ea017c03f000a00042ee84e30c5e33fc73189cf005e39aa022c00107660ee4541403f82ee00fc0b780050c52002c23685dd05c200042718045095205e2022c00b08da00bc2a585db01f9010e096813313b100fe00580050c52010c0b4803e8087150c271853b09ca08c40fd85b51ebd00fe00580050c5200fc27284e700b23d1401ac035000228945468a3513c2282c53181eb05c6229201fc00b000a18a41e885430a7616d43138059093200be22885cf0bb617742e381cd13c2298c7b580ec801718bc002c00502c6002a002c005025605a4005c00509c6) (ReplayFast.packedGroup 6 0x3b9444182b902e211447808ae301ae183c06380dd1cfe05046b6851b00f506b62028cb281ef319453780f6834b11447368f008227329c0f5811282d7313409a81ad0349044e0b58c768193060c0b38c16817b29bc06580c9017a32dc6498b4d1bd208b411b811282d7329c53781e703da322c0e68c9281bb32dc571814701ba1b9c10082c102d632cc6588cb907d210540b68ba28387058460b41b3876e0eec659836f1961065e2cd876681c30dbc2018de11bbe142c0d987d101c1064e4158b7e82df24a4268894882cb04940188041076e381a087c10f03320654586410f962e067c5da410b8d7a3b3a082c13306c900860de83ad09e61c8c0a686f70e020082059c445056a036a00ac0b3067e005449040b3804e02cc060c91904ca2492059c8410b3619a414a829b05c6219a033c31500cd01d603a8669198501d646e88d5198619b403a88d111b602cc06088cd094a233c080cd3d04a21d6a060c0b311b604141d388d91a7a1d6c38b86f8816712cc469407d888e3c64005407589722352013c3450182129c2ba82f30326009c0858175008605940fe40278aea0d14060819302ea010c17984a70386183c01381fc808708347684027818215d40c9810b02ea043c0cb85f909520d140b7802700fa152402181c304be0e841c98ef700ea0402021c1c9185a146c11e8e6d0086094c059407d818215d40c98175068a18f4122822700fa070e17984a7098505be31e85750182064c085806102c605d40cb8345005a09ec0b78ea083270bcc2538193098507062c88e54832703041a281cf01e207040e481bb09f20a8c2cd82f30952070c47981f31186259c2f481ff0c0e25a40fb895d032615fc0e541ff818212a40e188f3094e0bcc0f98963087e18e41a281cf01e207244b385e90546155c26f8cff054a06ec377871b0f5507ce0e188f9018212a40e188f3094e0d1415181cf046203c40e481f3037622cc2ab84b111c63b843b284290f5507ce265895e838703042538345039e03c40e481c303e607fc258893683ff132c4c841f38546070c0608345039e03c40e081bb046213e425384a903e6246c46a8daf0e8a1c6c6628d271dc20adc46481f782ca25d20f9c1f3096224620f9c4230afa17a40e541c385e612a449282a3068a12a406084a705e6073c11880f1037607240e1893f0ab606ec0f941c391de26540a781c283e700744a841cf818215d431585f8832f03041a281c7032e0bec07841978182071c1a2817503fe08f2060c2f301810596030853282ab129c0fe40c1894e065c15182f702ca083c25383450aea18f406082e505be35f418d832102aa059c17e81f704c607cc0e7802b07c6130c2cd8d2507060e6216fc16501820b0e0fd8e0281830bdc10784a7068a15d470c824502ce0cf40a880c103f9070e48d899709e625920b2c94912060c0c31c82f7054612a40b2831b054a144444e89251182255421f85ed09c215ec30382df0b81059644e82a30846129c0fe82f7041e054429982c300c2070c0b242f785ee0bcc18182f305ee12cc4a442f3868a0bca189c4df06fa1dcc29b42c38546166c1a2857505860cb46db4165868a15d40b282450c5605d405042f7894e0bdc26588f7054624d4119830d8eca1c5c71d42f7894e234c25888d485470bdc1518944860b13545c042cd859a310c26a8c4085ef0a8c17b4303894e24fa17cc4a712110bde6e6834505e612c44ac42f38cd20592173c13b1c6503fe06a80fe85bf108c3f3425b8416096a145c2ab0609002e005828a8183002c06040e38016038a121c00b0485031600580c4819b002c06640b3801602ca094c00b02510b76005845a8583002c24342b180160cd213fc00b085509f600583e08293002c0a441458016051210dc00b0435096e005825a82b7002c0ad427b80161a5210ec00b0d0d048e0058682812b002c33f407d8016193a033c00b0c950186005863680af002c319402d801600b2026c00b00f9012e26c8c9e808f0b0461b401f83122c9a00dc5570ced002e00587eb05ce129c179400b90020b7400d800b0f321fd42f387cd0f6a0b9c1ad8756803701840338513009a164421b400b8246006c00582e705ba0184025804700ce0d2402b827d05be166421b400b803e15e400d812305ce0b7420c88010f821ed400586030ee21ca43b287630e2e19cc04a827f0b5234dc3fd40958682087200fc01b02460b9c40087b5009a1fd400f8d2706821d8c3398095043b38dc3f887e30f990256173804d0fea196416e804b008e0ce404a836504f902563da804b06c632343c6401b8f6a0b9c00d820b0a921e346978765009a345428187f4809b01340258d988037006c3da812305ce007e13d87710f821acc3fa401b8036007c09180950439048e09182e7055a342c68282150562129440087710f1a1f642b386470ea6331469787b485e712c43f2412382460ac617384cb097e206a091c2dd00c2019c25084310562048a173c80705e619b417342f385ba018403388070e9a10c2173c12305b90b8e140808085c3058c04442df8096011c2c6827c85bb011c026840f0fa60b7416f84bd1036120c267881485bf12bc3f542dd85be0b7417084af10490b8616f84c705b90b7e16e82df05c212ec40f42e187e612ec25a881885bf0b74412881b07e6133440a40958c1a025216ec047009a)))) (q (q (ReplayFast.packedGroup 6 0x44411480f3020504562b4841d14a20ea2079c027052a129c33480f2822312cc08841138bf214e4641411181ea24a402586550992242a025c4cb1291011e02384d7009503d607a84a7098a24d207ac4a7002a03d4256889281eb12a42568343094e246447b8485087a03d46708433126d03d625384b70cd224fa073c0bf11c90386013883081930a141994053915a056404a40218c1a032200ac4a9020619a4305802701ce0054010810f094e19940708844804312cc088401d895e20fa00ac1110206009c00e8015095e3cf441f401d8206129c334801d0102009c469829504520f6200ec027094e234c14a8229053500560738111020619a400a8d6b11fa247c00e894a802b18e4081801511e6232c2f6843f052a218c02988b2802b18e424d80e70222040c1bc856907ae03d419f8295002a008443785ed087e22ec1028229129a160412040f591ae007446740e78222040c33480270a32144467084a7067e03d446d88d31072232c46c855d084618e41eb80bf0af608141408ea901cd03d6081811101ea3cf401385191096040c3348ce1007a129c422816906f210bc0a7837081eb129c08880f5096623da07ac11109660aa431d81030cd2338419f8325094e009c30585110a32044449c8919127613842bd85ed084600f416a82f102260f5448486550cca249c1a4826d0daa03d2089c569040e0aa431d8e910e6214dc360873d0dee0b142d1822307dd04460818669004e211c47c891b0ad2129c49a8111128214642888ce1128a250c19f84e10af6235410387108223129c49a810311f2009c4238379037a0084279833f029e2352081c11102063c7a088c4cb1292040e2538102821f129c49b4103896612fc49f40ff82de12e425f893281ef1d3c38c801a81eb0714469400f801e2f04591819d187d03ce14d83d9010100de1fd803681db0d4445840178b2e36a400b40e981a23a8c08e40c38342063c5e540bf80ea218205ec007112502e6127845c810f07d40d1818f1641003e0078185010d027e04f8b15031a2ffa04fc19903062c8a048cddd052237a200ec1bd0039023e04a8d0a811b11040c04041842e076409b82788073043c0d081a303362c02017cb7118221154606400982e200240ac821a8013083c0618f17000619c409384aa8007182c03781d500de1984107823d1b6a030c78b80e9064234c43558643043e02fc286862903f608d411280bd0602127c0b181610956052c2288129017203b4077809f00ba000c020800903da00e4210802f0122110c4cd8c4a805f07b40174009859a02340c48ab917c62f940048be0811b023422181bf1781010608680411d9630ba020c2bd02121a6c36f880280070174001808f0849000e04f804116d62a8c0018b68808301040c4844317060c144cd40ed9d9e0a3402d803901d72bdc0c6818915e502fe107823d1b6a03a4190816100de1984107823d1b6a02fc0618f1701d20c84698864303f6089429182ff07063d941e286bd1a3e103424f816309561144767828d00b600e41c4843a81d30ab416140e78e76168a070c3491e41037e05a858b01d9037615582090b0a074c281873305de1cb40c8825681af18ec1c8407d8c8201f206ac63b0ef9032e1088cd6819300ac0e040c78c7e06a2061c64305f902f62eb80bc803b158400e40b38c8602ca05ec5c903dd026e079831d056a360a03dc11b023e112c07a8180809b166c04d4031806202f40b0807b01ae2fc2018c0cb01ba031c65c84d5196e00c41d883b7035a3ada018c0c71972037426a8cb701aa135c626807b07362fc40618ba3024a00c402080c908a23c041e38267009a3adc736836b0cf60fd47ba8cb28193031c65c80dd09aa32dc40584d7189a01ec1cd8bf101be0fd42028407196611ec070839d072e045427f836b19620abc72b81950ad6032460b40e180f62fc40618ba301ce049409640df80f62fc475180d6809b0f1c0f08113028e013206ec0c71972038465980c3174601ec5f880df189a05f460b81b7030e32bc340808101ba059206fc1c301c232cc0638cb901862e8c07480df1e0201ec5f881650322044c1f38b4c81c303a406180c7034a037e0638cb900f62fc40618ba301ce0494537888302060ef41dd83b703661a4c65b8cb11966378434f84030232038464582eb05d232bc65380ff01be06da074c0c700f60e6a06ec1e503d2322c41a8c7681af065460b40c780f62fc40638d67019701ec77c40c980f62fc45378ea31ca6101c0e881a1195d031e0c48c4c818705b46268163182e01ec0be8bf080f701ec6268183182e030c24040bd817a3132061ca6f01ee035c659847708ea032c06184511e0204e407585f5022218c2061c07b189a032403d8c4d01ee32e426b813508ca032c65880d71966031c57180c3084e037465b40cb81ae32cc1b783bf01ee32e41c580e9196e0ef403d8c4d0196114426b816a81d3035c65980dd80f631341f6818d1699035e23280c701ee32e41db807b189a04d426b848b0e061bac1cb836b022a32c41ca8c5914de0f2c149838a817b030c05e8ae2818f031c03d8c4d0306120460b40c787ea01ec62680c71972135c781818309a6305c66a8c791291031e1fa847119660fdc1fe8cb705a62d3203dc16d01ee0b9c6ea81c319722e8c0988465196e0ef426a848b0e0a3594675870901d2) (q (ReplayFast.packedGroup 6 0x377409183211c3e022c2e58edb0b4200b46328d8a803b00741ec40178ed2003c305866710da165425e8864801f0924007829b002e0564305802302de04ca011c249001e0a6c00b86d31ea2371c0a8811b0676087c176828d0602058c0b6805d032203ac228832f0dba042200bc00f0492371c14d815102363d4470780fb0115003e0078249001202ec0118281002e2114124801d89660e3200bc017001e05cc10d401782c2003e05d80230502005c124860b001e197c00e803d00be0e34030806f096621140ad80fd05a212e4421406f8c86086c190810f0be6087406d406181760c94124813d0ab20e342c08489084639346d2405f8676083c01e800302ce0c8201ec01d0046003c00b865f04920acc18b830f056a018402f80031bba00f202fc0170cbe0acc15a8061062e177c7a5830f01760a041248845007a37740bd8d130176043c262879f00ed00f604587ff0825007605d8023001e0a04124803d062e0c3c10d805f003a086c15a80031bba022c689812108c6043a02fc0ed121500f605d80230502003c02f803d003a342c0b3800280bf211c48588ad01d900f605d8281062200f46858846807b0c4405d82811a16007625e883e801f09fc30588a90176008c1408249003a003c19d806f1b1900761c6801d1089003e124800f00e2353a007c03d0046017c0074071856608646cf400f807a022400781690171003e01e80230312005c05d828305c2064c092812f0c56003a02fc05f030e062c1258b04807b092430580830089008e00b8023007a187c063403d804605cc00b80ab004609240048629005f00bc01bcbd50152067c0ca80711672347c604402f8c1601940b082dd043612cc25c82d90251008e00b807b01560924011806b00b60c440778ddd000604340328629008d008e00b807b0492190c05d8d13005e37740d5802302f60c3c01e8293006e11d411240379dce043a017cd13002e182c321802f0c5217cc043817901661c8404687fd056609a43b380cc805f344c00b807b0c16190c05d807f061e00f41888087012e011c01b891b020e2a04017818302aa30e204bc09708ea10bc7a5810e812f1d9c3a840878c3e0afa01bc40f006d01fe0b6821b021d00de0238037121501ee03f808700fe0924305807b012e020e4548cd480f7008c7008083016a172c038807a8047047c0908071004501fe124807f01a205cc6c8407f82c201fc0b9809a815702ec0038029021d02a65ea810d033e363a00bc74d002e02a448584cf125102a600b874d0151005e3a680bb01b2005c0a380ab097a22d20a3cd6b097a243a055c5030e4e19cc25e81191e92241200bcd9d0c1619842a485391ad61d341a482490176242c4a188b90156074c12a838d0676005c0ef842f02be2cd2089c015028d007e0d0801e80af127c02b40dd86ae0372069c2a7020502ee05d84b3128902ee49d84a51242034c46d80bb125e044c4a284b3097e12f449d89591222335c700814d06921cdc4258e0106921edc66b814d0c26114408988ff0786226403e813f0791034e4a28f05051d02ee25c89448077053c01d8329055214ac294830b1a9a3afa004c33b0011012630986670b2e38040248cd501a501be77d86290c26199c024859702ce01bc6e38e0f0d7a02ea069c199188e068c59240179bea005c069806e8333063c6664191851a3b3c15e80ea83132f441268b0c81db132449a40bb9abe38043098efc816302ec076885e8047008c05841858d7a22043b383588187182c1b088a880ab030c02a418182c23bc2014c159005105f6785814d094a355c2f2891a82e30a64411416f8562043a004cf51001105b60ac810e828f051c449416b8f2e29120b2c1bb0b75005e00b806e82ab3b345bc406580ca040a041c08319aa0c8a0a4c6f91a321f8a05bc6c90269007e0cf801e8107085405b4063800e043a014c3370435009601280290105005600a8062828f00541234141802a0b5a053c015014d028e00a80a2827b00544c24139802a253a09bc015109904d600a89008263005445f412d802a21c2094c015130d049e00a8952823b00544c64119802a244a08ac01512b5044e00a89568223005444d410f802a12aa07ec0150aed033e00a8922815312f425c890681230b3c0c7819b1809021600a86708093005402480451a2605ec6ee831f021e08bc1c780850ce20b3a042c0cf010a377404880fd0426075c69980a919ce3c9a07ec091019e37d40428ddd022209ac054856f047e05241ee849d01f904466ee8e451bd1043e02480451a2605ec4f68eae820700544a340f5802a24f2079c01504ba256a070c0151261009e09e8178802b0054079802701c103ce0798669020503ce0898102804f009c25384a9123612cc48c40278222009c2b6866f0bf2129c00a8892804f0444253893b022203cc78f80f5004e129c08783d9124e23dc4698423040e047408a8909023224fc3f38765046504762538655127e0c342538655046624fa087c11101e63c7c07a84a7021e0a5c49388d30caa24fc2be85a50e763314119410f822203cc78f84a7022a043c47b4115894e15fc484410f885e129c013811d05360be400a88d31126081c1a1811502aa043c3348ce0823b129c48484a7023a081c469411d894e0a1c0aa811987aa157425380750cd2005431d83131126043c2b885f881e7) (ReplayFast.packedGroup 6 0xcc01b8485150d00ee315860b0036098409f8163121a0594078402f80221564323875b0e2e1bd421487590012165403f860b005e097c03e402f802217942ac874f0b3e14b42bd8581017e00bc21e80d7097222e2017c92b0a2224b2015c01b002219443ad87170012156401580bf0b02167a015c60b003600443288753086a1d6c38b80090c8200bc74b81970e9622a40388349005605347a58cd70b9207c41a3808a805f006c0088559001219443ad8717005e14b42cf402f804e182c00d80110ca200bc1a488a9006e111c778818100921284786402f804e006c00886510ea610d43ad8717085200242ac802f0b2a0f6c206802b029a3d2c66b80c51cfa1d3c2cf851100ae14bc2db8896805715640158308805f00443288753086a002401b802f029a0c6445a40378eb200442f28907087a035c45a402f802219443ad87170ab2098444685b7005714bc2cf40278032129400d8641004e0f542bf80110ab218d448d89250006233c0b582730b72178c1d2873b0cf2035448e820710ce02244204019894a006c00c80270976246a013c1010021006625280191236241401384b7122d009e32c805b19ae3c247328365010a015200cc659003600442f28d3d0ea6331400c802700560e9c1c78289007900ae45a8ee11199009e78480991169006632c80fe8023040c00884bf0229004632c80030021004e043889280230454081801109720382008c011006e009c0318011006e009c00c80a300250066015829d021d004e01387b70c7e004c3118018802718fc087879f052617cc00980c7182a060c620402b80e2065c03b804d0216027a013c7b70c2600242238cd71cca0f6c315808f1e1a0e8403e8015194a01340174019804e1e7c0874011806e00ac004803b05e20d8466b816302d2054c0a687b704ee39941d384a5088e0d24309863f003601d40a2863b019e049c098808f01ee13842bd83a1027201f42f88573002a04440278137063200640508011040e1b5c1f28347031a0882015c02b020500ee7008037823212f4081402b896603d200dc01b0269003e1a0800e80370104465801b107a00ac47985e50cb622ca015c8f9096600aa00dc01b00da23da00dc01b094a22cc02088cb11160114479803b11ee23e42f38559069a12e46b188f5029a111c7a584bd11e1006e020806711f6011400388f300da23dc459801b006e23f2036c4b311f100de02288f91e9212e43ad88f50e2e0e9c13988f08037011401b89030082232c303853111ee00247a48d190035019e01b89030c7e232c459851111fa03740448862808b00dc0308902808300dc481800300c100de25f88f88057129447b400f8416005c007823f038e35c402381dd06ca019a012c02b0049002603080030c821064020859507b63d1c72e80810c22357c6b583a3006e3d2c78c8f0d00161a040b3851101360b0c11e800903c500de0308003083201042528081008a127c02b8015074e14446af834901860924046806d006e040c29380ae80db108c25c88f480af0f6c7a380610a1635ac31585110bbe1654001864102ee025c0dc80ad00ae01b40614097801235a40d784108103020402080970b861d2c2e5809b8c82089204bc041012e026c2e9874b013a18a40308041000610642ca8e5d1e96059c04d85d311521a041ed8f0d02a63c6412181b1047a029c16d8349054a379c0d58249002a1084073817d0205027602080970136174c3a584190b2a39747a588a90d020d241528061000612940b1814d07b63c3416d803309020274315814b002a02a42ce80a311aa0e946ab409d80c200cc0018419084602dc210409b8c82182c06d40978c16018400180410832165472e80811e96058c1ed8f0d1e323d1c32088a90e96002c1cf862b03c603c427b80968103010420c83db1e8e111c2268e7c80f305346b140459236108c479404182be018201ec955013222f201cc329022500de01b88f4805f00bc61e40379316279408e402f831a2d0a011c039008a00dc06880b31dea069c02d8079007a187c30b8047004600bc04d85d701020104451809d08f61024358409d8bbe175c1bb809d0149026e04d8ec9098500de059805b006d02ce0598c19032a2fca059c19b0f26306204dcf4b01d1007e04d801f161a06345e240ab802a00c2052c6e9021d026e00f818f03462c0a04bc1fb01c9025620b80ef0819023e2238f231c8d023605f88ca8113165c12d4087927e234c3c588b68007166c00140858b360612041c1710175020606f80ba80ff166c15d4001800202ea03dc45f017501de2cd81b480e3166c40e406f859602ea035c1f90175019e72280ba80cb050c05d4061976602ea02fc1db0175017628c80ba80b7166c04240478a2602ea01ec5af017500de2d680ba805f16ac05d40238b4e02ea00ec58b0175005e2b780ba801f0a4405d40098b3603f2001c0090006003c43584b310d900261af801680071da40ac8003011e0a6a001c00302b2023c0078769105a003c3b4886d025a218c001802910ba0564252809510ce09d425c886f05a221a2001c769021e000c00e80bb010218a400380170012008c0b9802e804701ac02d816901de00dc02380648013182c2f980b30c86344c090811b053a1ecc14980670f5e1d9c23184f5056604ac0664003821e0cec0a8820f000600240b380a502ea))) (q (ReplayFast.packedGroup 5 0x1c1c74039800e255201bc007118100d600383668067001c46f402f800e24ca015c0070229009e003889c8047001c427401f800e254200ec00712490056003801502c205cc00e802303fa001c10d8364802b001c00e8027000600141ac802b005e007c011827f199205a40b18cc700f601741648073010618bc0498014805f00ac252801d003205b4034402b803a043c3cf8010803b009c001805f0056058417a813b00de00bc087801d094500be2f981788057009c00283590006017c07c4027804e00ac1e68e3500b22a4c0178d13110205ea017c02b079a3adc0138059091e38d4307808b003e0a34003810f02da111c08280148057009c001802f006a00aa017c889004e183c001805f02f2172423c83c10c1e000c2e485f50be611e4017804706e900be08782a1094605b4055402b808e1caa013c0070191007632085c90ba2111c0f84019800e0d92009c0070471003e00389148017001c43940058026001c30a80070206001444a85e71292129448d800f0016014c13880d30a2234a44a1400f800e252430188b88017001c002889511aa0aa40a081030bce14944a44005800e002c77988d50bea2524081800306aa129448d85e5001a05fc00782a5000a211a006c00701fd002e003894900161344494400b800e252400986410006111c006860f04fa134c485801d19ae002c1d08094801b001c4a4886d06ba040c44a8019001a235200cc007002625247848f1a802724d4003804a8017127c0ab800a8023000c03084c28013000c02e400780c2000e008801b0026000c00c80070012009c0158039112a053c2f38d450ea61c3421a8307069a22e2015c0270026000c46a4027896600260048935002600440048019017a179c003800311a6096400d88b7148a1d4c21a8559069a00bc1454013802600240ae40138056002400880270026004401580270962225445c8051083d009e0138009000e08ea015c027001200ac00380c0805700ac0138925001224fc262893300b60362015c011001200ac2f384cb112500ae0088009058e132c45b402788a2006608780098032009c004800302b2252448a8cd7097224ca004c0270032129400d80110012252448a89251e921d6c3ac87170dfa00ac37c8954805724944a483a71266115c28889508013009c2528009120a0f6c2ca88cf1236190400d80111d5e0d2401583a719ae247c0a98149123a0b44152826f10820c9c3ed80cb01c500be297816a80571294004891b0972245a004c027003612940158015005e0044466832b107e3a5c2ac8647064a00240198a8b1e1e00da019c02712163a5c0088559094a191c004803b120e) (q (ReplayFast.packedGroup 3 0x190401580290066006c52287590ea61b0c21a80370556196c011800100d60d040328017040613e4005802d007e00840a6803919ae045c017400d801e002400d8003005600142b28a450eb61bd42528ead003a0df402e801e801300ac2f284a50039001e00a8009003200440038cd71e9602cc048844f1c9d001e001800900220f6c320800d00ca00140b48031097e001a006c009002200140588035001a399466b845301de0a7a004c011094a001425f8f09003600240124011821e004400185f300be183c115879e804b007401585650c8e1d6437e802f08ae007a00bc0030682005c02181750049001e00380f28077) (ReplayFast.packedGroup 1 0x5097e004c004801b005615940008027001a000c7848cd7006600ec03c4003800a12e40174001800600341ed80070c56))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20591 : (runProg 6 (evenMask 217) (s20591,get4 s20591 0) p20591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h91 h96 h102 h110 h112 h116 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u46 := (R u110 Z2348 110)
  have u111 := (R u47 Z2401 47)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s20591 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4464 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u68 Z1016 68) 116),Z6254,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z2007,Z7298,Z2007,Z2007⟩,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z176 1),(R (R Z5320 u91 91) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1186,(R Z6628 u64 64),Z1186,Z1186⟩,⟨(R Z2240 u111 111),Z7568,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3355⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5596 u32 32) u96 96) u102 102),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1447,Z6901,Z1447,Z1447⟩,(R Z2634 u52 52),Z3713⟩,⟨⟨(R u15 Z708 15),(R Z5761 u112 112),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1735,Z7076,Z1735,Z1735⟩,(R u53 Z2810 53),(R Z4164 u112 112)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4650 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1087,Z6326,Z1087,Z1087⟩,⟨Z2042,Z7400,Z2042,Z2042⟩,(R u124 Z3090 124)⟩,⟨⟨(R Z254 u14 14),(R (R Z5356 u102 102) u112 112),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1233 u96 96),(R Z6730 u64 64),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u110 Z2330 110),(R Z7677 u64 64),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3430⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5613 u32 32) u96 96),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1498,Z6934,Z1498,Z1498⟩,(R u124 (R u116 Z2710 116) 124),Z3780⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z5962,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨Z1802,Z7131,Z1802,Z1802⟩,(R (R Z2881 u52 52) u64 64),Z4275⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5117 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1125,Z6426,Z1125,Z1125⟩,⟨(R u121 Z2112 121),Z7438,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1305,Z6781,Z1305,Z1305⟩,(R u47 Z2412 47),Z3568⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u78 Z1543 78),(R Z6981 u64 64),(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u117 Z2741 117),Z3830⟩,⟨⟨Z895,Z6038,Z895,Z895⟩,⟨(R u68 Z1851 68),Z7191,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2929 57),(R (R Z4372 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5222 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1162,Z6514,Z1162,Z1162⟩,⟨(R u110 Z2175 110),(R Z7482 u64 64),(R u110 Z2175 110),(R u110 Z2175 110)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u68 Z379 68),(R Z5521 u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1338,(R Z6838 u64 64),Z1338,Z1338⟩,(R u57 (R u53 Z2518 53) 57),Z3613⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z5683 u102 102),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z7040,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,(R u53 Z2759 53),Z3881⟩,⟨⟨Z970,(R Z6166 u64 64),Z970,Z970⟩,⟨(R u117 Z1917 117),Z7240,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2945 121),(R (R Z4437 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4487 u102 102) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),Z6274,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2016,Z7333,Z2016,Z2016⟩,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z207 65),(R Z5333 u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1203 u32 32),Z6654,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2266 u60 60),Z7588,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3375⟩,⟨⟨(R Z466 u14 14),(R (R Z5600 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1471,Z6906,Z1471,Z1471⟩,(R u116 Z2648 116),Z3729⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z5795,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1746,Z7089,Z1746,Z1746⟩,(R u117 Z2834 117),Z4198⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5058 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1101,Z6354,Z1101,Z1101⟩,⟨Z2055,Z7411,Z2055,Z2055⟩,(R u124 (R u116 Z3095 116) 124)⟩,⟨⟨(R Z277 u102 102),(R Z5397 u112 112),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u57 Z1242 57),Z6736,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u110 (R u78 Z2393 78) 110),(R Z7704 u64 64),(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,Z3493⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1507,Z6940,Z1507,Z1507⟩,(R u53 Z2724 53),Z3787⟩,⟨⟨Z811,Z5978,Z811,Z811⟩,⟨Z1813,(R Z7151 u64 64),Z1813,Z1813⟩,Z2895,(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5121 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,Z6454,Z1129,Z1129⟩,⟨(R u121 Z2123 121),Z7447,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z351 4),(R (R Z5489 u91 91) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1315,Z6801,Z1315,Z1315⟩,(R u47 (R u15 Z2416 15) 47),Z3581⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1553,(R Z6991 u64 64),Z1553,Z1553⟩,(R u117 Z2745 117),Z3839⟩,⟨⟨Z908,Z6070,Z908,Z908⟩,⟨(R u68 Z1859 68),Z7197,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2933 121),(R (R (R Z4421 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5238 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1166,Z6546,Z1166,Z1166⟩,⟨(R u47 Z2196 47),Z7503,(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u1 Z392 1),(R Z5535 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1349,Z6863,Z1349,Z1349⟩,(R u121 (R u117 Z2551 117) 121),Z3641⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z5701 u102 102),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z7045,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,(R u53 Z2763 53),Z3935⟩,⟨⟨(R u4 Z982 4),Z6182,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1937,Z7249,Z1937,Z1937⟩,(R u57 Z2954 57),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4574,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1059 117),Z6298,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2026,Z7338,Z2026,Z2026⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z214 65),(R (R Z5343 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1212,(R Z6686 u64 64),Z1212,Z1212⟩,⟨(R u124 Z2276 124),Z7643,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3382⟩,⟨⟨(R u78 Z485 78),(R (R Z5604 u32 32) u96 96),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1476,Z6917,Z1476,Z1476⟩,(R u124 (R u116 Z2694 116) 124),Z3738⟩,⟨⟨(R u15 Z716 15),(R Z5817 u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1763 u102 102),Z7101,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u117 Z2844 117),Z4220⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5075 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1113,Z6378,Z1113,Z1113⟩,⟨(R (R Z2078 u102 102) u112 112),Z7424,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,(R u124 Z3101 124)⟩,⟨⟨(R Z328 u79 79),(R (R (R Z5418 u32 32) u91 91) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1271 121),Z6742,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u47 Z2404 47),(R Z7747 u64 64),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3531⟩,⟨⟨(R u4 Z561 4),(R (R Z5623 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1525 u14 14),(R Z6958 u64 64),(R Z1525 u14 14),(R Z1525 u14 14)⟩,(R u53 Z2731 53),Z3803⟩,⟨⟨(R u65 Z845 65),Z5994,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z7177,Z1818,Z1818⟩,(R u116 Z2904 116),(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z5136 u102 102),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1146,Z6471,Z1146,Z1146⟩,⟨Z2136,Z7462,Z2136,Z2136⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u68 Z365 68),(R (R Z5512 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1322,Z6821,Z1322,Z1322⟩,(R u47 (R u15 Z2420 15) 47),Z3589⟩,⟨⟨(R u78 Z631 78),(R (R Z5642 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u15 Z1567 15),(R Z7015 u64 64),(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u117 Z2750 117),Z3868⟩,⟨⟨Z915,(R Z6100 u64 64),Z915,Z915⟩,⟨(R u116 (R u68 Z1864 68) 116),Z7218,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,(R u121 Z2937 121),(R (R Z4426 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5245 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1174,Z6570,Z1174,Z1174⟩,⟨Z2224,Z7516,Z2224,Z2224⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5587 u32 32) u96 96) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R Z6877 u64 64),Z1394,Z1394⟩,(R Z2583 u52 52),Z3651⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z5718 u112 112),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u65 Z1692 65),Z7056,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2784 117),(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R u68 Z1002 68),Z6198,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1949 u46 46),(R Z7256 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u124 (R u121 Z2974 121) 124),(R (R Z4448 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1067 117),Z6314,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,(R Z7369 u64 64),Z2030,Z2030⟩,(R u124 (R u116 Z3086 116) 124)⟩,⟨⟨Z228,(R (R Z5348 u32 32) u96 96),Z228,Z228⟩,⟨Z1224,Z6717,Z1224,Z1224⟩,⟨(R Z2290 u112 112),(R Z7666 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3417⟩,⟨⟨Z517,(R (R Z5609 u32 32) u96 96),Z517,Z517⟩,⟨Z1487,Z6926,Z1487,Z1487⟩,(R u124 (R u116 Z2703 116) 124),Z3763⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z5849 u112 112),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1788,Z7113,Z1788,Z1788⟩,(R u117 Z2848 117),(R (R Z4264 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5102 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1119,Z6410,Z1119,Z1119⟩,⟨(R (R Z2082 u102 102) u112 112),Z7429,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z334,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z334,Z334⟩,⟨Z1288,Z6753,Z1288,Z1288⟩,⟨(R u47 (R u15 Z2408 15) 47),(R Z7762 u64 64),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,Z3546⟩,⟨⟨(R u68 Z574 68),(R (R Z5627 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1533,Z6972,Z1533,Z1533⟩,(R u117 Z2737 117),Z3823⟩,⟨⟨Z859,Z6010,Z859,Z859⟩,⟨(R u4 Z1831 4),Z7183,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z2916 57),(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z5170,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1157,Z6494,Z1157,Z1157⟩,⟨(R Z2161 u46 46),Z7469,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3211⟩,⟨⟨(R u68 Z372 68),(R (R Z5516 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1330,(R Z6828 u64 64),Z1330,Z1330⟩,(R u47 Z2463 47),Z3595⟩,⟨⟨(R u78 Z635 78),(R (R Z5649 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1571,(R Z7030 u64 64),Z1571,Z1571⟩,(R u53 Z2755 53),Z3876⟩,⟨⟨(R Z964 u91 91),Z6126,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1909 117),Z7232,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2941 121),(R (R Z4432 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5261 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1179,Z6602,Z1179,Z1179⟩,⟨(R Z2236 u111 111),(R Z7538 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3341⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1420 u32 32) u60 60),Z6889,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,(R u116 Z2601 116),Z3690⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z5731,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1706,Z7070,Z1706,Z1706⟩,Z2806,Z4159⟩,⟨⟨(R u68 Z1010 68),(R Z6232 u64 64),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1984,(R Z7282 u64 64),Z1984,Z1984⟩,(R u121 Z2979 121),(R (R Z4454 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4465 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,Z6260,Z1023,Z1023⟩,⟨Z2009,Z7301,Z2009,Z2009⟩,(R u57 Z3012 57)⟩,⟨⟨(R u1 Z180 1),(R Z5321 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1189,Z6630,Z1189,Z1189⟩,⟨(R Z2241 u111 111),Z7579,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3357⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5597 u32 32) u96 96) u102 102),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1450,Z6902,Z1450,Z1450⟩,(R Z2635 u52 52),Z3725⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z5789 u112 112),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z1736,Z7077,Z1736,Z1736⟩,(R u53 Z2817 53),Z4166⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4652 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,Z6330,Z1088,Z1088⟩,⟨Z2044,Z7401,Z2044,Z2044⟩,(R u124 Z3091 124)⟩,⟨⟨(R u78 Z256 78),(R Z5366 u112 112),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1234 u96 96),Z6731,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2347 u111 111),(R Z7681 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3470⟩,⟨⟨Z546,(R (R Z5615 u32 32) u96 96),Z546,Z546⟩,⟨Z1499,Z6935,Z1499,Z1499⟩,(R u116 Z2715 116),Z3782⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z5966,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨Z1803,(R Z7136 u64 64),Z1803,Z1803⟩,(R Z2882 u52 52),Z4276⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5118 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1126,(R Z6446 u64 64),Z1126,Z1126⟩,⟨(R u121 Z2117 121),Z7439,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z345 4),(R (R Z5453 u91 91) u102 102),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1309,Z6787,Z1309,Z1309⟩,(R u47 Z2413 47),Z3575⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u78 Z1545 78),Z6982,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u117 Z2742 117),Z3833⟩,⟨⟨Z897,Z6042,Z897,Z897⟩,⟨(R u68 Z1853 68),Z7192,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2930 121),Z4382⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1163,(R Z6530 u64 64),Z1163,Z1163⟩,⟨Z2186,Z7491,Z2186,Z2186⟩,Z3259⟩,⟨⟨Z384,(R Z5524 u102 102),Z384,Z384⟩,⟨Z1339,(R Z6847 u64 64),Z1339,Z1339⟩,(R u121 (R u117 Z2538 117) 121),Z3620⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z5686 u102 102),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R (R Z1601 u91 91) u96 96),Z7041,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u53 Z2760 53),Z3882⟩,⟨⟨(R u4 Z973 4),(R Z6168 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1919 u102 102),Z7242,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u57 Z2951 57),(R (R Z4438 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4490 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1053 117),(R Z6290 u64 64),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2022,Z7334,Z2022,Z2022⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u65 Z208 65),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1208 u32 32),(R Z6669 u64 64),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2267 u60 60),(R Z7596 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3376⟩,⟨⟨(R u78 Z472 78),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1472,Z6907,Z1472,Z1472⟩,(R u116 Z2649 116),Z3732⟩,⟨⟨(R u15 Z713 15),(R Z5796 u112 112),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1760 u102 102),Z7095,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u117 Z2835 117),(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5059,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,Z6358,Z1103,Z1103⟩,⟨Z2056,Z7412,Z2056,Z2056⟩,(R u124 (R u116 Z3096 116) 124)⟩,⟨⟨(R u15 Z301 15),(R Z5398 u112 112),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u57 Z1248 57),Z6738,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),Z7718,(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,Z3495⟩,⟨⟨(R u4 Z555 4),(R (R Z5619 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1509,(R Z6945 u64 64),Z1509,Z1509⟩,(R u53 Z2725 53),Z3789⟩,⟨⟨(R u1 Z814 1),Z5982,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z7162 u64 64),Z1814,Z1814⟩,(R u116 Z2896 116),Z4290⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5123 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,Z6462,Z1134,Z1134⟩,⟨(R u121 Z2125 121),Z7448,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5509 u32 32) u96 96) u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1316,(R Z6805 u64 64),Z1316,Z1316⟩,(R u47 (R u15 Z2417 15) 47),Z3583⟩,⟨⟨Z595,(R (R Z5638 u32 32) u96 96),Z595,Z595⟩,⟨Z1564,Z6992,Z1564,Z1564⟩,(R u117 Z2747 117),Z3854⟩,⟨⟨Z911,Z6074,Z911,Z911⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z7201 u64 64),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u121 Z2934 121),(R (R (R Z4422 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5239 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1167,Z6550,Z1167,Z1167⟩,⟨Z2198,Z7506,Z2198,Z2198⟩,Z3292⟩,⟨⟨(R u65 Z415 65),Z5538,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z6864,Z1358,Z1358⟩,Z2560,Z3642⟩,⟨⟨(R u78 Z690 78),(R Z5703 u102 102),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1659,Z7047,Z1659,Z1659⟩,(R u117 Z2780 117),Z4127⟩,⟨⟨(R u4 Z984 4),Z6186,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1945 u46 46),Z7250,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2955 57),(R (R (R Z4444 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4594 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),Z6302,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2027 u111 111),(R Z7342 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z218 65),(R (R Z5344 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1215,(R Z6688 u64 64),Z1215,Z1215⟩,⟨(R u124 Z2278 124),(R Z7651 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3412⟩,⟨⟨Z490,(R (R Z5606 u32 32) u96 96),Z490,Z490⟩,⟨Z1479,Z6920,Z1479,Z1479⟩,(R u124 (R u116 Z2697 116) 124),Z3739⟩,⟨⟨(R u15 Z717 15),(R Z5819 u112 112),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1764 u102 102),Z7107,(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u117 Z2845 117),(R (R Z4261 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5076 u102 102),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,Z6382,Z1114,Z1114⟩,⟨(R Z2079 u102 102),Z7425,(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3105⟩,⟨⟨(R Z329 u79 79),(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1279 121),Z6743,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 (R u15 Z2405 15) 47),(R Z7753 u64 64),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,Z3539⟩,⟨⟨(R u4 Z563 4),(R (R Z5624 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1526 u14 14) u32 32),Z6961,(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,(R u53 Z2732 53),Z3805⟩,⟨⟨(R u65 Z849 65),Z5998,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1822 4),Z7178,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2905,(R (R (R Z4318 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5141 u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1151,Z6474,Z1151,Z1151⟩,⟨Z2145,Z7463,Z2145,Z2145⟩,(R u110 Z3200 110)⟩,⟨⟨(R u68 Z366 68),(R (R Z5513 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1325,Z6822,Z1325,Z1325⟩,(R u47 (R u15 Z2421 15) 47),Z3591⟩,⟨⟨(R u78 Z632 78),(R (R Z5645 u32 32) u96 96),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1568,Z7017,Z1568,Z1568⟩,(R u117 Z2751 117),Z3873⟩,⟨⟨Z935,Z6110,Z935,Z935⟩,⟨Z1871,Z7227,Z1871,Z1871⟩,(R u121 Z2938 121),(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5246 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1176,Z6578,Z1176,Z1176⟩,⟨Z2225,Z7517,Z2225,Z2225⟩,Z3331⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5588 u32 32) u96 96) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1415 u32 32),Z6884,(R Z1415 u32 32),(R Z1415 u32 32)⟩,Z2585,Z3674⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z5724,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u65 Z1694 65),Z7062,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2786 117),Z4150⟩,⟨⟨(R u68 Z1004 68),Z6202,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1950 u46 46),(R Z7264 u64 64),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u124 (R u121 Z2975 121) 124),(R (R Z4450 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4624 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),Z6316,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2032,(R Z7376 u64 64),Z2032,Z2032⟩,(R u124 (R u116 Z3087 116) 124)⟩,⟨⟨Z244,(R (R Z5350 u32 32) u96 96),Z244,Z244⟩,⟨(R Z1230 u96 96),Z6719,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2295,Z7667,Z2295,Z2295⟩,Z3418⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z5610 u32 32) u96 96) u112 112),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1495,Z6927,Z1495,Z1495⟩,(R u124 (R u116 Z2706 116) 124),Z3775⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R Z5950 u64 64),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1789,(R Z7117 u64 64),Z1789,Z1789⟩,Z2859,(R Z4268 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5114,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1121,Z6414,Z1121,Z1121⟩,⟨Z2083,(R Z7433 u64 64),Z2083,Z2083⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1299,Z6758,Z1299,Z1299⟩,⟨(R u47 Z2409 47),(R Z7786 u64 64),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3547⟩,⟨⟨(R u68 Z577 68),(R (R Z5628 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u78 Z1534 78),Z6973,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u117 Z2738 117),Z3826⟩,⟨⟨Z864,(R Z6026 u64 64),Z864,Z864⟩,⟨(R u4 Z1833 4),(R Z7187 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2918 57),(R Z4346 u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5176 u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1158,Z6498,Z1158,Z1158⟩,⟨(R u110 Z2163 110),(R Z7473 u64 64),(R u110 Z2163 110),(R u110 Z2163 110)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u68 Z373 68),(R (R Z5517 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1335,Z6829,Z1335,Z1335⟩,Z2472,Z3596⟩,⟨⟨Z644,(R (R Z5652 u32 32) u96 96),Z644,Z644⟩,⟨(R u15 Z1572 15),Z7037,(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u53 Z2756 53),Z3877⟩,⟨⟨Z966,Z6130,Z966,Z966⟩,⟨(R u117 Z1911 117),Z7233,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2942 121),(R (R Z4433 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5294 u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1180,Z6606,Z1180,Z1180⟩,⟨(R Z2237 u111 111),Z7540,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3351⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5592 u32 32) u96 96) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 Z1435 124),Z6892,(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u116 Z2602 116),Z3691⟩,⟨⟨(R u78 Z699 78),(R Z5732 u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1712,Z7071,Z1712,Z1712⟩,(R u53 Z2807 53),Z4160⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),Z6234,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u47 Z1986 47),(R Z7286 u64 64),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u121 Z2980 121),(R (R Z4456 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4466 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1027 53),Z6262,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2010,(R Z7306 u64 64),Z2010,Z2010⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z202 65),(R Z5323 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1195,(R Z6652 u64 64),Z1195,Z1195⟩,⟨Z2243,Z7581,Z2243,Z2243⟩,Z3359⟩,⟨⟨Z464,(R (R Z5598 u32 32) u96 96),Z464,Z464⟩,⟨Z1469,Z6904,Z1469,Z1469⟩,(R u116 Z2645 116),Z3726⟩,⟨⟨(R u15 Z710 15),Z5790,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1738,(R Z7081 u64 64),Z1738,Z1738⟩,(R u53 Z2819 53),Z4186⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4672 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1090,(R Z6346 u64 64),Z1090,Z1090⟩,⟨Z2047,Z7406,Z2047,Z2047⟩,(R u124 (R u116 Z3092 116) 124)⟩,⟨⟨(R u78 Z262 78),(R Z5375 u112 112),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1235,Z6732,Z1235,Z1235⟩,⟨(R u110 (R u78 Z2381 78) 110),Z7691,(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,Z3471⟩,⟨⟨(R u4 Z548 4),(R (R Z5616 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1500,Z6936,Z1500,Z1500⟩,(R u53 Z2721 53),Z3784⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5970,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1805,Z7139,Z1805,Z1805⟩,(R Z2883 u64 64),Z4282⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5119 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1127,(R Z6448 u64 64),Z1127,Z1127⟩,⟨(R u121 Z2119 121),(R Z7443 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3158⟩,⟨⟨(R u4 Z346 4),(R (R Z5457 u91 91) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1310,(R Z6792 u64 64),Z1310,Z1310⟩,(R u47 (R u15 Z2414 15) 47),Z3577⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u78 Z1546 78),Z6983,(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u117 Z2743 117),Z3835⟩,⟨⟨Z899,Z6050,Z899,Z899⟩,⟨(R u116 (R u68 Z1854 68) 116),Z7193,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,(R u121 Z2931 121),Z4390⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5236 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1164,(R Z6532 u64 64),Z1164,Z1164⟩,⟨Z2189,Z7492,Z2189,Z2189⟩,(R Z3260 u111 111)⟩,⟨⟨Z387,(R (R Z5525 u102 102) u112 112),Z387,Z387⟩,⟨Z1340,Z6851,Z1340,Z1340⟩,(R u121 (R u117 Z2544 117) 121),Z3635⟩,⟨⟨(R u78 Z686 78),(R (R Z5692 u102 102) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z7042,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,(R u53 Z2761 53),Z3884⟩,⟨⟨(R u4 Z976 4),Z6170,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1928,Z7243,Z1928,Z1928⟩,(R u57 Z2952 57),(R (R Z4440 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4520,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R Z6292 u64 64),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2024 u111 111),Z7335,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u65 Z212 65),(R (R Z5341 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1209,(R Z6670 u64 64),Z1209,Z1209⟩,⟨(R Z2268 u60 60),(R Z7604 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3378⟩,⟨⟨Z476,(R (R Z5602 u32 32) u96 96),Z476,Z476⟩,⟨Z1473,Z6908,Z1473,Z1473⟩,Z2665,Z3733⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z5800 u112 112),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R Z1761 u102 102),Z7096,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u117 Z2836 117),(R (R Z4204 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5060 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,Z6362,Z1105,Z1105⟩,⟨Z2066,(R Z7422 u64 64),Z2066,Z2066⟩,(R u124 Z3097 124)⟩,⟨⟨Z304,(R Z5399 u112 112),Z304,Z304⟩,⟨(R u121 Z1268 121),Z6739,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u47 Z2402 47),(R Z7722 u64 64),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3498⟩,⟨⟨(R u4 Z557 4),(R (R Z5620 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1518,Z6947,Z1518,Z1518⟩,(R u53 Z2726 53),Z3792⟩,⟨⟨(R u65 Z840 65),Z5986,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1815,Z7173,Z1815,Z1815⟩,(R u116 Z2902 116),Z4292⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5125 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,Z6466,Z1135,Z1135⟩,⟨(R u121 Z2126 121),(R Z7452 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u4 Z353 4),(R (R Z5510 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1317,Z6813,Z1317,Z1317⟩,(R u47 Z2418 47),Z3585⟩,⟨⟨Z599,(R (R Z5639 u32 32) u96 96),Z599,Z599⟩,⟨(R u15 Z1565 15),(R Z7000 u64 64),(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u117 Z2748 117),Z3861⟩,⟨⟨Z913,Z6078,Z913,Z913⟩,⟨(R u68 Z1862 68),Z7205,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2935 121),(R (R (R Z4424 u32 32) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1169,(R Z6566 u64 64),Z1169,Z1169⟩,⟨(R u47 Z2207 47),(R Z7511 u64 64),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u65 Z418 65),(R Z5568 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1363,Z6869,Z1363,Z1363⟩,(R Z2581 u52 52),Z3644⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z5704 u102 102),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u1 Z1663 1),(R Z7052 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2781 117),Z4135⟩,⟨⟨(R u4 Z987 4),Z6194,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1946 u46 46),Z7251,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u57 Z2956 57),(R (R Z4445 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4596 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),Z6306,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2028 u111 111),Z7347,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z219 65),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1218,Z6713,Z1218,Z1218⟩,⟨(R u124 Z2282 124),Z7654,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3413⟩,⟨⟨Z493,(R (R Z5607 u32 32) u96 96),Z493,Z493⟩,⟨Z1484,Z6921,Z1484,Z1484⟩,(R u124 (R u116 Z2700 116) 124),Z3741⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z5822 u112 112),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z1765,Z7111,Z1765,Z1765⟩,(R u117 Z2846 117),(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5088 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1115,(R Z6398 u64 64),Z1115,Z1115⟩,⟨(R (R Z2080 u102 102) u112 112),Z7426,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z332 u79 79),(R (R (R Z5432 u32 32) u91 91) u96 96),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1280 121),(R Z6747 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2406 47),Z7754,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3540⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1531,Z6965,Z1531,Z1531⟩,(R u53 Z2735 53),Z3806⟩,⟨⟨(R u65 Z851 65),Z6002,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),Z7179,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2909,(R (R (R Z4320 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5148,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1154,(R Z6490 u64 64),Z1154,Z1154⟩,⟨Z2151,(R Z7467 u64 64),Z2151,Z2151⟩,(R u110 Z3204 110)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1328,Z6823,Z1328,Z1328⟩,(R u47 Z2459 47),Z3593⟩,⟨⟨(R u78 Z633 78),(R (R Z5646 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u15 Z1569 15),(R Z7021 u64 64),(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u117 Z2752 117),Z3874⟩,⟨⟨Z938,Z6114,Z938,Z938⟩,⟨(R u53 Z1874 53),Z7228,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2939 121),(R (R Z4429 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5247 u102 102),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1177,Z6582,Z1177,Z1177⟩,⟨Z2230,Z7525,Z2230,Z2230⟩,Z3337⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5589 u32 32) u96 96) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1418 u60 60),Z6885,(R Z1418 u60 60),(R Z1418 u60 60)⟩,(R u116 Z2598 116),Z3675⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z5725 u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u65 Z1698 65),(R Z7067 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2788 117),Z4156⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),Z6210,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨Z1977,Z7266,Z1977,Z1977⟩,(R u124 (R u121 Z2976 121) 124),(R (R Z4452 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4634,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,Z6318,Z1070,Z1070⟩,⟨Z2033,(R Z7387 u64 64),Z2033,Z2033⟩,(R u124 Z3088 124)⟩,⟨⟨(R Z249 u14 14),(R (R Z5351 u32 32) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1231,Z6721,Z1231,Z1231⟩,⟨(R Z2320 u46 46),Z7668,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3420⟩,⟨⟨(R Z543 u91 91),(R (R Z5611 u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1496,(R Z6931 u64 64),Z1496,Z1496⟩,(R u124 (R u116 Z2707 116) 124),Z3776⟩,⟨⟨(R u15 Z722 15),Z5954,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1790,Z7122,Z1790,Z1790⟩,Z2875,Z4272⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1123,Z6418,Z1123,Z1123⟩,⟨(R u57 Z2086 57),Z7434,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1300,Z6759,Z1300,Z1300⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z7790 u64 64),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,Z3550⟩,⟨⟨(R u68 Z580 68),(R (R Z5630 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1535,Z6975,Z1535,Z1535⟩,(R u117 Z2739 117),Z3827⟩,⟨⟨Z882,(R Z6028 u64 64),Z882,Z882⟩,⟨(R u4 Z1836 4),Z7189,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2922 57),(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5195 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1160,Z6502,Z1160,Z1160⟩,⟨(R u110 Z2167 110),Z7474,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3244⟩,⟨⟨(R u68 Z377 68),(R (R Z5519 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1336,Z6832,Z1336,Z1336⟩,Z2507,Z3601⟩,⟨⟨Z645,(R Z5662 u102 102),Z645,Z645⟩,⟨(R u15 Z1573 15),Z7038,(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u53 Z2757 53),Z3879⟩,⟨⟨(R Z967 u91 91),Z6138,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1913 117),(R Z7237 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2943 121),(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5315 u91 91) u102 102),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1181,Z6610,Z1181,Z1181⟩,⟨(R Z2238 u111 111),(R Z7545 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3352⟩,⟨⟨Z436,(R (R (R Z5593 u32 32) u96 96) u102 102),Z436,Z436⟩,⟨(R u124 Z1436 124),Z6895,(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2611,Z3710⟩,⟨⟨(R u15 Z706 15),(R Z5737 u112 112),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1729,Z7072,Z1729,Z1729⟩,(R u53 Z2808 53),(R Z4162 u112 112)⟩,⟨⟨(R u68 Z1013 68),Z6236,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u47 Z1995 47),Z7295,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u121 Z2981 121),(R (R Z4461 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4468 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1032 53),Z6270,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2013,(R Z7331 u64 64),Z2013,Z2013⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z206 65),(R (R Z5327 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1198,Z6653,Z1198,Z1198⟩,⟨Z2264,Z7582,Z2264,Z2264⟩,Z3373⟩,⟨⟨(R Z465 u14 14),(R (R Z5599 u32 32) u96 96),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1470,Z6905,Z1470,Z1470⟩,(R u116 Z2646 116),Z3727⟩,⟨⟨(R u15 Z711 15),Z5794,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1740,Z7084,Z1740,Z1740⟩,(R u53 Z2821 53),(R Z4196 u91 91)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4694,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1093,(R Z6348 u64 64),Z1093,Z1093⟩,⟨Z2052,(R Z7410 u64 64),Z2052,Z2052⟩,(R u124 (R u116 Z3093 116) 124)⟩,⟨⟨(R u78 Z268 78),(R Z5390 u112 112),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1239 57),Z6733,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u110 (R u78 Z2384 78) 110),(R Z7696 u64 64),(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,Z3489⟩,⟨⟨(R u4 Z551 4),(R (R Z5617 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1505,Z6937,Z1505,Z1505⟩,(R u53 Z2722 53),Z3786⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z5974,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1808,(R Z7144 u64 64),Z1808,Z1808⟩,(R u116 Z2890 116),(R Z4287 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1128,Z6450,Z1128,Z1128⟩,⟨(R u121 Z2121 121),Z7444,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z347 4),(R (R Z5481 u91 91) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1313,Z6796,Z1313,Z1313⟩,(R u47 Z2415 47),Z3579⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1548 u96 96),Z6986,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u117 Z2744 117),Z3837⟩,⟨⟨Z901,Z6054,Z901,Z901⟩,⟨(R u68 Z1857 68),Z7196,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2932 121),Z4398⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5237 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1165,Z6538,Z1165,Z1165⟩,⟨(R u47 Z2194 47),(R Z7500 u64 64),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u1 Z389 1),(R Z5528 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,(R Z6862 u64 64),Z1346,Z1346⟩,(R u121 (R u117 Z2550 117) 121),Z3637⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z5697 u102 102),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R (R Z1603 u79 79) u96 96),Z7044,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u53 Z2762 53),Z3886⟩,⟨⟨(R u4 Z978 4),Z6174,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1931,(R Z7247 u64 64),Z1931,Z1931⟩,(R u57 Z2953 57),(R (R (R Z4441 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1058 117),Z6294,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2025 u111 111),Z7337,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u65 Z213 65),(R (R Z5342 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1211,(R Z6672 u64 64),Z1211,Z1211⟩,⟨(R u124 Z2271 124),(R Z7642 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3380⟩,⟨⟨(R u78 Z478 78),(R (R Z5603 u32 32) u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1474,(R Z6916 u64 64),Z1474,Z1474⟩,(R u116 Z2693 116),Z3737⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z5801 u112 112),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1762,Z7098,Z1762,Z1762⟩,(R u117 Z2843 117),Z4214⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5072,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1108,Z6370,Z1108,Z1108⟩,⟨(R (R Z2077 u102 102) u112 112),Z7423,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,(R u124 (R u116 Z3098 116) 124)⟩,⟨⟨Z323,(R Z5402 u112 112),Z323,Z323⟩,⟨(R u121 Z1270 121),Z6740,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u47 Z2403 47),(R Z7740 u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3503⟩,⟨⟨(R u4 Z560 4),(R (R Z5621 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6949,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,(R u53 Z2729 53),Z3801⟩,⟨⟨(R u65 Z843 65),Z5990,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1816,Z7176,Z1816,Z1816⟩,(R u116 Z2903 116),Z4300⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5126 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1137,Z6470,Z1137,Z1137⟩,⟨(R u121 Z2128 121),(R Z7460 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u68 Z361 68),(R (R Z5511 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1319,Z6820,Z1319,Z1319⟩,(R u47 (R u15 Z2419 15) 47),Z3586⟩,⟨⟨(R u15 Z615 15),(R (R Z5641 u32 32) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1566,(R Z7008 u64 64),Z1566,Z1566⟩,(R u117 Z2749 117),Z3866⟩,⟨⟨Z914,(R Z6098 u64 64),Z914,Z914⟩,⟨(R u116 (R u68 Z1863 68) 116),(R Z7214 u64 64),(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R u121 Z2936 121),(R (R Z4425 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5241 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1172,(R Z6568 u64 64),Z1172,Z1172⟩,⟨Z2219,Z7512,Z2219,Z2219⟩,(R u124 Z3301 124)⟩,⟨⟨(R u65 Z421 65),(R Z5571 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1367,(R Z6873 u64 64),Z1367,Z1367⟩,(R Z2582 u52 52),Z3645⟩,⟨⟨(R u78 Z692 78),Z5717,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1689 65),Z7053,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2783 117),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R u68 Z999 68),Z6196,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1948 u46 46),Z7252,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u124 (R u121 Z2973 121) 124),(R (R Z4446 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4606,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1065 117),Z6310,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2029 u111 111),(R Z7361 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u124 (R u116 Z3083 116) 124)⟩,⟨⟨Z225,(R (R Z5346 u32 32) u96 96),Z225,Z225⟩,⟨Z1221,Z6716,Z1221,Z1221⟩,⟨(R u124 Z2284 124),(R Z7659 u64 64),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3415⟩,⟨⟨(R u15 Z512 15),(R (R Z5608 u32 32) u96 96),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1485,Z6923,Z1485,Z1485⟩,(R u124 (R u116 Z2701 116) 124),Z3756⟩,⟨⟨(R u15 Z719 15),(R Z5842 u112 112),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1787,Z7112,Z1787,Z1787⟩,(R u117 Z2847 117),(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5101 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1118,(R Z6400 u64 64),Z1118,Z1118⟩,⟨(R Z2081 u112 112),Z7428,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z333 u79 79),(R (R (R Z5435 u32 32) u91 91) u96 96),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1282 u91 91),Z6752,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u47 Z2407 47),(R Z7758 u64 64),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3543⟩,⟨⟨(R u4 Z566 4),(R (R Z5626 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u78 Z1532 78),(R Z6970 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u53 Z2736 53),Z3808⟩,⟨⟨(R u65 Z854 65),Z6006,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1827 4),Z7182,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2914 57),(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5163,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1155,(R Z6492 u64 64),Z1155,Z1155⟩,⟨(R Z2157 u46 46),Z7468,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3206⟩,⟨⟨(R u68 Z371 68),(R (R Z5515 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1329,Z6824,Z1329,Z1329⟩,(R u47 Z2461 47),Z3594⟩,⟨⟨(R u78 Z634 78),(R (R Z5648 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u15 Z1570 15),(R Z7026 u64 64),(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u53 Z2754 53),Z3875⟩,⟨⟨Z956,Z6122,Z956,Z956⟩,⟨(R u53 Z1879 53),Z7229,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2940 121),(R (R Z4430 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5251 u102 102) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1178,(R Z6600 u64 64),Z1178,Z1178⟩,⟨Z2235,(R Z7530 u64 64),Z2235,Z2235⟩,Z3339⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5590 u32 32) u96 96) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6886,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,(R u116 Z2599 116),Z3677⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z5728,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u65 Z1700 65),Z7068,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2805 u102 102),Z4158⟩,⟨⟨(R u68 Z1008 68),Z6214,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u47 Z1982 47),Z7272,(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u121 Z2977 121),(R (R Z4453 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4648,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z6322,Z1076,Z1076⟩,⟨Z2038,(R Z7391 u64 64),Z2038,Z2038⟩,(R u124 (R u116 Z3089 116) 124)⟩,⟨⟨(R Z250 u14 14),(R Z5352 u102 102),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1232 u96 96),Z6725,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u110 Z2328 110),Z7673,(R u110 Z2328 110),(R u110 Z2328 110)⟩,Z3422⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z5612 u32 32) u96 96),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1497,Z6933,Z1497,Z1497⟩,(R u124 (R u116 Z2709 116) 124),Z3778⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z5958,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1792,(R Z7127 u64 64),Z1792,Z1792⟩,(R (R Z2880 u52 52) u64 64),Z4274⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5116 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1124,Z6422,Z1124,Z1124⟩,⟨(R u57 Z2089 57),Z7435,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,(R Z6778 u64 64),Z1302,Z1302⟩,⟨(R u47 (R u15 Z2411 15) 47),(R Z7836 u64 64),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,Z3566⟩,⟨⟨(R u68 Z581 68),(R (R Z5631 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u78 Z1536 78),Z6976,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u117 Z2740 117),Z3829⟩,⟨⟨Z885,Z6034,Z885,Z885⟩,⟨(R u68 Z1848 68),Z7190,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2928 57),(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1161,Z6510,Z1161,Z1161⟩,⟨(R u110 Z2173 110),(R Z7478 u64 64),(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3246⟩,⟨⟨(R u68 Z378 68),(R (R Z5520 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1337,Z6833,Z1337,Z1337⟩,(R u57 (R u53 Z2512 53) 57),Z3603⟩,⟨⟨(R Z651 u79 79),(R Z5681 u102 102),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1594,Z7039,Z1594,Z1594⟩,(R u53 Z2758 53),Z3880⟩,⟨⟨(R Z968 u91 91),Z6146,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1914 117),Z7239,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2944 121),(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R Z5317 u91 91),Z175,Z175⟩,⟨Z1182,(R Z6626 u64 64),Z1182,Z1182⟩,⟨Z2239,(R Z7556 u64 64),Z2239,Z2239⟩,Z3353⟩,⟨⟨Z440,(R (R (R Z5594 u32 32) u96 96) u102 102),Z440,Z440⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6900 u64 64),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,Z2613,Z3712⟩,⟨⟨(R u15 Z707 15),Z5749,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1734,Z7073,Z1734,Z1734⟩,(R u53 Z2809 53),(R Z4163 u112 112)⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),Z6246,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨Z2004,Z7296,Z2004,Z2004⟩,(R u121 Z2982 121),(R (R Z4462 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20591 ok20591)
