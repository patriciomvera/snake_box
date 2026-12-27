import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s35894 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2072701) (lf 16846127196) (lf 90117)) (node (lf 86441664369572614550798350) (lf 783720902222528556) (lf 96763332132912) (lf 86441664369572614550798350)) (node (lf 4228309023) (lf 1144027563506122780) (lf 4228309023) (lf 4228309023)) (node (lf 68725718605853) (lf 117653784674358) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 1646737) (lf 3326241) (lf 7010483402019495477262) (lf 1646737)) (node (lf 1035923583082487942) (lf 117656804573238) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393167559) (lf 9371783745845017919518) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407143297191) (lf 9371900864724097204300) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805715087) (lf 3490133) (lf 101165002326036) (lf 10805715087)) (node (lf 34637770711055) (lf 1144030862511161428) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472097464460) (lf 9298077842039919706156) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8389501005) (lf 1022398488668962828) (lf 8389501005) (lf 8389501005))) (node (node (lf 12416393365) (lf 3359103) (lf 747685505382268960) (lf 12416393365)) (node (lf 134702591025317) (lf 1135001672419213340) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 1144009971320176686) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007267) (lf 1022425977802244128) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1204359) (lf 140204511772862) (lf 5903633720499123699724) (lf 1204359)) (node (lf 855771900802187406) (lf 1035922481221517356) (lf 882809986878046270) (lf 855771900802187406)) (node (lf 140200551866527) (lf 131948912263196) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232909873183) (lf 1144052852273938486) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 11476787339) (lf 3440943) (lf 101164599672846) (lf 11476787339)) (node (lf 15637749927) (lf 927843786880041018) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 8412679154799943008286) (lf 5973286981) (lf 5973286981)) (node (lf 16175145191) (lf 9298122896727891165262) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161207443) (lf 3490139) (lf 5903651740395191353366) (lf 14161207443)) (node (lf 8781442908838841073806) (lf 1035953267547095140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 113813011087502) (lf 8855401020266358947884) (lf 113813011087502) (lf 113813011087502)) (node (lf 7584211023) (lf 1022413881966198798) (lf 7584211023) (lf 7584211023))) (node (node (lf 837756402512576650) (lf 98964972404764) (lf 10738073632) (lf 837756402512576650)) (node (lf 93696104730989123407855654) (lf 837768490630152220) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65427317907479) (lf 7896125296833490157620) (lf 65427317907479) (lf 65427317907479)) (node (lf 8389566517) (lf 16845668388) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1351813) (lf 3178765) (lf 8117360102938608271372) (lf 1351813)) (node (lf 11476983971) (lf 1026916381478387758) (lf 1044942872669454404) (lf 11476983971)) (node (lf 4765294659) (lf 774706003366477854) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 7896161328929044070458) (lf 827491) (lf 827491))) (node (node (lf 918828891648401540) (lf 3522875) (lf 990869989656068110) (lf 918828891648401540)) (node (lf 11611234443) (lf 963882476215304197) (lf 11611234443) (lf 11611234443)) (node (lf 6107521091) (lf 7527055302971760164908) (lf 6107521091) (lf 6107521091)) (node (lf 892971) (lf 1080980466318393428) (lf 892971) (lf 892971))) (node (node (lf 954862087250813060) (lf 3408231) (lf 96767089967126) (lf 954862087250813060)) (node (lf 132503030833321) (lf 1144046255204073477) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150867) (lf 6862999539014284247086) (lf 14430150867) (lf 14430150867)) (node (lf 17114718383) (lf 15234924564) (lf 17114718383) (lf 17114718383))) (node (node (lf 18143888187405) (lf 6040027141) (lf 6789194543922755797030) (lf 18143888187405)) (node (lf 105015911211163) (lf 6040240156) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108003719927611542) (lf 8412679166894570913844) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523800663) (lf 16845766704) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 204817) (lf 3211543) (lf 81373390077966) (lf 204817)) (node (lf 8412490009117514285188) (lf 1026919680013271092) (lf 127556637229126) (lf 8412490009117514285188)) (node (lf 125907840311491) (lf 954849988058726430) (lf 125907840311491) (lf 125907840311491)) (node (lf 134705812644005) (lf 1144016568389943354) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7600770206283894702214) (lf 3391821) (lf 720657310548230164) (lf 7600770206283894702214)) (node (lf 95119232770189) (lf 1026933973798649934) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458639373) (lf 1080958476085542956) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958091) (lf 9371981935014948159574) (lf 1958091) (lf 1958091))) (node (node (lf 1253401) (lf 3359091) (lf 87971265249306) (lf 1253401)) (node (lf 12148170915) (lf 1035914782559158300) (lf 12148170915) (lf 12148170915)) (node (lf 51132995510293) (lf 8855274920576303972398) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507124990128) (lf 1022407285701640218) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 34636831121431) (lf 139646432673799) (lf 120957419880486) (lf 34636831121431)) (node (lf 434205) (lf 927853678659469340) (lf 434205) (lf 434205)) (node (lf 14564368537) (lf 1026922976333217846) (lf 14564368537) (lf 14564368537)) (node (lf 16443580601) (lf 1044959921408114758) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 155655) (lf 139105000128732) (lf 5460875833932270125068) (lf 155655)) (node (lf 88521357615247) (lf 837764097616855084) (lf 11811930160) (lf 88521357615247)) (node (lf 8523341855) (lf 1035944469373550620) (lf 8523341855) (lf 8523341855)) (node (lf 68725718491165) (lf 1135024762163740726) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 7379454317793767374980) (lf 3260709) (lf 87970459942926) (lf 7379454317793767374980)) (node (lf 3288670247) (lf 125353251864630) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 7822347315643144585246) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076843046387410583718) (lf 1144026463994593356) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879587985) (lf 3473751) (lf 8117450179329202356244) (lf 11879587985)) (node (lf 91277957943850287122137102) (lf 1135024762768031830) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535523139599) (lf 927836087278747692) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175177933) (lf 1022425976460066828) (lf 16175177933) (lf 16175177933))) (node (node (lf 14564139161) (lf 3473791) (lf 96767761055776) (lf 14564139161)) (node (lf 1098979476296319124) (lf 837765192095219740) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8117540287063797563540) (lf 9371981913024715604014) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023651) (lf 124805307940896) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1335435) (lf 3195139) (lf 7010456379322219577356) (lf 1335435)) (node (lf 2214846493) (lf 1135001673023848492) (lf 104459913527358) (lf 2214846493)) (node (lf 139650796044446) (lf 1135032458745249820) (lf 139650796044446) (lf 139650796044446)) (node (lf 69825364418591) (lf 918836584605384762) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 7453250302387237781643) (lf 3375413) (lf 7305793436785970806798) (lf 7453250302387237781643)) (node (lf 12416589993) (lf 102263641817146) (lf 12416589993) (lf 12416589993)) (node (lf 7047159881) (lf 1080950779504443422) (lf 7047159881) (lf 7047159881)) (node (lf 15638257833) (lf 1144027563506221134) (lf 15638257833) (lf 15638257833))) (node (node (lf 1220629) (lf 3162463) (lf 84672461881366) (lf 1220629)) (node (lf 1450033) (lf 1135032459483644004) (lf 1450033) (lf 1450033)) (node (lf 1071970524325265550) (lf 1080958476085837868) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927727) (lf 1022438071222370318) (lf 7449927727) (lf 7449927727))) (node (node (lf 102264984453258) (lf 102263507337244) (lf 91270471270436) (lf 102264984453258)) (node (lf 1515577) (lf 963869282075574300) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 9371864822732938641460) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072821) (lf 124805710479398) (lf 2072821) (lf 2072821)))) (node (node (node (lf 319495) (lf 3326221) (lf 104463000387596) (lf 319495)) (node (lf 55528357437477) (lf 1135002772669693998) (lf 120959433146436) (lf 55528357437477)) (node (lf 14161584323) (lf 9371720695450234617886) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 9298113878533520130106) (lf 1892579) (lf 1892579))) (node (node (lf 81604190059559036492267526) (lf 3547567) (lf 5903633724897170210836) (lf 81604190059559036492267526)) (node (lf 12550758563) (lf 1026932874152804428) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 8412499018511429255212) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 9298194957620464107604) (lf 909355) (lf 909355))) (node (node (lf 47832447049751) (lf 3539303) (lf 104463671476246) (lf 47832447049751)) (node (lf 8855234388183685070992) (lf 1144052852877934716) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134419) (lf 837765192095285294) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 1022405086409916438) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 51129505521677) (lf 125353386082332) (lf 8560081975002093977638) (lf 51129505521677)) (node (lf 1126002723126591642) (lf 138546787041308) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12691760790363645214744) (lf 1080962874132348980) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7986667575) (lf 16845832248) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 79791760605869320014184452) (lf 3326231) (lf 6493929531958414721038) (lf 79791760605869320014184452)) (node (lf 30239321546787) (lf 1080962875541815348) (lf 14764703824) (lf 30239321546787)) (node (lf 125908377215173) (lf 1080950779504148510) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041039229124) (lf 8855473085556978401338) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1187857) (lf 3408207) (lf 7231862348601457147924) (lf 1187857)) (node (lf 130303739076749) (lf 1135020364855738446) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 7896044227642150830124) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056395) (lf 1135032458745249882) (lf 2056395) (lf 2056395))) (node (node (lf 5972893719) (lf 3506547) (lf 8117423161029972967450) (lf 5972893719)) (node (lf 837768498751226002) (lf 783720896249823260) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 102762974726246480931749908) (lf 9298077843139431333934) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007733) (lf 1130507970409906202) (lf 1007733) (lf 1007733))) (node (node (lf 52231030448159) (lf 927828393717252126) (lf 8560118009296671146032) (lf 52231030448159)) (node (lf 1024029) (lf 1026932871938015260) (lf 1024029) (lf 1024029)) (node (lf 52233044189211) (lf 1144016568389681206) (lf 52233044189211) (lf 52233044189211)) (node (lf 135256306679992) (lf 124809334456400) (lf 135256306679992) (lf 135256306679992))))) (node (node (node (node (lf 548875) (lf 14093884496544902529118) (lf 78074720927756) (lf 548875)) (node (lf 105014166282383) (lf 954857684640038917) (lf 8117450199120411656248) (lf 105014166282383)) (node (lf 34638576082975) (lf 117653784674332) (lf 34638576082975) (lf 34638576082975)) (node (lf 16980353237) (lf 139646433181750) (lf 16980353237) (lf 16980353237))) (node (node (lf 2885787659) (lf 3227943) (lf 747675609777618958) (lf 2885787659)) (node (lf 3825541157) (lf 131950321729590) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093574) (lf 8855364983772758523934) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273498665) (lf 9372081008709192351820) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812111379) (lf 3227993) (lf 81370169344020) (lf 1812111379)) (node (lf 105015240155303) (lf 1144031962157006934) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784527) (lf 9371873825534146887724) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906676909) (lf 124803965763596) (lf 15906676909) (lf 15906676909))) (node (node (lf 50031738724379) (lf 86870478536732) (lf 855771896439357472) (lf 50031738724379)) (node (lf 31339772796951) (lf 963865983540641820) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003002018649834291348) (lf 954862082686631988) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056403) (lf 16845635616) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597603) (lf 3547567) (lf 6493974566855176880140) (lf 1597603)) (node (lf 10805829785) (lf 95666437537838) (lf 120959030493246) (lf 10805829785)) (node (lf 4228325425) (lf 1135039055815114780) (lf 4228325425) (lf 4228325425)) (node (lf 12913288357382309134366) (lf 9371864826031473524794) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 81000833945388945089052676) (lf 3408183) (lf 7969885230639977381902) (lf 81000833945388945089052676)) (node (lf 3154485291) (lf 1035930177937129530) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 9371972897029367824414) (lf 14564270277) (lf 14564270277)) (node (lf 15638241481) (lf 9298239990318203011150) (lf 15638241481) (lf 15638241481))) (node (node (lf 83418980732527781374738436) (lf 3342687) (lf 720658409120333846) (lf 83418980732527781374738436)) (node (lf 7583703085) (lf 1135033558256893957) (lf 7583703085) (lf 7583703085)) (node (lf 101553901283135817486237712) (lf 8855464070661142249516) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194343) (lf 1022401787740766228) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214830107) (lf 112159246352412) (lf 7231952429390097743908) (lf 2214830107)) (node (lf 12416622761) (lf 1080962874132037660) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415255) (lf 9298086853637220974644) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549861) (lf 16845684774) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1368199) (lf 3260687) (lf 9395896332) (lf 1368199)) (node (lf 99517413499043) (lf 837768495663366196) (lf 108857960038470) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 8855220868584682405918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 8486466146488078221370) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 87420906365067) (lf 3260741) (lf 82473304375316) (lf 87420906365067)) (node (lf 3020251149) (lf 1135019265209892940) (lf 3020251149) (lf 3020251149)) (node (lf 1679437) (lf 7896017206044386557996) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 9372081013107238862932) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 84023517546408279848181766) (lf 3457387) (lf 10066984982) (lf 84023517546408279848181766)) (node (lf 1466419) (lf 86865042718748) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 1135002771930923054) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577312605488510795824) (lf 124804636737558) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6241361941) (lf 131948911755269) (lf 855775194974240806) (lf 6241361941)) (node (lf 483357) (lf 954865381221548060) (lf 483357) (lf 483357)) (node (lf 14564384981) (lf 9371972909123995729972) (lf 14564384981) (lf 14564384981)) (node (lf 2023639) (lf 15235268670) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1384583) (lf 3359007) (lf 8117243010447808053262) (lf 1384583)) (node (lf 88858040197222780681601030) (lf 1144013270325116980) (lf 14496284760) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 7600896314765679738910) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074083391570215076) (lf 9372026955618059157562) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5435957263) (lf 3178833) (lf 90169885884436) (lf 5435957263)) (node (lf 1062946280693907596) (lf 1026937269984591877) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121509793849485) (lf 8855274919476792344620) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 1144052852273938522) (lf 1941613) (lf 1941613))) (node (node (lf 3825475609) (lf 3187075) (lf 891797394923503642) (lf 3825475609)) (node (lf 3825639461) (lf 918828887084204060) (lf 3825639461) (lf 3825639461)) (node (lf 121510330785989) (lf 9298113871936450363438) (lf 121510330785989) (lf 121510330785989)) (node (lf 974947) (lf 1022438072027676698) (lf 974947) (lf 974947))) (node (node (lf 34636696870927) (lf 86870479028254) (lf 104465416306736) (lf 34636696870927)) (node (lf 8388976669) (lf 1144026463994478620) (lf 8388976669) (lf 8388976669)) (node (lf 104576584816600607743361050) (lf 113255738097718) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 134155989614776) (lf 2056272) (lf 134155989614776) (lf 134155989614776))))) (node (node (node (node (lf 1204357) (lf 115457101795695841518534718) (lf 6493920523659648335884) (lf 1204357)) (node (lf 105014031999119) (lf 94566926204972) (lf 990893079400251448) (lf 105014031999119)) (node (lf 69823216672799) (lf 1135024762163740700) (lf 69823216672799) (lf 69823216672799)) (node (lf 52232909938767) (lf 1144039658134208566) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 10403029131) (lf 3260715) (lf 792711605111881742) (lf 10403029131)) (node (lf 7046897705) (lf 138547391594550) (lf 7046897705) (lf 7046897705)) (node (lf 5436416071) (lf 954849988461625374) (lf 5436416071) (lf 5436416071)) (node (lf 13282160193960348811304) (lf 9371900865823608832078) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12013707411) (lf 3359067) (lf 990873288190951444) (lf 12013707411)) (node (lf 131403519221903) (lf 138546787336197) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 8855392013067104190508) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007367613317292) (lf 1022399588314824718) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 85232590957989897477251090) (lf 94567060045852) (lf 891800692518862880) (lf 85232590957989897477251090)) (node (lf 34638307680295) (lf 1080959575597105180) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232775720983) (lf 8486340042399976734772) (lf 52232775720983) (lf 52232775720983)) (node (lf 9224480056518695862450) (lf 124805576261668) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 303109) (lf 3227913) (lf 87970325725196) (lf 303109)) (node (lf 2885984291) (lf 927837185984806917) (lf 891820484667686980) (lf 2885984291)) (node (lf 401441) (lf 6862963501421172195358) (lf 401441) (lf 401441)) (node (lf 14765719712) (lf 8486430117691059191866) (lf 14765719712) (lf 14765719712))) (node (node (lf 112711552868493) (lf 3309881) (lf 990869989521752078) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 1135009369739460666) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 9298239963929923944478) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 9298122900026426048596) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 810731505810817156) (lf 3424613) (lf 91269531746326) (lf 810731505810817156)) (node (lf 97318524526737) (lf 1144040758250029158) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839167571) (lf 9371981911925203976236) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 124804502519828) (lf 17114718439) (lf 17114718439))) (node (node (lf 51129237069845) (lf 116557158711324) (lf 882795693226885156) (lf 51129237069845)) (node (lf 4228341787) (lf 112155286749212) (lf 4228341787) (lf 4228341787)) (node (lf 972895731106496662) (lf 8855392017465150701620) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16443547829) (lf 96763667791920) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 139269) (lf 3227925) (lf 9396011020) (lf 139269)) (node (lf 125905692598437) (lf 954862085975212084) (lf 118760544075846) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 810734800385507358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678058756990325784612) (lf 1026922976333479994) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 113810124955787) (lf 3227975) (lf 6493974571253223391252) (lf 113810124955787)) (node (lf 3020201997) (lf 954876379760590926) (lf 3020201997) (lf 3020201997)) (node (lf 51132727140421) (lf 9297969755648862617644) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941707) (lf 9298185951520720978006) (lf 1941707) (lf 1941707))) (node (node (lf 7895918115861830975622) (lf 3441009) (lf 6493974574551758274586) (lf 7895918115861830975622)) (node (lf 3959873587) (lf 954849988058529820) (lf 3959873587) (lf 3959873587)) (node (lf 64327672078421) (lf 7822257252446690033710) (lf 64327672078421) (lf 64327672078421)) (node (lf 132507057856689) (lf 137998776385558) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 18144022454287) (lf 138546786828295) (lf 108862791794726) (lf 18144022454287)) (node (lf 3959791645) (lf 1035930175722176540) (lf 3959791645) (lf 3959791645)) (node (lf 14564384969) (lf 9372080995515052818484) (lf 14564384969) (lf 14564384969)) (node (lf 16577798361) (lf 124807857963078) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1384581) (lf 3178785) (lf 6493947546356924235790) (lf 1384581)) (node (lf 127005338427555) (lf 112159112134710) (lf 15570108510) (lf 127005338427555)) (node (lf 56630687948871) (lf 8412553054010376405022) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 8412643151291691417676) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288604689) (lf 3342673) (lf 7010591491709087449108) (lf 3288604689)) (node (lf 26941189349415) (lf 1035944471454072916) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960629901) (lf 7822338316140471222316) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194605) (lf 9372081021903331885156) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805780631) (lf 3416479) (lf 120956614574106) (lf 10805780631)) (node (lf 93091568007182266614972436) (lf 94564040146972) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510599237781) (lf 9371909855430677545006) (lf 121510599237781) (lf 121510599237781)) (node (lf 679987) (lf 16845586458) (lf 679987) (lf 679987))) (node (node (lf 52228882882575) (lf 1134993976576671774) (lf 891809488611885104) (lf 52228882882575)) (node (lf 4228341807) (lf 1026933971449659420) (lf 4228341807) (lf 4228341807)) (node (lf 68725718605909) (lf 1026937269984591926) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007675) (lf 16846094424) (lf 1007675) (lf 1007675)))))) (node (node (node (node (node (lf 155653) (lf 14020088513050675347548) (lf 1859678) (lf 155653)) (node (lf 86441664369572614550765582) (lf 810742499852582956) (lf 11811815472) (lf 86441664369572614550765582)) (node (lf 8523341879) (lf 963886874261880860) (lf 8523341879) (lf 8523341879)) (node (lf 68725718556749) (lf 1026938369496236086) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 1384601) (lf 3178789) (lf 720654011073822734) (lf 1384601)) (node (lf 1035923583015338118) (lf 8926216246) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007486189767) (lf 918821191442595870) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805189808295) (lf 9298122895628379537484) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456911) (lf 3359063) (lf 855765299369590804) (lf 11879456911)) (node (lf 91276186993368266130636814) (lf 117656670388310) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 9371864818334892130348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315497005) (lf 1022401787203895308) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563877013) (lf 3383707) (lf 7010555469509138186272) (lf 14563877013)) (node (lf 134702591025301) (lf 1144008871808172060) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206549) (lf 9298185929530488422446) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007251) (lf 124805307826208) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1335431) (lf 140204511707326) (lf 6493929530858903093260) (lf 1335431)) (node (lf 855771900802154638) (lf 1080958476085460997) (lf 107764890763326) (lf 855771900802154638)) (node (lf 140200551768223) (lf 138546787336220) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825364451359) (lf 7600977394952135344186) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 13624270987) (lf 3457327) (lf 8117423154432903200782) (lf 13624270987)) (node (lf 11879653541) (lf 954865384510095418) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 8855401012569777553438) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404873) (lf 9371909873022863589454) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013756563) (lf 3539291) (lf 6493947550754970746902) (lf 12013756563)) (node (lf 8781505959783715651726) (lf 1080989263820882020) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071970524325265550) (lf 9298122878036193493036) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7584210991) (lf 1022421578547707918) (lf 7584210991) (lf 7584210991))) (node (node (lf 86871821664394) (lf 98965106622492) (lf 120957017227296) (lf 86871821664394)) (node (lf 93696104730989123407855638) (lf 918833285130780700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 918833286070501428) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564565) (lf 1022418281623388198) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1613957) (lf 3195149) (lf 96766418878476) (lf 1613957)) (node (lf 12013854883) (lf 1080959577006932014) (lf 13153992772) (lf 12013854883)) (node (lf 97322144410151951708749891) (lf 8412490003615593103390) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 843875) (lf 954865381624414266) (lf 843875) (lf 843875))) (node (node (lf 1171471) (lf 3244349) (lf 120955809267726) (lf 1171471)) (node (lf 11745452195) (lf 963882479369502796) (lf 11745452195) (lf 11745452195)) (node (lf 6107521035) (lf 7822203208151649861676) (lf 6107521035) (lf 6107521035)) (node (lf 909411) (lf 1135023662652145748) (lf 909411) (lf 909411))) (node (node (lf 1237015) (lf 3424615) (lf 101165136543766) (lf 1237015)) (node (lf 132503030833297) (lf 1144046255673950320) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 7896017207143898185774) (lf 14295916739) (lf 14295916739)) (node (lf 16040714415) (lf 16845537300) (lf 16040714415) (lf 16040714415))) (node (node (lf 2214830101) (lf 8926216220) (lf 792724799251415078) (lf 2214830101)) (node (lf 1126004372998078634) (lf 125351036895260) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1777753) (lf 8855401024664405458996) (lf 1777753) (lf 1777753)) (node (lf 8523800631) (lf 1022421581366280248) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 335889) (lf 3227927) (lf 5682272792713718054926) (lf 335889)) (node (lf 8412526037914533249156) (lf 1026919677798285319) (lf 118753564754000) (lf 8412526037914533249156)) (node (lf 125908377182403) (lf 963857187447685150) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474179749) (lf 8486529196882861523002) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7600842263877932630150) (lf 3440973) (lf 87970862596116) (lf 7600842263877932630150)) (node (lf 97318390243469) (lf 1080977167783411717) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947140) (lf 1135001672419295276) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958059) (lf 9298239994716249522262) (lf 1958059) (lf 1958059))) (node (node (lf 1677910037) (lf 3391859) (lf 91269800181786) (lf 1677910037)) (node (lf 12148170899) (lf 1080950779503951900) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 9297996778346138517550) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507124957360) (lf 1022408385213284378) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 52229017165847) (lf 139647037456412) (lf 11140841510) (lf 52229017165847)) (node (lf 1024053) (lf 954875276826345500) (lf 1024053) (lf 1024053)) (node (lf 14564368585) (lf 1035930175722176566) (lf 14564368585) (lf 14564368585)) (node (lf 16443449529) (lf 15235334214) (lf 16443449529) (lf 16443449529))))) (node (node (node (node (lf 548871) (lf 139105000063196) (lf 5903597691702104670220) (lf 548871)) (node (lf 105014166282395) (lf 918828887084204037) (lf 127555160834096) (lf 105014166282395)) (node (lf 34638576148527) (lf 1080980466318344220) (lf 34638576148527) (lf 34638576148527)) (node (lf 12839352759550854397980) (lf 125351037190198) (lf 12839352759550854397980) (lf 12839352759550854397980))) (node (node (lf 1138699) (lf 3309861) (lf 90169483231246) (lf 1138699)) (node (lf 3825541159) (lf 126452763508790) (lf 3825541159) (lf 3825541159)) (node (lf 7896134315035445444742) (lf 7896134291938117009438) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870067985174806694) (lf 9298185946023162839116) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 792721505079378060) (lf 3490135) (lf 107762072190996) (lf 792721505079378060)) (node (lf 91277957943849737030778894) (lf 1135024762902249558) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232238784583) (lf 8412643133699505373228) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175177901) (lf 124803965648908) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269787) (lf 3506559) (lf 828750297735561248) (lf 1269787)) (node (lf 9002839869819446395028) (lf 918829986595848220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 9298239972726016966702) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023635) (lf 1044959918857977888) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597579) (lf 3260675) (lf 8117261023746805940236) (lf 1597579)) (node (lf 2214846489) (lf 1144008871808172037) (lf 12751339582) (lf 2214846489)) (node (lf 1144019321196232862) (lf 1144039658134208540) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 69825364353055) (lf 8486421110491804434490) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 1155085) (lf 3424565) (lf 882783597659455502) (lf 1155085)) (node (lf 15637815465) (lf 1026922978548154426) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 1134993975838195742) (lf 13490512069) (lf 13490512069)) (node (lf 16175145189) (lf 9298185947122674466894) (lf 16175145189) (lf 16175145189))) (node (node (lf 46732801122323) (lf 3244383) (lf 6493974572352735019030) (lf 46732801122323)) (node (lf 3288719405) (lf 1144039658134208517) (lf 3288719405) (lf 3288719405)) (node (lf 62127843434573) (lf 1135001672419590188) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735119) (lf 124804099981326) (lf 8523735119) (lf 8523735119))) (node (node (lf 837756402512576650) (lf 102263641554972) (lf 7010555471708161441828) (lf 837756402512576650)) (node (lf 3825655861) (lf 98962086723612) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 7896134304032744914996) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007269) (lf 1022438072832983078) (lf 2007269) (lf 2007269)))) (node (node (node (lf 581639) (lf 3162383) (lf 882782499087351820) (lf 581639)) (node (lf 55528894341157) (lf 1144009971790233646) (lf 13154107460) (lf 55528894341157)) (node (lf 13624729795) (lf 6862972508620426952734) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 9371900854828492554298) (lf 1859779) (lf 1859779))) (node (node (lf 81605370651179753903570950) (lf 3490115) (lf 6493929535256949604372) (lf 81605370651179753903570950)) (node (lf 12550758539) (lf 1035940071326973957) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 9297942734051098345516) (lf 13893198019) (lf 13893198019)) (node (lf 811083) (lf 9371981933915436531796) (lf 811083) (lf 811083))) (node (node (lf 84022336846697872777953286) (lf 3309929) (lf 891795194960723990) (lf 84022336846697872777953286)) (node (lf 1080961229026328720) (lf 774706000279355420) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 963886882651390098) (lf 95663551856686) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 62129454063665) (lf 1022421579084578838) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6241394717) (lf 126450682527749) (lf 96768163708966) (lf 6241394717)) (node (lf 9224227823600260169882) (lf 139646432886812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1549287205854838808) (lf 1135006070466101300) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 13798732086115580952630) (lf 124807321092158) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 1106053) (lf 3162395) (lf 7010438366023221690382) (lf 1106053)) (node (lf 56628003282983) (lf 1135006070465789957) (lf 770128) (lf 56628003282983)) (node (lf 125908377247941) (lf 1134993975837900830) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041039229092) (lf 9298194943326812946490) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1140973581) (lf 3440975) (lf 7305649324896429572116) (lf 1140973581)) (node (lf 792728653582860428) (lf 1144027563506122757) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939107644646129676) (lf 837764094731173932) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056363) (lf 1135033558256894042) (lf 2056363) (lf 2056363))) (node (node (lf 2214797333) (lf 3252619) (lf 855768597904474138) (lf 2214797333)) (node (lf 1482805) (lf 810742494416699420) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400518164) (lf 927837186790375470) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958563) (lf 1022425977399590938) (lf 958563) (lf 958563))) (node (node (lf 17044242358287) (lf 963857190602063902) (lf 101166881374256) (lf 17044242358287)) (node (lf 3557138461) (lf 1035940071326973980) (lf 3557138461) (lf 3557138461)) (node (lf 104576584825608357357961290) (lf 1026932871938015286) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 135256306548920) (lf 15234482256) (lf 135256306548920) (lf 135256306548920))))) (node (node (node (node (lf 286739) (lf 14093884496544902529086) (lf 5682263784414951669772) (lf 286739)) (node (lf 87421577519247) (lf 954857687928700972) (lf 107764488110136) (lf 87421577519247)) (node (lf 69823216705583) (lf 1026938369496236060) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980353229) (lf 1035953265466703926) (lf 16980353229) (lf 16980353229))) (node (node (lf 1812062219) (lf 3260711) (lf 91268994875406) (lf 1812062219)) (node (lf 7046766629) (lf 131948911968263) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489704943750) (lf 9298086841542593069086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243913) (lf 7896161339924160348238) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812127763) (lf 3277145) (lf 9932767252) (lf 1812127763)) (node (lf 97318524477583) (lf 125353251864666) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104534031) (lf 7896161321232462676012) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980484301) (lf 1044959917515800588) (lf 16980484301) (lf 16980484301))) (node (node (lf 50031738740763) (lf 94560953008133) (lf 104464342564896) (lf 50031738740763)) (node (lf 34638441930791) (lf 95663551791132) (lf 34638441930791) (lf 34638441930791)) (node (lf 1761367) (lf 1080962874132054068) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 1022408385884373028) (lf 1859795) (lf 1859795)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 720652911562194956) (lf 7158066364012550996100)) (node (lf 10805829777) (lf 837765197128482862) (lf 12751454270) (lf 10805829777)) (node (lf 4228325409) (lf 1144046255204073500) (lf 4228325409) (lf 4228325409)) (node (lf 14832836769) (lf 7822347331036307374138) (lf 14832836769) (lf 14832836769))) (node (node (lf 81000834017446539126980612) (lf 3424567) (lf 8117459183229922230286) (lf 81000834017446539126980612)) (node (lf 3020251171) (lf 1080966174076698682) (lf 3020251171) (lf 3020251171)) (node (lf 15638012101) (lf 8855473070163815612446) (lf 15638012101) (lf 15638012101)) (node (lf 15638241449) (lf 9372081009808703979598) (lf 15638241449) (lf 15638241449))) (node (node (lf 83418980840614172431630340) (lf 3514795) (lf 8117288050842128351254) (lf 83418980840614172431630340)) (node (lf 7583703057) (lf 1135033558861054054) (lf 7583703057) (lf 7583703057)) (node (lf 12396716465226540187664) (lf 9298185928430976794668) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17114734831) (lf 1022405086275698708) (lf 17114734831) (lf 17114734831))) (node (node (lf 51129505521691) (lf 113254932381701) (lf 828752496758816804) (lf 51129505521691)) (node (lf 12416622745) (lf 1135006070465789980) (lf 12416622745) (lf 12416622745)) (node (lf 118211661586583) (lf 9371873829932193398836) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549845) (lf 1022421580829409328) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1630343) (lf 3326223) (lf 118756651761676) (lf 1630343)) (node (lf 125905692565667) (lf 918833288956182580) (lf 1044943972181082182) (lf 125905692565667)) (node (lf 1613893) (lf 9297942726354516951070) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 8855401027962940342330) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 96217938927759) (lf 3342661) (lf 6493947549655459119124) (lf 96217938927759)) (node (lf 3288703013) (lf 1144026463994478597) (lf 3288703013) (lf 3288703013)) (node (lf 51132727140427) (lf 810742496966901804) (lf 51132727140427) (lf 51132727140427)) (node (lf 1958125) (lf 1080981565830021206) (lf 1958125) (lf 1958125))) (node (node (lf 118208171548823) (lf 3285391) (lf 120956346138646) (lf 118208171548823)) (node (lf 3691421747) (lf 837756396002066460) (lf 3691421747) (lf 3691421747)) (node (lf 51132995624981) (lf 1144009971319881774) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577312605488242360368) (lf 1022435872735952918) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6241361933) (lf 131950321729564) (lf 104464745218086) (lf 6241361933)) (node (lf 1024059) (lf 963872580610506780) (lf 1024059) (lf 1024059)) (node (lf 14564384969) (lf 9298194940028278063156) (lf 14564384969) (lf 14564384969)) (node (lf 17114783975) (lf 16845881406) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1646727) (lf 3408159) (lf 675618015739559950) (lf 1646727)) (node (lf 88859811084653856798556166) (lf 1144013269854748679) (lf 127557845188696) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 7822257243650597011486) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 9372080998813587701818) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 3211601) (lf 91269397528596) (lf 2214731789)) (node (lf 1062944631225090188) (lf 1026937272199315540) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 9297996777246626889772) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194661) (lf 9371981942711529554020) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972959257) (lf 3219847) (lf 108861986488346) (lf 5972959257)) (node (lf 3825639445) (lf 927836086473162780) (lf 3825639445) (lf 3825639445)) (node (lf 121510330785941) (lf 9371900848231422787630) (lf 121510330785941) (lf 121510330785941)) (node (lf 974931) (lf 124804905287706) (lf 974931) (lf 974931))) (node (node (lf 52228882915343) (lf 1035914784774340638) (lf 882802289357127728) (lf 52228882915343)) (node (lf 11658900732827557789724) (lf 954876376337989660) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 104576584825607806998102042) (lf 1080977167783411766) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1024123) (lf 1022438076188426328) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1335429) (lf 140204310388927) (lf 8117234002149041668108) (lf 1335429)) (node (lf 7010483411371519295630) (lf 1026915279751708677) (lf 120958627840056) (lf 7010483411371519295630)) (node (lf 69823216607263) (lf 1144031961552699420) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825364451415) (lf 1080990361923141686) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 11476770955) (lf 3457325) (lf 792711606051405838) (lf 11476770955)) (node (lf 11342766245) (lf 139647037456438) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 8855392005370522796062) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404901) (lf 963883575995449422) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14161191059) (lf 3391835) (lf 120956211920916) (lf 14161191059)) (node (lf 105015105872015) (lf 138547391594586) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644899552838074382) (lf 9371900847131911159852) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 1022401787338113038) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957989897477251082) (lf 95666437472284) (lf 891800693458386976) (lf 85232590957989897477251082)) (node (lf 30239992635415) (lf 1135002771930857500) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 9297996781644673400884) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 124805576376356) (lf 2007157) (lf 2007157)))) (node (node (node (lf 565253) (lf 3260681) (lf 90169349013516) (lf 565253)) (node (lf 3422871587) (lf 954858787440328750) (lf 8560181070686570725444) (lf 3422871587)) (node (lf 3825606689) (lf 7527046288075924013086) (lf 3825606689) (lf 3825606689)) (node (lf 1802400) (lf 8855364999165921312826) (lf 1802400) (lf 1802400))) (node (node (lf 774698310208405636) (lf 3359035) (lf 9530114062) (lf 774698310208405636)) (node (lf 11745468587) (lf 1144016568860000314) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 9372026940224896368670) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 9371909876321398472788) (lf 909421) (lf 909421))) (node (node (lf 954846693886673028) (lf 3457381) (lf 7010555464011580047382) (lf 954846693886673028)) (node (lf 132503030849709) (lf 1135039055815114757) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107603027) (lf 9298239971626505338924) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 1022435872601735188) (lf 16040911055) (lf 16040911055))) (node (node (lf 1946378253) (lf 116557292929052) (lf 107763145932836) (lf 1946378253)) (node (lf 3959840795) (lf 113254932594716) (lf 3959840795) (lf 3959840795)) (node (lf 1108004270019068054) (lf 9298113875234985246772) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16443416757) (lf 11811971120) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 204805) (lf 3277077) (lf 127552744914956) (lf 204805)) (node (lf 125906229469349) (lf 954862082686615559) (lf 990900775981645894) (lf 125906229469349)) (node (lf 97926681115941660810297348) (lf 9297969747952281223198) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076771388835266596) (lf 1035930175722438714) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 113811198697611) (lf 3260743) (lf 6789122476433113088020) (lf 113811198697611)) (node (lf 90673421184014633310388236) (lf 963883579015348302) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 9371756731943835041836) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 9371972927815693402198) (lf 1941675) (lf 1941675))) (node (node (lf 963853893275631750) (lf 3457393) (lf 7010483408616565243930) (lf 963853893275631750)) (node (lf 3691405347) (lf 963857187447488540) (lf 3691405347) (lf 3691405347)) (node (lf 51133264076821) (lf 7896044228741662457902) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507124990184) (lf 15234940950) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 34636831121435) (lf 138547525812252) (lf 91265773994022) (lf 34636831121435)) (node (lf 8389091373) (lf 1080966172666970140) (lf 8389091373) (lf 8389091373)) (node (lf 14564384921) (lf 927843783054671926) (lf 14564384921) (lf 14564384921)) (node (lf 16577798329) (lf 1022435875957178438) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1646725) (lf 3211553) (lf 7010456380421731205134) (lf 1646725)) (node (lf 783718705347707014) (lf 113258757996598) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 98530627489893313900199942) (lf 8486340030305348829214) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563297027211302) (lf 9298086866831360507980) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5436088337) (lf 3375445) (lf 7231952420594004721684) (lf 5436088337)) (node (lf 34637904994343) (lf 1080980467727859796) (lf 34637904994343) (lf 34637904994343)) (node (lf 1062970472097464516) (lf 7896125292435443646508) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389501029) (lf 9298240003512342544486) (lf 8389501029) (lf 8389501029))) (node (node (lf 12416393367) (lf 3441021) (lf 10335535130) (lf 12416393367)) (node (lf 101716973740197) (lf 1026915279751708700) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 1035923578652672046) (lf 134704738771141) (lf 134704738771141)) (node (lf 111830139851395718072385586) (lf 1022408385615937568) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52231030431767) (lf 1144001175697211422) (lf 891809489551409200) (lf 52231030431767)) (node (lf 4228341791) (lf 1035941170838618140) (lf 4228341791) (lf 4228341791)) (node (lf 51133398294557) (lf 1080980466318344246) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072827) (lf 124809334472796) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 286725) (lf 1139548161054703836) (lf 2056286) (lf 286725)) (node (lf 86441664369572064459407374) (lf 94561624227845) (lf 118759067680816) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 116554273030172) (lf 4228243487) (lf 4228243487)) (node (lf 51132995575837) (lf 1035945568885194806) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 1646745) (lf 3195173) (lf 8117288046444081840142) (lf 1646745)) (node (lf 1384489) (lf 9060433974) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 9298077834343338311710) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266394310) (lf 1026932871938129996) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715085) (lf 3408215) (lf 104463537258516) (lf 10805715085)) (node (lf 91277957943850287122169894) (lf 1080981567239487574) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097415308) (lf 7822347323339725979692) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177957) (lf 1022405085738827788) (lf 16175177957) (lf 16175177957))) (node (node (lf 12416458905) (lf 3408255) (lf 792721500716531744) (lf 12416458905)) (node (lf 828761849185206420) (lf 810743593928343580) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 134704470204565) (lf 8855473078959908634670) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007219) (lf 1022435873407041568) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597575) (lf 1148555360443678910) (lf 82472767504396) (lf 1597575)) (node (lf 855771350710796430) (lf 1080958477495304236) (lf 891817186132803646) (lf 855771350710796430)) (node (lf 105015844126878) (lf 139646433181724) (lf 105015844126878) (lf 105015844126878)) (node (lf 69825364418639) (lf 7822338323837052616762) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 11476885643) (lf 3522863) (lf 855762000834707470) (lf 11476885643)) (node (lf 12416524453) (lf 963872583764852794) (lf 12416524453) (lf 12416524453)) (node (lf 5973352521) (lf 9298122870339612098590) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404841) (lf 1080977167783510094) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161240211) (lf 3195229) (lf 7010456384819777716246) (lf 14161240211)) (node (lf 8781505959783715618958) (lf 1135032458745249797) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130855776895118) (lf 9371909854331165917228) (lf 130855776895118) (lf 130855776895118)) (node (lf 8523735143) (lf 1130507969604599822) (lf 8523735143) (lf 8523735143))) (node (node (lf 102265185853586) (lf 8925921308) (lf 10738188320) (lf 102265185853586)) (node (lf 93696104730989123407757334) (lf 927840484519739420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 8855355988668131672116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564533) (lf 1022421580158320678) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 122887) (lf 3244301) (lf 8117423153333391573004) (lf 122887)) (node (lf 8338730055520019054755) (lf 1135002771930857477) (lf 118760409858116) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 8855211861385427648542) (lf 13356277955) (lf 13356277955)) (node (lf 811075) (lf 8486457139288823463994) (lf 811075) (lf 811075))) (node (node (lf 43432789811215) (lf 3350935) (lf 9530228750) (lf 43432789811215)) (node (lf 12550791339) (lf 112159112249420) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 7895990184446622285868) (lf 13893214411) (lf 13893214411)) (node (lf 1007727) (lf 1144030862041104468) (lf 1007727) (lf 1007727))) (node (node (lf 47830836387863) (lf 3457383) (lf 8117423158830949711894) (lf 47830836387863)) (node (lf 797232803100295312) (lf 1144052852273938437) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14295916691) (lf 810743596478529582) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762097385646) (lf 1022401787874983958) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 51129505521685) (lf 9060433948) (lf 8117360117232259432486) (lf 51129505521685)) (node (lf 1126004372998078618) (lf 126450682740764) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 48934106603545) (lf 9298122882434240004148) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986798679) (lf 124806918438968) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 598033) (lf 3277079) (lf 5903633721598635327502) (lf 598033)) (node (lf 8412526040113757855876) (lf 1035926877187244037) (lf 14496235600) (lf 8412526040113757855876)) (node (lf 117111747322053) (lf 86867458834462) (lf 117111747322053) (lf 117111747322053)) (node (lf 130307497435301) (lf 9298185936127558189114) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7600842271574581174406) (lf 3457357) (lf 6789140490831622602772) (lf 7600842271574581174406)) (node (lf 130304007577765) (lf 1135020364117164037) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344237589254090412032012) (lf 7527109346167288709164) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1859787) (lf 9372026971011221946454) (lf 1859787) (lf 1859787))) (node (node (lf 2214797335) (lf 3424627) (lf 96767358402586) (lf 2214797335)) (node (lf 12550824099) (lf 1134993975837704220) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726248130400632852) (lf 9371783754641110941742) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506990739632) (lf 1022413882771505178) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 34636831121423) (lf 810734803271188510) (lf 127554489745446) (lf 34636831121423)) (node (lf 368669) (lf 963882476215304220) (lf 368669) (lf 368669)) (node (lf 1777865) (lf 1080966172666970166) (lf 1777865) (lf 1777865)) (node (lf 15638143161) (lf 16845946950) (lf 15638143161) (lf 15638143161))))) (node (node (node (node (lf 155659) (lf 1139548161054703836) (lf 639588118269378572) (lf 155659)) (node (lf 88521357582479) (lf 918828890909671468) (lf 855785090578890808) (lf 88521357582479)) (node (lf 34638576148511) (lf 1135023662652096540) (lf 34638576148511) (lf 34638576148511)) (node (lf 12839492372788972978204) (lf 131948912263222) (lf 12839492372788972978204) (lf 12839492372788972978204))) (node (node (lf 1006739467) (lf 3326245) (lf 7305658328797149446158) (lf 1006739467)) (node (lf 7046766631) (lf 126452897726518) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 927828390697353246) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 9371972922318135263308) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 3178841) (lf 891794096388620308) (lf 1204243)) (node (lf 105015240155307) (lf 1144031961552699397) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523106831) (lf 8855364991469339918380) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484325) (lf 1022435872064864268) (lf 16980484325) (lf 16980484325))) (node (node (lf 32437673631771) (lf 3539327) (lf 101165807632416) (lf 32437673631771)) (node (lf 1098977826827436180) (lf 927837185984806940) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9002984002601856041108) (lf 9372026949020989390894) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023603) (lf 10738229280) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335443) (lf 3416479) (lf 693631314737446924) (lf 1335443)) (node (lf 2214846481) (lf 1144008872278605868) (lf 118760007204926) (lf 2214846481)) (node (lf 139650795946142) (lf 1135033558256893980) (lf 139650795946142) (lf 139650795946142)) (node (lf 12913148743045081579550) (lf 8855355991966666555450) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 42334217805837) (lf 3473717) (lf 882783598598979598) (lf 42334217805837)) (node (lf 15637881001) (lf 1026922978682372154) (lf 15637881001) (lf 15637881001)) (node (lf 14564270279) (lf 1144001175227154462) (lf 14564270279) (lf 14564270279)) (node (lf 132506789388489) (lf 9298194954321929224270) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46732801187861) (lf 3277151) (lf 6789122477532624715798) (lf 46732801187861)) (node (lf 62125695688749) (lf 1144039658604183652) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434513) (lf 1144008871808548908) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735087) (lf 15234875406) (lf 8523735087) (lf 8523735087))) (node (node (lf 18143888236565) (lf 112155286536197) (lf 96768029491236) (lf 18143888236565)) (node (lf 31339772813353) (lf 1026919677798285340) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415303) (lf 927840485325258804) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007253) (lf 1044959919260631078) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1171591) (lf 3211535) (lf 107761535320076) (lf 1171591)) (node (lf 88253503491431971867082756) (lf 1144009971924451374) (lf 972886377069412422) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 7600842271570151194654) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 963872580879171642) (lf 1859747) (lf 1859747))) (node (node (lf 81605370723237347941498886) (lf 3195205) (lf 6789077440436839301140) (lf 81605370723237347941498886)) (node (lf 1417261) (lf 1035940073407561804) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 9371729710346070769708) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 9298239993616737894484) (lf 811051) (lf 811051))) (node (node (lf 84023517438318590189256710) (lf 3359083) (lf 891795195900248086) (lf 84023517438318590189256710)) (node (lf 1080961229026295952) (lf 783713199668314140) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1744981) (lf 1035923578652377134) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 1130507970141470742) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1946329101) (lf 126450682527751) (lf 8560118003799113007142) (lf 1946329101)) (node (lf 483381) (lf 918836583665713180) (lf 483381) (lf 483381)) (node (lf 1549287205720621080) (lf 1144013269855060020) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 2089207) (lf 1022438074443595838) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1187975) (lf 3195163) (lf 7305586271203111387150) (lf 1187975)) (node (lf 56628540153895) (lf 1135006071070359604) (lf 15570108496) (lf 56628540153895)) (node (lf 7822338331541218279556) (lf 1144001175226859550) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8707908163813707907236) (lf 9371981919621785370682) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 2214731791) (lf 3457359) (lf 738671708118220820) (lf 2214731791)) (node (lf 1062946280693907620) (lf 1144027564110495822) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114897932) (lf 8412553061706957799468) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1663147) (lf 1135039055815114842) (lf 1663147) (lf 1663147))) (node (node (lf 3825410069) (lf 3309943) (lf 104463939911706) (lf 3825410069)) (node (lf 3557187621) (lf 94561624227868) (lf 3557187621) (lf 3557187621)) (node (lf 119311307530437) (lf 9298086850338686091310) (lf 119311307530437) (lf 119311307530437)) (node (lf 958547) (lf 124804905173018) (lf 958547) (lf 958547))) (node (node (lf 34636696870935) (lf 963857190736281630) (lf 7231979457584931782704) (lf 34636696870935)) (node (lf 8389042221) (lf 1080976068271767580) (lf 8389042221) (lf 8389042221)) (node (lf 104576584825608357357961242) (lf 1080976068271767606) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1108019664322756792) (lf 127558583386192) (lf 1108019664322756792) (lf 1108019664322756792))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544902398014) (lf 5903624713299868942348) (lf 77978150488493595035746308)) (node (lf 105014032031895) (lf 963864887183458348) (lf 12348686392) (lf 105014032031895)) (node (lf 69823216705567) (lf 1035945568885194780) (lf 69823216705567) (lf 69823216705567)) (node (lf 139103053717709) (lf 1080989262411497526) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 5033287691) (lf 3309863) (lf 7010555459613533536270) (lf 5033287691)) (node (lf 3825606697) (lf 131950455947318) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 9371873817837565493278) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 954876376740692046) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10134659219) (lf 3293529) (lf 972858889681436692) (lf 10134659219)) (node (lf 105015240155279) (lf 126450683035653) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232104501263) (lf 954857685043019820) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484269) (lf 15234859020) (lf 16980484269) (lf 16980484269))) (node (node (lf 85231410240267290920763402) (lf 94566925828124) (lf 882793493264105504) (lf 85231410240267290920763402)) (node (lf 34638441930775) (lf 1026916379263352860) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775721031) (lf 1135006070465806388) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 1130507971080994852) (lf 1859763) (lf 1859763)))) (node (node (node (lf 106501) (lf 3178761) (lf 8117288045344570212364) (lf 106501)) (node (lf 88521290481808) (lf 918829986595848197) (lf 127556100358206) (lf 88521290481808)) (node (lf 466993) (lf 1144052852273938460) (lf 466993) (lf 466993)) (node (lf 1802456) (lf 7896134307331279798330) (lf 1802456) (lf 1802456))) (node (node (lf 81000834017453136398098436) (lf 3473719) (lf 891790797853736974) (lf 81000834017453136398098436)) (node (lf 3959791659) (lf 1135009369000722437) (lf 3959791659) (lf 3959791659)) (node (lf 15638143177) (lf 9298194927933650157598) (lf 15638143177) (lf 15638143177)) (node (lf 16175145161) (lf 963886874530332756) (lf 16175145161) (lf 16175145161))) (node (node (lf 117110136283283) (lf 3375461) (lf 720658410059857942) (lf 117110136283283)) (node (lf 91882494582086001678942224) (lf 1135033558995271782) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12396716465226405969936) (lf 9371972904725949218860) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175194319) (lf 1022418280415428628) (lf 16175194319) (lf 16175194319))) (node (node (lf 15944730714125) (lf 113258757996572) (lf 101166076067876) (lf 15944730714125)) (node (lf 101716906541208) (lf 1144013269854748700) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804116066455) (lf 954862083089530932) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549813) (lf 1022425978875985968) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 204807) (lf 3178773) (lf 990868890144440332) (lf 204807)) (node (lf 125906229436579) (lf 927840488210939956) (lf 13288210502) (lf 125906229436579)) (node (lf 55531042086981) (lf 7527082316872943042590) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 9298122885732774887482) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 113810124972175) (lf 3162439) (lf 693635712783958036) (lf 113810124972175)) (node (lf 26941055082509) (lf 1144026464464650316) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 8412526040109193527340) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941731) (lf 1135024762163773526) (lf 1941731) (lf 1941731))) (node (node (lf 118208171532435) (lf 3375473) (lf 10067099670) (lf 118208171532435)) (node (lf 3959857203) (lf 918821190502694940) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 7527109347266800336942) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577312604388730732592) (lf 1022438071759241238) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1302559) (lf 131950455947292) (lf 107763280150566) (lf 1302559)) (node (lf 3959857181) (lf 102260621656092) (lf 3959857181) (lf 3959857181)) (node (lf 1777879) (lf 9298239976024551850036) (lf 1777879) (lf 1777879)) (node (lf 17114783959) (lf 15235317828) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1187973) (lf 3490079) (lf 82472901722126) (lf 1187973)) (node (lf 127004935774371) (lf 102263507337270) (lf 14764720220) (lf 127004935774371)) (node (lf 8412670172896167501956) (lf 7896044219945569435678) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273252903) (lf 7822347340931912024140) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288473613) (lf 3244369) (lf 8117360107336654782484) (lf 3288473613)) (node (lf 1062946280693858444) (lf 1026937269984591879) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121509793800333) (lf 9371783753541599313964) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389533805) (lf 9298240002412830916708) (lf 8389533805) (lf 8389533805))) (node (node (lf 5973155865) (lf 3375485) (lf 10335420442) (lf 5973155865)) (node (lf 31339638464533) (lf 954857684640038940) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 8855401021365870575662) (lf 117112149942421) (lf 117112149942421)) (node (lf 974899) (lf 137999044821018) (lf 974899) (lf 974899))) (node (node (lf 52231030431771) (lf 1080950781048127518) (lf 8117450194722365145136) (lf 52231030431771)) (node (lf 1564735) (lf 963883575726948380) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1135020364117164086) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 124809066037336) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1597573) (lf 140204511772910) (lf 666609716973174796) (lf 1597573)) (node (lf 720663361889681550) (lf 1026915281966759980) (lf 12348801080) (lf 720663361889681550)) (node (lf 105015911243935) (lf 125351037190172) (lf 105015911243935) (lf 105015911243935)) (node (lf 52232909938719) (lf 1135039055815114806) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 13624254603) (lf 3359023) (lf 96766553096206) (lf 13624254603)) (node (lf 11879653543) (lf 918836587491065914) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 9298113863140357341214) (lf 7047028807) (lf 7047028807)) (node (lf 15638257893) (lf 8486466157483194499150) (lf 15638257893) (lf 15638257893))) (node (node (lf 10403111059) (lf 3440987) (lf 9932881940) (lf 10403111059)) (node (lf 7010555477762724118670) (lf 138547525812314) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 113813078204559) (lf 963864884297777196) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211047) (lf 1130488178395004942) (lf 7584211047) (lf 7584211047))) (node (node (lf 102815008776339) (lf 95666571690012) (lf 87967239110688) (lf 102815008776339)) (node (lf 34638307581975) (lf 1144009971319816220) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641470487) (lf 9371783757939645825076) (lf 52232641470487) (lf 52232641470487)) (node (lf 8389566565) (lf 1044959919126413348) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1155205) (lf 3293449) (lf 7231916387398939181068) (lf 1155205)) (node (lf 11208532131) (lf 963865986695086126) (lf 108864805060676) (lf 11208532131)) (node (lf 1441185969377509408) (lf 7822194193255813709854) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1769632) (lf 9298086856935755857978) (lf 1769632) (lf 1769632))) (node (node (lf 918813498284261508) (lf 3391803) (lf 972855591146553358) (lf 918813498284261508)) (node (lf 11611234467) (lf 954875276826345477) (lf 11611234467) (lf 11611234467)) (node (lf 6107537483) (lf 9372080983420424912926) (lf 6107537483) (lf 6107537483)) (node (lf 893027) (lf 1026937269984641108) (lf 893027) (lf 893027))) (node (node (lf 7822230218758660702340) (lf 3506533) (lf 7231916392896497319958) (lf 7822230218758660702340)) (node (lf 132503030849705) (lf 1135039056419192944) (lf 132503030849705) (lf 132503030849705)) (node (lf 6107619411) (lf 9372026947921477763116) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 1022438071625023508) (lf 16040911023) (lf 16040911023))) (node (node (lf 51129237069837) (lf 117653515763717) (lf 120957285662756) (lf 51129237069837)) (node (lf 94905178124557991190806554) (lf 116553870131228) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076770979996205891734) (lf 9371900851529957670964) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 15235153968) (lf 2023543) (lf 2023543)))) (node (node (node (lf 335877) (lf 3326229) (lf 5903624714399380570126) (lf 335877)) (node (lf 125906229502117) (lf 963869285229969460) (lf 120959567364166) (lf 125906229502117)) (node (lf 117111478853827) (lf 9371756724247253647390) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307766132933) (lf 1080966172667232314) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 113811198828687) (lf 3342663) (lf 720657309608706068) (lf 113811198828687)) (node (lf 97318390292645) (lf 113258758094926) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132727140365) (lf 837764092583657516) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958115) (lf 8855473100950141190230) (lf 1958115) (lf 1958115))) (node (node (lf 963857191877664902) (lf 3482023) (lf 8117288053041151606810) (lf 963857191877664902)) (node (lf 3691405331) (lf 86867458637852) (lf 3691405331) (lf 3691405331)) (node (lf 48933972254741) (lf 837765194242801710) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587504) (lf 16845553686) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 52229017165851) (lf 139646432673797) (lf 11140726822) (lf 52229017165851)) (node (lf 8389091357) (lf 1135009369000722460) (lf 8389091357) (lf 8389091357)) (node (lf 14564368585) (lf 963872580610506806) (lf 14564368585) (lf 14564368585)) (node (lf 16577667257) (lf 1022438074980466758) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1253521) (lf 3244321) (lf 84671925010446) (lf 1253521)) (node (lf 8486285992611741450374) (lf 116557158711350) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 8855274911780210950174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805324288167) (lf 954875277229064268) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5436219409) (lf 3424597) (lf 828743700665794580) (lf 5436219409)) (node (lf 26941189316623) (lf 1135023662652096517) (lf 26941189316623) (lf 26941189316623)) (node (lf 990904631520952460) (lf 918828888023990316) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7315693645) (lf 9372081023002843512934) (lf 7315693645) (lf 7315693645))) (node (node (lf 14563877015) (lf 3473789) (lf 127553684439066) (lf 14563877015)) (node (lf 101716973740181) (lf 1035922479140667420) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311307415701) (lf 1080959575597465646) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023669) (lf 1022418281220735008) (lf 2023669) (lf 2023669))) (node (node (lf 52231030431759) (lf 1144001175831429150) (lf 108863462883376) (lf 52231030431759)) (node (lf 8523341883) (lf 1080977167783411740) (lf 8523341883) (lf 8523341883)) (node (lf 68725718605901) (lf 1135023662652096566) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089211) (lf 1044959922884509788) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 548869) (lf 139105000128748) (lf 15571116136) (lf 548869)) (node (lf 88521357615255) (lf 94566925910060) (lf 120958090969136) (lf 88521357615255)) (node (lf 8523341871) (lf 1026937269984591900) (lf 8523341871) (lf 8523341871)) (node (lf 68725718556701) (lf 1080981565829988406) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 1646761) (lf 3227941) (lf 720654012013346830) (lf 1646761)) (node (lf 2751782949) (lf 125351036895237) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 9371864810638310735902) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394278) (lf 1135019264605634636) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456909) (lf 3424599) (lf 7305793440084505690132) (lf 11879456909)) (node (lf 91277957943850287122169870) (lf 1135024762163740677) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1695823) (lf 7896134299634698403884) (lf 1695823) (lf 1695823)) (node (lf 16980517101) (lf 1022418279878557708) (lf 16980517101) (lf 16980517101))) (node (node (lf 14563942553) (lf 3441023) (lf 792721501656055840) (lf 14563942553)) (node (lf 1098979476296319140) (lf 95661135872028) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002018649834406084) (lf 9298194936729743179822) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056439) (lf 1022438072430329888) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1204363) (lf 3162371) (lf 6493947545257412608012) (lf 1204363)) (node (lf 1318945) (lf 1135001672419213317) (lf 108864402407486) (lf 1318945)) (node (lf 139650796044462) (lf 1080989262411497500) (lf 139650796044462) (lf 139650796044462)) (node (lf 52232641437727) (lf 7896125300132025040954) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 13624369291) (lf 3309873) (lf 104463134605326) (lf 13624369291)) (node (lf 15637749925) (lf 963872583899070522) (lf 15637749925) (lf 15637749925)) (node (lf 7047094345) (lf 9371909846634584522782) (lf 7047094345) (lf 7047094345)) (node (lf 15638257865) (lf 1135020364117262414) (lf 15638257865) (lf 15638257865))) (node (node (lf 7748434236364146507923) (lf 3342685) (lf 693636812295585814) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 1135032459349426276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130855776862350) (lf 1026915279752085548) (lf 130855776862350) (lf 130855776862350)) (node (lf 7449927759) (lf 124804099866638) (lf 7449927759) (lf 7449927759))) (node (node (lf 102265185853578) (lf 102258473926661) (lf 127554087092256) (lf 102265185853578)) (node (lf 93696104730988573316399126) (lf 954862082686615580) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511405016791359471638) (lf 9298077846437966217268) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852433461) (lf 1022425978204897318) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 188423) (lf 3260685) (lf 855760901323079692) (lf 188423)) (node (lf 1351717) (lf 1135002772535476270) (lf 990899676470018116) (lf 1351717)) (node (lf 13624713411) (lf 9297933719155262193694) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 8855392020763685584954) (lf 1876195) (lf 1876195))) (node (node (lf 43433863667727) (lf 3522881) (lf 127552879132686) (lf 43433863667727)) (node (lf 11745452171) (lf 1026932871938015237) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 783720899202629676) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 9371972926716181774420) (lf 909387) (lf 909387))) (node (node (lf 47832447000599) (lf 3506535) (lf 855766398881218582) (lf 47832447000599)) (node (lf 1080961229026328744) (lf 1144052852743716988) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134467) (lf 9297969756748374245422) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 1130488178931875862) (lf 1974385) (lf 1974385))) (node (node (lf 2214830093) (lf 125351036682245) (lf 792724800190939174) (lf 2214830093)) (node (lf 1126004372998013082) (lf 131948911968284) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12691760790363645214744) (lf 9371909858729212428340) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7986798647) (lf 15235219512) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 598041) (lf 3293463) (lf 6124994650483552600078) (lf 598041)) (node (lf 1368103) (lf 1035926879268028468) (lf 120952588042320) (lf 1368103)) (node (lf 125907840344261) (lf 1026907583170396190) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705543946405) (lf 9371972912422530613306) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7600842271574514024582) (lf 3490125) (lf 7010501419716539875348) (lf 7600842271574514024582)) (node (lf 130304007577741) (lf 1135020364721520718) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827885064449117683724) (lf 7822257251347178405932) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859755) (lf 9372081014206750490710) (lf 1859755) (lf 1859755))) (node (node (lf 3825410071) (lf 3473779) (lf 101165404979226) (lf 3825410071)) (node (lf 12550824083) (lf 1144001175226662940) (lf 12550824083) (lf 12550824083)) (node (lf 102762974708232082422267924) (lf 8855355985369596788782) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974965) (lf 1022418280818081818) (lf 974965) (lf 974965))) (node (node (lf 52229017165839) (lf 918821194462494750) (lf 8117396151526836600880) (lf 52229017165839)) (node (lf 1024045) (lf 112156226453532) (lf 1024045) (lf 1024045)) (node (lf 1777817) (lf 1135009369000722486) (lf 1777817) (lf 1777817)) (node (lf 135256306680024) (lf 124809065988176) (lf 135256306680024) (lf 135256306680024))))) (node (node (node (node (lf 286731) (lf 2089087) (lf 639588119208902668) (lf 286731)) (node (lf 105014166282391) (lf 927836086473162757) (lf 104465953177656) (lf 105014166282391)) (node (lf 69823216705591) (lf 1144030862041055260) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832804045) (lf 138546787336246) (lf 14832804045) (lf 14832804045))) (node (node (lf 1812045835) (lf 3162407) (lf 747675608838094862) (lf 1812045835)) (node (lf 3288670245) (lf 131948911968261) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 8486430102297896402974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243941) (lf 9298239989218691383372) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1543675923) (lf 3211609) (lf 108861583835156) (lf 1543675923)) (node (lf 97318524510351) (lf 1144031962022789206) (lf 97318524510351) (lf 97318524510351)) (node (lf 61029271347279) (lf 9298086849239174463532) (lf 61029271347279) (lf 61029271347279)) (node (lf 15906676941) (lf 1022438071088152588) (lf 15906676941) (lf 15906676941))) (node (node (lf 50029859676187) (lf 138547525812229) (lf 8117423164328507850784) (lf 50029859676187)) (node (lf 1098979476296204436) (lf 954858784151683100) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9003002017000365523092) (lf 9372080992216517935150) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056419) (lf 15235022880) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597587) (lf 3514795) (lf 84671790792716) (lf 1597587)) (node (lf 10625473221738958618640) (lf 810743599364210734) (lf 990896377935134782) (lf 10625473221738958618640)) (node (lf 516129) (lf 1144040757645852700) (lf 516129) (lf 516129)) (node (lf 12913288357382577569822) (lf 9298077849736501100602) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 80999653353768227677749252) (lf 3359031) (lf 107761669537806) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 1035930177802911802) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 9298185920734395400222) (lf 15638012103) (lf 15638012103)) (node (lf 132506789388457) (lf 9371981930616901648462) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 83417800140907063963435012) (lf 3318163) (lf 7010483406417541988374) (lf 83417800140907063963435012)) (node (lf 7583703087) (lf 1144039658738401380) (lf 7583703087) (lf 7583703087)) (node (lf 12396576851988690042896) (lf 8486529189186280128556) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7449731119) (lf 16845488142) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143888236557) (lf 112159112134684) (lf 7010591500505180471332) (lf 18143888236557)) (node (lf 11511025036863824265240) (lf 1035926877187244060) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441649815) (lf 8855364995867386429492) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007221) (lf 15235072038) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1237127) (lf 3244303) (lf 76972122832908) (lf 1237127)) (node (lf 88255274378863047984037892) (lf 98964972421172) (lf 990900775847329862) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 783713202621235230) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 8412679170193105797178) (lf 1876069) (lf 1876069))) (node (node (lf 81605370723245044590043142) (lf 3227973) (lf 675621314274443284) (lf 81605370723245044590043142)) (node (lf 24741897609229) (lf 1135019264605519877) (lf 24741897609229) (lf 24741897609229)) (node (lf 927853687049044106) (lf 6862999537914772619308) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 614443) (lf 9372026969911710318676) (lf 614443) (lf 614443))) (node (node (lf 84023517546404981246148614) (lf 3391851) (lf 82469680971798) (lf 84023517546404981246148614)) (node (lf 1080961228892078224) (lf 810734797835190300) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48933972369429) (lf 1080959575597170734) (lf 48933972369429) (lf 48933972369429)) (node (lf 13577312605488510992432) (lf 1022425977131155478) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 51129237020685) (lf 126452897726492) (lf 101166210285606) (lf 51129237020685)) (node (lf 483373) (lf 927843783054671900) (lf 483373) (lf 483373)) (node (lf 14564384981) (lf 9298185932829023305780) (lf 14564384981) (lf 14564384981)) (node (lf 2023655) (lf 138001460740158) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1253511) (lf 3277083) (lf 675618014800035854) (lf 1253511)) (node (lf 56628540203047) (lf 1144013269854748677) (lf 120960775323736) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 7527109338470707314718) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003056068993060733092) (lf 9298239979323086733370) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 3288473615) (lf 3490127) (lf 8117306064141126238228) (lf 3288473615)) (node (lf 8707655931444491223180) (lf 963886877416013908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 8486340038001930223660) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023323630321834) (lf 1144046255204073562) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972893717) (lf 3449251) (lf 107762474844186) (lf 5972893717)) (node (lf 3557187605) (lf 837764092583575580) (lf 3557187605) (lf 3557187605)) (node (lf 119311307530389) (lf 954858784554647598) (lf 119311307530389) (lf 119311307530389)) (node (lf 958515) (lf 1022435873004388378) (lf 958515) (lf 958515))) (node (node (lf 52228882915351) (lf 86870344810526) (lf 855780692532379696) (lf 52228882915351)) (node (lf 8389042205) (lf 1135019264605519900) (lf 8389042205) (lf 8389042205)) (node (lf 104576584825608357357895706) (lf 1135019264605519926) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 135255501242552) (lf 1859664) (lf 135255501242552) (lf 135255501242552))))) (node (node (node (node (lf 1138821) (lf 14093884496544365527102) (lf 6051198665889813790732) (lf 1138821)) (node (lf 105014032031887) (lf 94564040146949) (lf 972878680890736696) (lf 105014032031887)) (node (lf 69823216672815) (lf 1080981565829988380) (lf 69823216672815) (lf 69823216672815)) (node (lf 138553297895628) (lf 1135032458745249846) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 9597722763) (lf 3326247) (lf 7305703364793423233038) (lf 9597722763)) (node (lf 7046832169) (lf 138546787041285) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 7896161313535881281566) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227497) (lf 9298113889528636407886) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403094675) (lf 3342681) (lf 118757188632596) (lf 10403094675)) (node (lf 131404458762415) (lf 131950321729626) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644900102929465414) (lf 8412670155297269645356) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906480301) (lf 16845471756) (lf 15906480301) (lf 15906480301))) (node (node (lf 85232590831888008332066826) (lf 94560953008135) (lf 107762877497376) (lf 85232590831888008332066826)) (node (lf 31339772698647) (lf 1035923578652311580) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317923927) (lf 8412553066105004310580) (lf 65427317923927) (lf 65427317923927)) (node (lf 1728691) (lf 1130512369127571492) (lf 1728691) (lf 1728691)))) (node (node (node (lf 172037) (lf 3211529) (lf 720652912501719052) (lf 172037)) (node (lf 2617548835) (lf 918829990421299246) (lf 891820483728162884) (lf 2617548835)) (node (lf 466977) (lf 6420241643651337650206) (lf 466977) (lf 466977)) (node (lf 14765719712) (lf 927843783860142138) (lf 14765719712) (lf 14765719712))) (node (node (lf 112711552835723) (lf 3522871) (lf 108861181181966) (lf 112711552835723)) (node (lf 3959808043) (lf 1135009369605242938) (lf 3959808043) (lf 3959808043)) (node (lf 1044953874296258756) (lf 9371981904228622581790) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175145129) (lf 8855401042256591503444) (lf 16175145129) (lf 16175145129))) (node (node (lf 117110136316053) (lf 3391845) (lf 87970996813846) (lf 117110136316053)) (node (lf 97318524526761) (lf 1144040758115811430) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728595) (lf 9298194935630231552044) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 1022425976996937748) (lf 16175194287) (lf 16175194287))) (node (node (lf 1946378261) (lf 116553869918213) (lf 104464611000356) (lf 1946378261)) (node (lf 1531963) (lf 102258474139676) (lf 1531963) (lf 1531963)) (node (lf 1108004270019068102) (lf 8412670159695316156468) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16443547861) (lf 124806381568048) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 598023) (lf 3195157) (lf 120955675049996) (lf 598023)) (node (lf 99517413531813) (lf 954862082686615557) (lf 972886377472131142) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 7896017198347805163550) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598382910851810972958756) (lf 9371909862027747311674) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 113811198713999) (lf 3211591) (lf 84672327663636) (lf 113811198713999)) (node (lf 3288702989) (lf 954876379626373198) (lf 3288702989) (lf 3288702989)) (node (lf 51132458688581) (lf 8855247897879028072492) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056429) (lf 1144031961552732246) (lf 2056429) (lf 2056429))) (node (node (lf 711652314142883974) (lf 3408241) (lf 127553416003606) (lf 711652314142883974)) (node (lf 3557187619) (lf 927828389891653660) (lf 3557187619) (lf 3557187619)) (node (lf 51133264076869) (lf 7600896323561772761134) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192074417) (lf 124804636852246) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 18144022454295) (lf 138546786828293) (lf 891803991993270310) (lf 18144022454295)) (node (lf 8389091381) (lf 1026922976333217820) (lf 8389091381) (lf 8389091381)) (node (lf 14564384921) (lf 9372026952319524274228) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 16845930564) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1253509) (lf 3522847) (lf 5903651735997144842254) (lf 1253509)) (node (lf 127005338443943) (lf 112155286749189) (lf 127558113624156) (lf 127005338443943)) (node (lf 1630279) (lf 837756398149779486) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 927853679464792140) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5435957261) (lf 3260753) (lf 96766955749396) (lf 5435957261)) (node (lf 1433647) (lf 1035944469373550597) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 7600977387255553949740) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194637) (lf 9372026978707803340900) (lf 7584194637) (lf 7584194637))) (node (node (lf 10268893333) (lf 3391869) (lf 118757591285786) (lf 10268893333)) (node (lf 3557072917) (lf 963864884028997660) (lf 3557072917) (lf 3557072917)) (node (lf 121510599237829) (lf 9298122879135705120814) (lf 121510599237829) (lf 121510599237829)) (node (lf 811091) (lf 15234973722) (lf 811091) (lf 811091))) (node (node (lf 34636696838159) (lf 1134993975837704197) (lf 107763951239216) (lf 34636696838159)) (node (lf 4228341815) (lf 113255738097692) (lf 4228341815) (lf 4228341815)) (node (lf 51133398294605) (lf 116554273030198) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007707) (lf 15235481688) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 1138823) (lf 1148555360443678910) (lf 81373255860236) (lf 1138823)) (node (lf 855771900802187414) (lf 1035922479140667397) (lf 127555697705016) (lf 855771900802187414)) (node (lf 140200551866543) (lf 126450683035676) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451407) (lf 1144046255204073526) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 10403045515) (lf 3408175) (lf 828740402130911246) (lf 10403045515)) (node (lf 12416524455) (lf 927843783054671877) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 963857187716382750) (lf 5436416069) (lf 5436416069)) (node (lf 128108608659625) (lf 8855401038958056620110) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 12013723795) (lf 3473755) (lf 127553281785876) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 1035953265466703877) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130855776895174) (lf 8412679162496524402732) (lf 130855776895174) (lf 130855776895174)) (node (lf 8523751535) (lf 1022405085873045518) (lf 8523751535) (lf 8523751535))) (node (node (lf 102815008776331) (lf 98959536390149) (lf 1044923081460154400) (lf 102815008776331)) (node (lf 93694038668630720082395158) (lf 98959670804508) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 52232641372183) (lf 7600977391653600460852) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566549) (lf 15235055652) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1220741) (lf 3326217) (lf 792710505600253964) (lf 1220741)) (node (lf 12013838499) (lf 95666437832750) (lf 107758448410692) (lf 12013838499)) (node (lf 1597507) (lf 7895981169550786134046) (lf 1597507) (lf 1597507)) (node (lf 14765719712) (lf 9371873833230728282170) (lf 14765719712) (lf 14765719712))) (node (node (lf 918828891447050372) (lf 3440955) (lf 118756785979406) (lf 918828891447050372)) (node (lf 12550774955) (lf 954875280114745420) (lf 12550774955) (lf 12550774955)) (node (lf 6107553867) (lf 6862972516317008347180) (lf 6107553867) (lf 6107553867)) (node (lf 893003) (lf 1035944469373599828) (lf 893003) (lf 893003))) (node (node (lf 954862087049461892) (lf 3359079) (lf 8117360108436166410262) (lf 954862087049461892)) (node (lf 132503030849681) (lf 1135039056553410672) (lf 132503030849681) (lf 132503030849681)) (node (lf 6107586627) (lf 9372080991117006307372) (lf 6107586627) (lf 6107586627)) (node (lf 17114718415) (lf 124804502634516) (lf 17114718415) (lf 17114718415))) (node (node (lf 6241361947) (lf 117656804573212) (lf 11006623780) (lf 6241361947)) (node (lf 105015911276699) (lf 117653515976732) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108004270018969750) (lf 963869282344288308) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8523800679) (lf 11812167728) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 598021) (lf 3162391) (lf 666610816484802574) (lf 598021)) (node (lf 6641602578041397330052) (lf 98964972716084) (lf 13288325190) (lf 6641602578041397330052)) (node (lf 117111747289283) (lf 837756396002263070) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307766132901) (lf 1135009369000984634) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 6420178585566483398790) (lf 3375437) (lf 8117288049742616723476) (lf 6420178585566483398790)) (node (lf 97318390292621) (lf 1026933973664432206) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 1026915279751790636) (lf 59928820162573) (lf 59928820162573)) (node (lf 2056431) (lf 9298194958719975735382) (lf 2056431) (lf 2056431))) (node (node (lf 963857191810515078) (lf 3506545) (lf 720660609083113498) (lf 963857191810515078)) (node (lf 12550840499) (lf 1026907583170199580) (lf 12550840499) (lf 12550840499)) (node (lf 64327403610133) (lf 8486340039101441851438) (lf 64327403610133) (lf 64327403610133)) (node (lf 1085498367919587504) (lf 1022405086678351898) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 18144022421519) (lf 139646903238684) (lf 118758396592166) (lf 18144022421519)) (node (lf 434221) (lf 1144016568389681180) (lf 434221) (lf 434221)) (node (lf 1777877) (lf 102260621656118) (lf 1777877) (lf 1777877)) (node (lf 16443580633) (lf 124807858077766) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 1384593) (lf 3277089) (lf 6493974567954688507918) (lf 1384593)) (node (lf 1035920284480454790) (lf 117656670355510) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821735768226848774) (lf 9297996769550045495326) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608413863) (lf 9298113888429124780108) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9731956877) (lf 3473749) (lf 828743701605318676) (lf 9731956877)) (node (lf 34637904994319) (lf 1135023663256404052) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062962225558880396) (lf 8412634126500250615852) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315693613) (lf 9372081028500401651824) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805780629) (lf 3506557) (lf 738678305187987488) (lf 10805780629)) (node (lf 101716973625493) (lf 1080958476085461020) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 1135002771931217966) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056437) (lf 1022421579755667488) (lf 2056437) (lf 2056437))) (node (node (lf 86441664369572614550798358) (lf 783720902088310828) (lf 990888681219424304) (lf 86441664369572614550798358)) (node (lf 4228309039) (lf 1135020364117164060) (lf 4228309039) (lf 4228309039)) (node (lf 51133398229021) (lf 1144030862041055286) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056379) (lf 15235514460) (lf 2056379) (lf 2056379)))))))
set_option maxRecDepth 524288 in
private def p35894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x365e36f8b298d6a1d6a556c6df0ec2365c3ff8b2907ce0f4c6768aad15564f3a594cd970ffe39945938b2901120d0c1e78d3295c3365c3c3877f0fd21adc35a8fc9086e2b847c84d978f0e1ffc3bf93cd1b2e1fac7e48187086e3e426cbc6ab0766365c73283cd1b9d365e1d986ab07c60f4c6cb53cd8f0e1dfc3f381890fd12b8637486df0ec23fc49e6810901124b140268fe50a463cbc2868ae0a7af01a412793d5910a20da41dc49b10754f469e88838a7a724449e8c96b11e94f3e1a18088907701a441d8953122617329e6cff10dd2010c01e84ff1fae3c5c26d8ac8a7970dac1da53c9809a0c9a597c84f110f25ac4434b2d965a2cbc04441a7831202220d2c1a7004e06929e3c61f1d414f1624485d70b724f0e0bc863ca7831cdc1914591a5061e7c35f88028b1316243c18590a77f0d9c1b29352a6c31ff43a0936091831fdc1ac8193252e17b446088c912454eae3e493aaa60b1fec98253bd92de241a477c93311dd4eee46488c0916b22d49dcc95d12894ede1958306a76b122434253b386520c7a9d8c4791fc54ebe3ff88070f0a0f0a991c6f926454c463219310a75b1efc3928810a75705241d353a988f219da9d3c68f0e9d4e9626284faa74712cc044486b92e221aa976d2ed00d122e649788b8a74314f42d253858b9e4e129cfc7090eb54e7638f8832a7371c7c40853998e6e1d829cbc9510da14e56399881ca7271cdc18f53918faa20729c7c47924bd25de3f987c1102920b64168976a71b14ac3a8538b8fee12f43809328a7130b14377538781ba14929a1c46b09f520ce3fb937910664d0a9b8d371120d4e162a085baa7071e143cb858a92331ffc162841f0e820f0c3c688249067246440888330ece25d44015381930624629a1c7f70bde17b43639342902f1fd440b537f8e56205a9bec73310454dee3e18814a6f31fcc4c08985106620b44ba891b0bde17b435f876d10054dde08e815ea6eb1ecc2c545bf8a861514019434b8ffe10844124347869601fc1a345b98b7e1e2c2dc48138e5a1fd43e1841710254dce39a86eea6e325bc4c3536f899a132c019536d8fea200c4529368a6d7122428f53698fea1efc3928812a6cf190c33d53658c921cec24487d70d154d8e262932ea6c3107c40f535f85420a6c335466d8dca021c150829b0cd949f6324864d04f92536419894d0da12486490927d255520be4178920a6bb1784044535b8c024d5a9acc7010bfa4d5e30f87f526ae200c4ba88331232260494d53578c3e12fc39587f50ece1db440892a30bd54d564bc891aa6a713242638032a6a32044951d2a312354d3e01781a2a69b029c227812500654d2e38a82eca6930cc43a753478d1e19e29a2d317130d4d0e3b98810a683192c3268032a67f1f043128810a67b25f4472c95d11c94cee309871310154ce637c852b097602b4274533792ee25e44ab5335a4fe2552999c6f926261d3c998c89d13062552997c71725b14cb625e87f526514cae29d85f70bd54ca64c2882d1236260441989750bfa200c3b685eaa64f1c7c992c7f5102519b636c84c5099619ac33687b708d94c8e1988750a643191c3d8870d0cd54c7e06e82c5083a0c8a98ec2c506454bee323871125b1229697d8980906320c4452530b8fea0ac4985531b886a0e8298cc67911424c5e4b78942a62b0adc182531385620cb4182531188f219ea987c94512ba2422986c10706994c2e203832b10324bdc18253098da2247c4ae8950a60f14e42d148118fea2042982c61110194c062f584e926022462981c9812603260c46f52ff856e0cbc18252fd92324bee4c18974a5f3257445152f7914625744c452f581ce0394013807d02b14bce13d873d04fd4bc6028827b0e7a4aca977c03d023604e2976c95310754bae222848c871f010414d823d04c50e161c28785071d4ba642b819b92e621ea0ccc19b001a066208dc11b02321e62973c35f07854b9601f87ad0f5e0502971c03f03020222970c67f095e4b2a96fc23d04c14b763d78388a5b7014c22584c509154b663ff82bf0ddd4b5e39d84c50ddd4b1e15d92c6a5ab0044000856108ad4b2e02892caa5a7014414f8088a5a3045c09c52cf884a1d0421452cd822e060409c52cb84fe00c424752c9830a08d2963c73d06414b1602984af0111469e8d3874b23414b0e3ff8428a58319243fe87d30f314afe1da92bd8f5e0e3295dc11706fe04e295cc0bb017a4ade38b82eca56b041411a40bb807a02ea442c97311094ace14d8051047a09fa958c051053a0a0246ac97111a94abe08380bca55b1fec38687b1100d4aae3fa87c30832206245fc96512de22fa954c5df0c714a9e08a813ea54b1d0c29448bb930622ea45ec7f506b21f0c1de88bd10254a8e4168984a51f19043d286ff251d4a861af838ca53f191c334529d90c625ac427529b8fea1cac25f88110ee617aa463c831118d4a6625887e6a52f064c1de5295829207fa230c46100654a4e12e92918c8e11ac33848bd930a25e445e528f8496196a946c7f51232246c419882d12ea261440186bb10214a2e425897111e14a263fa8815130a20b448d84bd0e064a1c3bb85eaa50f1fd439682b11026253e368898512f2253a942c36504fd4a0e3fb853b0bf217aa940c44509561eac3d68470a4ff260c4c0480d8f66203293ec82f131549ee03e8083069d) (ReplayFast.packedGroup 6 0xb243cc944b8a8e152401954498dce1b940549340a88f1c9433c544588961232a21c7810f121f9aa20c0a301c150fe3d5943d8c8e19ac3f482a5282d50eea1d86250c563292a1dcc93287318a475054378f561aac3f354358fee1fd477853b58fa21cd432486a127693e467c8943380a616e2a18c7290f7e2062a17c089258a0134293542d86864c62a15d21d08764692a14c7bf0f823b7aa13d0a705fa474aa12d165035e410aa11c7d10b761e0c3f554218fa21eb42e887eaa83f1cb43928d869f231f442dc85bb089a12323f8c7ad1f211fbe3f7877d0fe1507631f8a8d8bca2a32a07d40f17de39fc2fd8e86a83705f40bd87eaa8331e343c294178fce1fa40c483b4a82b179c31e45718f5a15c43cc54138e6a44462628524a21b176c2dc505fa222417c286910ca44b4294914850d2449504600f80210345503ea0786050bfe3b0aa07cc0d0bee308aa06c7ad0bc61f9aa05c7351651502693f8934a80b190c39487c72809501e4d2860714f950161378678a7ab2a743018aa29b9f00fc0218dce95cf1e0c2d587ea914319249ea406b80d624444508ae71fe14fe620183fd14e93fc61f383d314112b9e9fc806b11420b14573489b92ba226a7e8c403140d373e2ef8588903f00f4021850480d722843bf806b1b9e1e24a02881f1f923fc47e854058f124e542135403897e4a0a6e7c06b0dce22849fc8ae7807a01041f393ff05e6280a035c8a10efe4fe45738dcf101e01ac00d80791fe209ec21393d523a6500c1e98a32a8070f4c557826f14e9373e57380430cd201ac00d807904f64f546e78403080e28c26e7c06b00f2006c13d8dcf27fe28ba6e7cdcf27fe299a6e7c72d0f7e4da44c4895d128a4ffc5308a4f04de373a9ffc03f00824ff2573d3ff15ce3f229ffcae727fd50068ac90d9036a40c29ffc03f008229c49fec7af25414fe61f188a0a7eb1cd429353d58d421f3c7f253d1a1c640e40da9160a6331cd43b052af8d421cc43ae52138a7a186c2f651d592ba23b27f8c40707fa28ca7ebc61b10212b361ef8a2892870da43cc48a19142244451483df14da3f5c56689429faf1ebc1ef8a6c928724444a18a28959b00fc02092a092870f3c55b4911807a010419d82bb05dd228648886a11666291c394868d008619a459386410efe3f5c54c87c704de19e44a1896f114247547f88a2906562b328eaca4700ea00f4020807906520d1418282af05e546d61a983ab074146a63718760917f22fc3bd4ff98e521f1c137931906113f5e2038fd70f9a2d1a44ec98311393fc601e804105e93eb61438fac9faf0fd42038b47103f1ccc40f49119532244402186691fae2c9a7f2c7310d0d3f5e3d78a6d00ee0104021807907560ed490f91b50ca2484a488c77f12222d1c573c7cd272924464888ae71e2f1cd43ad4dcf8c82010402191a90cf219448ea4acd85620c12488c9110c4a2c24556c7d10baa1f9a488c72b0fea010c3348b270c821d6c39887371666291c3df8407103226244c3895d12de25144838aad0fce17544888acc955b2ab454c826f0cf52b362e185d50bbe2c2457f87c1260d2ab63e787d11666244623c8b088cd3191c3d586ab0cd11dfe488877f007a010c37484ff1e2e2b423bfc911007e00f40218dcf0d422ab43fe87910dd21ffc3bf86fb0f3a13fc7c88fc91e2e2b3454e8ac5157e0ff42fc936c9f930f4c55d4fb18ba216da49dc95d12753e462ef858c9e2f3fc47eb84db1e2d3d663fe87ff062a10aa6cbc7250ced20e64b5883900d1220647c822f118a2202540c53327a201a2488cf590efe1e1c6cb8dcf0d6e1b7c3b08aad15024fdc35087471f2224443f284371f913d7603493d504993d0e49c896f12f524467f8877f0f0e4fdc7c880fb0fd63fe425281730a6623d44b589110b9a172c2a685931eba123c01784451fae15747a1818102753d767f2859520093d663bf87871b2e373c35b86df0ec22ab454093f70d421d1c2838ff11f2203ec9fc87eb1ff212940b992af09223ec47f281030096142c04492e302f63d0c7ae8f5927e94abe7f88ff9094a141c3c887870b26172c488896b11ea14d49578fb10b7a040c9fdc17b01114abe268848d25d600ac7eb84db255e3c5a9fccff127f2176c04481031e5e144480253f98a0e12447d8810315194f8e9f185caa7ef4f3c54287eaa7eb043c2cd85cb029a4f36486885f92e2217a7acc7fd0ffe07542148f5903c23f3a546c5e701112a160c293cc95031b7c350868d0c821ba402680530a462a043f28a851f622a324b1c97912c61dea7d8cff11fca14347974a8d8f22013c02987870b7a2b6c7fc859b1fc92a160278f5c95031ba402686df00a6148c02787fd0f0e1dfc3f58a811eba2a141cb8fc8950b01447d84a818b862a6c5428a8d14f61c9430f85d5150214f423c93dca7c308bc9f0886290af25cc42b53f399b60f5c67a53f180d202bc9ec8836a7df043c0a652c38ffa4b0a421c17d02ad066e0cd8842a7db0e8c4c388b392de22ca9f5c3e107ca33629f4c7a512cb25bc4b2877aa7cf25ac48853e590f2212e4b8884aa7c724449f0c96b10f94f1e9f093c71da94f8630d86251d4d4f7e1fe84031bcd4f763e285a3261e19da9edc8f327b325cc42153cf830e4f3608480889b9f1b7c3ad4aad8dbe2ab4570c6ab0eb52ab66cb86df15c22ab415486b70eb9)) (q (ReplayFast.packedGroup 6 0x53a0a6c0470299054602381508297011c0a54133806e04ca064c0450191033602280cc8197011406540cf808a033a139c04904e509c60248270826300dc098447d809611f223dc04b08f511fe025847e902b1fd440a46798c8619e2470c97911c124ce4bc8936907b260c41e4903930624fa47bc983120522be4c188ae90e3260c43842b992a60ae200ac953002923464a988d09127254c449488992a62222423c953108d21464a9885091b7254c47b48d992a6236a467c96b119d22464b5889090c725ac431485992d62162464c96b11b122de46488b690ef232443b44439266110a485c93312152406499890091cf24cc4734875926621d2498c95d272d24be4ae895a915725bc45548fd92de23f2494c96f127123164628930924f231449348d3918a234a48bc8c5122d23e646288f891bb231446e47cb925e1f2a492c92f1295229e49788a6912b24bc44a488b925e222a414c973105123364b98924919725cc466486d92e621b2413c971104d22664b88928911f25c444747cb92da1f2a3bdc9690ef520fe4b3877a907b25843bd44439196110a15cc899057101a641f8068906f20f40344835906e01a2415c83500d100564158014905320a400a537d88aa1bf43d184eb01560bcc123865aa68f1c743219346923726144bc891b0be54dde3fa937e877b1fe41de48038fe6200a40cc7f5103117be3fb85ee8be71fdc2f945eb8fee17aa2f6c7f70bd917c63fb85f08cab190432a46598c82196232bc6410cad196e320865aa6bf014ca22534b809a510299fc70b2859210e02788429fcb19247f2533b8e124c6240fc709103d1dfe3fd877ea6531ff49be531f8ffa4e52979c7fd27214bc614d92f0a5d70144979480d8ff62032973c64726bd4b8602992eaa5bf0afc9a552d18e864c7a966c04f26ed4a9e3fd933aa50b1cac99f52818ffe4b9a93ec29b25bd260601f92cc92a30a849704945807e4b4213dc05104f509f6028827c84ff014413f428380a20a0a247c053091d124e0298492891b014c246448b80a6122a248c053092120863fe882090471ff4411481d8ffa2072412c7fd10490a06028828084c30104130491180a24a121e5c7ff079520263fd8808817f00f405f40bd807a02f2122c64d048911463258450827f00fc09f413b807e04ea09cc03f0271038e02680e281cf0134073468b8c921a2a451c03f254d0566027815882b7013c0ad415f809e057a0aec04f02b9039602680e481bf013406f40e1809a0382060c03d018104f601f813c82af013c0ab480b807e0502335c6470cd519be323866e8d13192434446878c921a1a342c6490d09097e020825e84cb010413242638082098a237c04308dd11b6021846c88e7010c2394471808611c223ac04308e90f0e3ff83c2878b1ffc1e243c78ffe0f1a1e4c7ff079119c63238670900f1fec40548058ff6201a368c7fb100919ee3f994348cd31c14334466d8e16244226bc05124f90c2e021928084d73874336826b0da6516a135c6d31c36381c3f98d4f18d2057470f841b0c525194135830b18d2353c70f841b28c2518a185c98912ba251445186f10db21b4c3e287290c861fcc33d847708f237cc29180c306161b3c1588ce10e2e37b49948e0c84d7353c6348e1f0836518c6348e1b0f8a353c39487f31c3e51944c4895d128a190c33b841b288e09aca3486d90da64ea46f9852512a226044c18975126a1bc417c86d128ae135a483c2d705a640ea26bc7f31522022406f86b3012e38543ce86531006114c2fa84d709fa37b2336ce1b1c0e1f146a78e1d18d20574336946f1c3e1d1420d862926d2261c4b7890728da1a343f785c328be51bc6a78c691c3e106ca31815d1c36381ca37874528da0a5c6a78c691c3e106c2838a93151e10b48a4922b028a519aa36cd4f18d2387c20d946318d2353c70f841b0c864da44c4895d128a1f14a23826b0e5219dca34850728d924262ef8dfa91db1f3470387ef0fd2170c3d68dfb0a72168c484895d11da51c628d84bf1c1951be7038e1b18d21cfc2488df30c4e4e3a336ce1b1a9e31a470e866d28b6387c20d946302ba31a47038d4f1c3e106c32187c526d226244ae8945288e09ac394867728d24ea4a36ca9105f251ac70a86b30112515e0748d4f18d2387c20d8a93151e10b48a4922b028a515aa35d369131225744a88981130624d432187f30df61e74329936d0da2114c2fa84d7097213ec6f65469885a48d2a32c41b0c5250c2336ce1d15225194a3591cb1f823ef414092b30506090403f91ad00621bbca34866d098a3854237865123ed51aea35807f0502473c218945b28d951ae70d8e070f8a353c39486430fe631a4a35945b1c3e106c3149431131225744a2867b08ee51b4141802901be148c2628e0d271637b2a36c42d23a551ae6a78e071c3631a42488df301ca031c23c90b6a8d3353c7038e1b18d212446f980e5018e11e484b4827904e0052a33c0fd28ad51966a78c691c3a5184a2d8e1f0836518e21691f0a8c31a343f785c31c3619d470387c51a9e1fcc63482fb28b6387c3149431130e25bc483945f8b46517629e8e0ca8b71ff43e6881ca8b323d429a545789322a02051c0df0142028c377545580d204bc42b8836a8a7514c19783311995514e6c5832b1a755146247864b089a1e62a27c799024e5122a26c6e70596) (q (ReplayFast.packedGroup 6 0xc9a977c70d25dd4aee22a949499c3027c06f494b822a055a484c0c7216909ae70d8c6919c209ac703894b1c3e4eb44c29355121238743d4932b1c19242670d93ad1c1a0be64c2882d26aa4ccc48494a884d733841358e1b0fa2175417c8e1f275a26149aa94ab1c3a1ea495d8a8f0fcd52ae70694a9930a20b49aa938b266637b46fd942b8c1e18d2670cc6919c209ac63485d52856529a8cdc11d1a9f05ec0ab494b9c0e386c634930b26fe37cc2488d4f08f2031c85a894b01ca0404a31914d2336075c8b854a78fa23e440bd8157294b25b4549c02f09190be63e88c69261651d46f98d4f05f2031c03e80e521892a3e15686b8912b0afc1e445c585520ed2062c7270c861f1423c823b150a1a3429e87cd018a38743d487e70b86177c2d18dfb120a4d54a3e40c58e4e190c3e2847904762a1434684bf151e2a4ca5280c50fce1eb46fd423b897e14f44a0894726aa23bc48585f30a3607ac2d440c588f21c9c25f853d0fee1f14321879f2506247c48e91d527724ef44b2851b0a2e2a149b385a3018e0314253828d0476171441b889504e1529629e85c30bbe168c6fd890529474d5494154a18c22162aa4fd3550bea17aaa4ec5a329374ef448e5499851a20e2a4bc1810271519616283c2a8c7027c07354618e1e51929c7c11b027109ae634938f28c209aaa15d44528c50db6a15920884d7386c135836d1c0e1f149c785e726161fbc9388e1f0d1a1c949d68989277219dc2cd915502f205dc96691a5223a45ec0d68bc691db1bf447654958bee4e5449c549384ba0e1aa18c98526aa24e29c7c26b18d250c41b6938ea923183c31f548f88122062a46c455249116469aa882d0b21520622984551c2a1c3494f5479829e217c41552ef8f624a7a1b6c7d10106176c3f792ef0fd509ae70d8c6904d64dfc70f836d02ba381c314938f22aa1d0c70693ad130a4d5429e947908ee166c93885df1bf624e4a40548b8c1e11ac2a085cf0f6e161a1b6c36d1c194d0e262870f0c1e4d0a95dc7b10e1a4aeaa44ce1d0f524cae995853d0be6257425e85f51bda521e38986d0a90b027c07054838c661fbaa40cded28ff131428f537f8e82516a1b6c7f71c36190c9bf87d12842175470f8dfb0fde25b43f587bf0a761a3423b879b0f5e1ea43d589671b26387470a89410df624cc1b68962a8fb4ea42fd8bc6a8f7177c3f754798f8a26244c393b9277a259c2d1868d28ef170c3f7436d86da1952a3ac74125e54e3e6f98e1b1c0e12449c754738e82208aa38d32b0bd951be329946d8ac651ae480893ca8d31c0440154678e1e1edca32c46b253d5186a309463a6f6387aa30d44519c33384703545f8e1a4c12a2ec7010bfa510497e8802a8af475448f54478e262012a22c73f25e5185638986150da1510629e85fd286b12f42f554319be61884706542d8c2a11c217ccd4f18d2207439f8df3018e431407280e70202009c04f91a502ae45ec0eb915484d709ac9bf82f8a7df0a8c13253dd85561ae29d4c53b272f12fc2f553958ac64e4647e891ca6ff1f542ea881d12da508c39f848d005e055a17ccc691c3e0be49bdc6231c194c0608e815692db16e42db854902ad0be61358d4f18d2387c20d8e1b12da262449d937b05f24dfc3e882ab26021ae29bdd4211bf61f44378937b1c3a1ea438687131c2a37b43d184550fd21a34329537b8de21e7c9b685f91c190be66a78c691c3e106c70d896d130a4d549bd8e1d05f24dfe2ea87eea6f71ea495d42f99c36353c6348e1f083625b44c493b90f7e1ca434686790fa20be4980c7ab0baa1faa17cc68d1a9e31a470f841b1c361ca470a946b05f2518a977c7ab0d712a563d188ed88aa194a135c8ed1c3a4c041358a9511da387470d8d4f18d2387c20d896d130a4d543d492ef0e2a0d1a54ace0719c231a2476ce0718d233846a78c69152a23b46f9930b8e7e516a476ce1b1c0e1f143948479018e4c2c34688ec91d723ac9de85a2a6d7040c0724a959a9e31a470f841b1c3625b44c2826b152a2a449bd808905564dac3f7537b930a04249b58985105a4d5431f8e0d0bea4e2c2c88ded0c1e37ea9b5c82d26aa177c7068dfb266717e42c8532d856224c2995c18f178d1486370852099c31874706426b952a09ac9808ce0a6271114247530b9c36381c23c8643150a251c4779470a603381c63487a90f9a1fac3f4930b0c4e4c02985c68d1c36353c2e18e070e52517494b8479260337cc97ac73f103933866a78c691c3e106c70386291c3625b44c29355152a09ac3e286430f524bbc37887130e2a37b46709287097a3832977cc691c3e381c31492bb8da2184c9828ded1bf6383449cc4bd12714ae639d936aa5371fdc98040a3809a028a94bc64327b9230620688c08b231fcc2c85213865a4cca7fcc17f25dd365e01e92b895cf190c7fc4a858f8a4ea24c1c72d261525e637a932c92e7187c94d49718ff24a5a45ec40f117925be321944692db1fd4a18496b8f162b9a4b4c04727dd259e3218d9692c30aa4542495d8fea484a4adc17b0769254e39193129297013c97a493f8fea4dea49cc7f72655050601e8140926f060495d46538c82194a097c037025d19de3218676849f00e4127424d8072093222cc03b08b1115e01d845688b700ec22d40b3806a02ca057c035015d02c601a80b0816b00d405a414f808e) (ReplayFast.packedGroup 6 0x578e08e8842abc3560c09d87af0235577e043834cabbb1b6437682ecabb71c543da86d085230a4401c804702ce4bb22bdc56d0af61e62aecd3b9107d575e32e846eabab198c238412382461e62ae9c10f02615746098956f12d1573e11f8262ab9b198413155cb853609eaae4c57d0275571e097800d015d57162d7815aab871eac33555c18fb21e62adfc11702755586ab08130ab7b214449655bb813202f2adcc08d019602c4adbd3d9109956d6097956f029956ce222846cab6315e409d4841832e21ac42055af812e03fc07055ad854a0982ad5c1df02ca567c089884f10c605329d1c043274556a621380dd0851569e29e85391d8556963dd85bf0b19568e35d9324ab4303bc0769184ab3f024c065559d81f603c483f559b806e00ec01c90e8ab3323144345597a89616eaacac7bf26d24d144b35593824e00ca989c4ab2625564611b824cab1f0b8c130558d879a0f7c1f08b6eab170c540818344ab130d7c70fc3c91c3e0f12ac3c6e70f31561615f957b2a75560e0c1880aab030afc1e3557f87d63482abecdd707d634f2abdc7850791080e3e484010292080cabcc50d0b5155de08280c0aaeb05e40ae557382020392ab8c12f2adf215c430556d8e761bbaab5c099034555a604f81a2aacf03fc060508183d64202ab2c7b506be201436d83c8aac70f94694555188025542a7cc35329f1546e37e951aaac3211c42d555f87a20f94678555d80fa0d32aadc44d0a95556625e84eaaaaf04b42b445c9a5da1722aaac18b0791554e092854b0056068aaa8c1490f9255022e4c9130b91553e3d487e6aa9b51341e1554b8f522012aa4c4092a7d551e07b85352a8b4f6c0595543823a0562aa0c3ab06a60e8aa76c405056253b2a9fc98b12fe205c40a86bb0ece200aa9ec7b52a771c5440254c38b86530aa9cc7bb0f311056491882f2776262c20a482990522134066553780fa04eaa9ac73b0fae12243425533825a30caa98c24b0f4a1952a97c419127d105620a8817102a1b243ba83bcaa5b1bec401552b8e5a205aa94c7b51009549e3d487eaaa4b0aec178552385760c8aa90c2bb0ddd547e3e6951d8bbe1f9aa8dc4550cb5546612e838caa2f0ea41d154938f72524aa8ac803114a2052a89d44d0791544626292b8aa1f1ee494f54b98f5652e2a53c6cb0bd5252ea1085d11296529aa86c7cd1041542e04b803295cf031c57355098f9e1a2a6c2c72d1b09541e39592aaaa0b052423c85a89dbb1f1c3e48edcaa0705dc0ab492186be0f22460c193118217b43648920aa03097433554ff84de0c12a7ec7c3123a20bc4b2898b0d864aaaa7dd345280922d63e3826f280a22d41d054f98c861f1c4b254f786be0f12a7ac36504f553ce2068e70a6f34de440a494b80f6252a996c72f265953c616583c6a9df1a3434352938f6e4a4aa76c0c70e5e0c1aa75c6ed05e153a60a487c92741539e0be815ca9cb21dc49154e3853e0a0266bccd707de0fac69d4cd79baa0fc466b54e1810211ba22fc45f0b0d537e1af8388a9a318aca6854dd82f2055aa6dc25d29b31c4433854d78e861bbaa64c2bf07854dee1af8798a5cf191c3cc4e1f858a10b2706c82f13162052703c985105a200a6fdc6fb0f3a200a6f9c2bf250137b61648c69859616fa17cc09b0175031663480c5299a387c9bd8e0d05f2532463442f9818a533470f8c6926f60be26f2c25105d92a5629d8e1a85f3383454a8e1d018a533470f8c69081237b46f982f912ee381c6f28dfb0bf24b9a6f6d4cd1c3e12fc9ac93771bda26149aa92831bf652562ef942aa9030614044547d8bfe17ba54ac0c518d23834a3e873b29ae1f3ca238ded0a7624e448f891d12764ef454a87e729021a142e185d508ee525470387670b4551f6a668e1f1be651f4a6bcdfb29ab1844a47c5df0c6951f639587cf288e37b4a3e853b123e20bc49d898b152a1f9ca4085c3292a1d9ca4754b98f9e52e2a38c73b0f061df424486850fbe16da54ac69d152a1bf470a52e78f9e14ec70d94710f823854703869d09124b9aa69c69d28c153462049376a99f112423654cd8fa61ce440e54c98f5a1ea43d58dfb1c3a38542fc9470a51b4a342f586bf0d8e200c45288109ef31e9c4b24e1b8f3e17e42c8928d0bd62614a644de58a8203143eb848918d2386c2e894210ffe16f46f2817b0326055c08e8f78a6e34dc42d254cb919223d2a64c6c71021531e48f893b0ca551c63d1853b0df6200c4ba938128e153163f386850b8611dc2d14a958d1a1a7454a8e14a9871a343f354c180520da270dc7cf0c9212242a094210ba2386aa5cc69d25cf1a1434486d30e7a4b9ca5c827aa97f1cf434254bd847e097aa5dc90112fd52e611e866aa96f111424554b591ca23faa59c611101152c62f286a70fcd52b62a08586a9570a8413d549f92fe200aa44c11b06fa04e270dc7990b7a047c6a7426b8aba4472062cc691c1a03146f994ad018a37cc7068e1b18d252ac703930b1c3e4eb44c282f926aa5222062ce0d097e31a4310826b1c361794a558e070a7a031470f93ad0c6a527c4c254afa6aa17aaa56c61d0c46381ca228e1ea95709ac2f280850fa225b425787e70f5e1ea46c98e1d07de2f1aa54c70d0f621b42a06c4ad095e1f9a233c70f08ce4a7a4a5c7d10bca021c04280810a82503496284b30b7a252c3f8532b858a)))) (q (q (ReplayFast.packedGroup 6 0x2e6c37a87690732200c2fe8b8b098a4b9c5cb86490e764cbc999c3e716d14b9e38f94b3173651c41dd87690dea0e6440192e717223f5c4c4893b130a14f43e085fd171613142fc8b8f0bea1fd44cd899d0c86177c4b183512666161c9d284fd1bda151463486d301320f0c0d182170a494cce3b49332a5cf52cc5cd85fd17161314b1a92b9126a2e5c93f966c873351c438f899b133a1ffc4ba927f1fae2e441cc87970f164b9c5cb936907ea5532973c7ff0e3e25d493f8fd717220e643c5899d133651c43cb944d0a6e0eec4be893b2c6a4e0495c84b90be2062c5c383cb0f8659121ccc71f12ea49fc7eb8b91077651c43ff8399172e192424495350e761f5c3458799054253d21ccd673171e14ec38f897524fe3f5c5c8897d277225eca3887f50ed21ffc32187bf26d225941a883990d1e2e543e892e6ace70eec38f897524fe3f5c5c885cf2ce259b45cb567189121f5c2db566d912a4da2b1ad4b317361bd43b485f50bf217f45c78b8b098a15042e792b90b0e2e5c999c45308d658b45ca4fd78f823f5a1ddd4b317361bd45c6966526662e4c9ab9657171e15045c887c1250a14dc3b48e1b26b22e2c1dd8b8ea6672e34b32871f266658a6b148810a66758d45c794b3173659944c29355105a4ccc5c956358bbe52cc5cd86f52cda58d2b37c71105e159b6a598b9b0bea59ae9ab8b92ac6b52cc5cd86f528e2599438f87ff0b16161cb358b970c921f3c3cc811b170e0d7c3e1949710221fb44c4868d127624bcb1a566ba8e2161c2c594b317361bd4b32871f0ffe4eb44c4893b23aa24bcb1a966b0d1a1a3c5ca87ed0c8e1e6408d835f292d59aeb1a868f172a1f442358b91171611e429584bb0a2d58d622987690e9a194c5ca852b2c6959a60bb8138a8e358a4a3887ad171d599630f8b92a8e35994a598b9b0dea1c7c3b49667100625f44bd8975277249fc9928b930c3614ec9ab8b91171a59a41cc9471172d0e663fa87690c8625bc4b28399170d59a63469535172e1a3c3d58b94accf595c5c95665a9662e6cb1483e3170a1eec5c98a95171d4b5e32492d684d7492c1359270a5231edc94856638f5e0d7c1c3566188064c92b2fc68f0e3a4d22b2ecb912cb7186c5c9565985460d12b2bc5f92cab2e6ca59c7a92965594e3eb8684a6931be49a456518d361cc43ad564f8462175c31e52f38e664bca41fc931107d52cea598804ac9b08cc31e5517a99e11b422285b6a98f186c30c8b9d26162e32a59d447171620245c984bd29662e3c29d85f50ed21bc43868707172a2e6422a95170f9a1f443e78b9d17222e5c30d868f298e17aab18c93b123d545ea598b8f288e2e2c3868b9508aa1c1c38a8b6910121bc45c984bd0bea1da43b7834723ee0b4c16b865b12f213aa94cc65309c625e6473893c8edf11d425992988ed31e6c3b48b950f3a1e8c5cd94b3171d1da63cd899b133a1da45c5870f0ede2e6c3cf87a1171e2e142ef860f08d6161c338854504aa58c23b7c76917161e6ca2347698ed24ab45cd47698ed22e4a3b5c7050d5619ac1bf87ee8ed31e7c5c7879b0ed22e6438286ab2a3e3c5c5ce935917191da62fe84bd0f3e2e3c2ef87010ede1d9c3b6879b12f22e743e6951f0fd61a3434e8b8707522e5c38e87690bd64c2c4108b8d07ea14ac30c874d172225642a085bb1166050c1d147698f422e143b58769123e24bc498874f055e0f9c194963916d125e63b393590e3e2e344bc879f171e177c3b787670f36186c5c887d10a8216dc2dd84770912050c5c38b9708064c94aca89870d1a22cca8b87ecac971dbc3b3876d0f3622cc9de83a30b4a0ea42e187eaac93239c4af56478d1a0ca43a7562388d619a244ac403170d0eee4c29355130e1fcc4cd899d0a6e1e5c2a08b9117261f0431284bf0be6062c44a8b8518d22e24b1183bb252625943208b9498d31e5caff8c69079122561eb83ed171222545b452938e2e4a4ab22c3f52649590e20c9294ac831e341c3562b8d1a4c94198962b131158fe1af963eac634d4cb18563fa5420e1c0c0813aac7b1e341e4563b8cc61632b1cc25d0e220bb2b1bc93312ad5026a048652ac6b11ac5c55633a4fe4c924bcc979102158c638784faac5f0f8c5c2562d8d1e194ab15c92f0e9d58a63e18b86ac4f4cd440856258cea49dab11cb8907b62da2a80c7112a0158863cf8802874f252445b83a6ac3f083c421561d8d6e01ac044561b823e0484ae0c7df2b81586608d95fcaadb123c24592db2ad9585e0bd87e30fba58560ad96138242047c3cc5611812e03fc05d80bd2b5e037cb07c4c50e8657a2b06c8dd10a5582e39e831eac1300b410694dcac0f04041048234ac0b043c09956038da61b8427f5509aa121ae2282c5050db213f2b00c4f909e21bba440c0fb110214baaffc36505920f22af3c497088204c4af38456abfb05fc09d55fb8e2219aa44bc8dd112d57e642f888f029609c40ea82f701bd57de01a80f71055575e36d86ed0a01229e01680290351149e25987092bad14862908526866b20dc4538334abeb101c1fc83ff1bd14f5e0248039046e4f5c139888f110620ac34a824eaabb020caae40138296004c13855f3869a0aa415587eeabe312bc24855ef8efa1e2c2c555ed8e82108c41155eb8da61b8428055e98e2e5482af3c8d310b957963a59278a7af00e4349868f27ad) (ReplayFast.packedGroup 6 0x191c3248ec71d9e1a3c76554b38c8e192403980710d715036a068f0f03823cf2a06c1c503923c02447c7890f025032415c88f105552ae1528262a5973e3c7e3843b1f793cbe19d8426972f3f7c7fa859b1ead1d7619d875c95eb0ab41da4a5b822e234604c93408d07191c324808501061ae2340c5792b0519fe3dc95008013011c00490748b6b1294285847b299614ba02ac6d30db60c8a004cf2f1e5a012c02490b72126015433f868300121f9c3f485af2c2d01560249093009642dc7978f2d00aa09fc0168243001216cc965815a80131eb4004438f82fa571202ac04b216e021c0418055217e16bc2478057805e056a02ac04921260a7c15094768017045409c40098b6a012c85b8009061642ba004c8d120c2012c85b86810b5e42fc2c985b50092424c2ae800914b6002c327838f211619441ba90c70fc24282004c55d0b26002402a805706d604cc531c85d122e171a468c5b50f5e228a22dc44508e1002e005805500ae171c22d88d112251a062da80492126012c85b8951218e298c85f8af5010a021c0ad802d022a1a0413f4af594c642fc02590b70092424c4a890c715ea52cc0ad4af58b6a012c85b802f005a04542478681a0c2012c85b804921261a043be87af06161eac5cb90af211615743288af494c7012c85b80492126254486385b502fa056c08a87af06161f8c3d59061215e42841c7908b06ea194453145b58092424c02590b71e5e3cb42da817d0b5e12b40ad802f2c261a0c24745b58b6a42240249093009642dc9e280492126012c85b8f2f1e5a52ac017802d023e09fc2d98087091d52ae0bc80492126012c85b8f2f1e5a056c0ab85b3041e090c853827f053a0a7c84e8431214116d60249093009642dc7978f2d2c5e16cca5586832c26556c3cc45b38b6616d43cc562f8092424cb17804b216e090c9e2827eac5f0a7414f909d08764282a96c87b10ae04baa55c0492126012ca5590b6a597021404192caa9572544a5594b382f61fbaa55c15b12a200b43f79461853e09faa17c11502ee056a9e2c67f0d061f9a94cc23d04bd18563d986149733041c05d4b9784c60e3c153868697270d9416483c297231a2ca558684971719c4153929e970b1c5c1794a85820e13fa3b4c709020a1402352c10119c1080eb2a8b9304062e643b48b97173a2a145a684090d4a2e443e08629102a26141f38b690e160afc9aa853d28ba4a345c585f507c62e141af83c9031617cc25c84bf0a022e3405b80b901be504a542d4b317362e5c5ce8b8708064a645c593c5127e26141f38b69057e1a945c88b930a7a4d541018b9907c62a145c2818b250217cc10b84bf28262e3294cc701253217f45c952998d4a2e443e0876925314f16352965ca533596ca8a4e1b8a7a17ca5cbc20317322e3e3e6931e8ecb115494c46a584062e643b28b8d0e6a59cc5ce94b31736266c3ff8b9328c22e2c5c787011c362e5c9e2953509121a8c35293f5020250baa30c73513361c24262941326763c5c28f82ab02064b14b278b4d0146188c8014e1bace62e745c994b317361da45c585fd112a4db25c7c63d0c76173c30b47658eca17d4b338b8f172b173c31a4765ace62e743b28b970f7e52cc5cd8b9326b2187c5ca8b8b171e183c93a4b958a76187c70d4765ace62e74a598b9b04062e643b2854117262e3cb2b93570de21becb288b948ecb1f5c32494b317361ffca308b8f2cce54b43b28798aa5b52cc5cd952d2c5d58a63e19324aa5b59cc5ce94b317361ee45ca86fb2cd551861018b990fae1924b398b9d29662e6cb3285cf0b7658a44c2882d28c217d43d687ff0f32162c1af83672cd151863b4952d10062e5438087b70d3651845c556298e5658a2b39c20325e62e62b36c7072a9559163d4953aac6b1cc4350875aa87b1c143d586ab2879561e2c684f50b1554e6428886ea6671c1ca9452c18a8254e26f6c5f3105e262c9424a85950a0afc9994a8587921d961af962e8ec71d94369876292971c2478b48718c862a12101c20317250e660bc8158840721c4101894b0f2e14dc1cc8b9d0ed21b8c39f8b8d097e18643108b91169a150421094b3171e0f2c5cd965703161bd4401899da5fa17c2438c94b0f160e6440e8b9c8407252c3c58399173a4b04ac3897510e24e044bd93bd116625f449794b317361bd44a5878b0f2e14dc1cc8b9d1336267439084bf0be64a0c0c58b8f0a8237b45c883cb07ea10845c38b4d0f9205242d4847708f22e5c39c86850d161a34133874d0e9e0e9421d8202ab0f52cc5cd86f512960e645ce876910060f9c1f185f916d22e145c782bf250215042a2842117222e1c0af8b4d02924552a7cc80325fa4e5aa7ac73f0695531e497934892972e4c1cc8b9d0f9a252c25f92c1a5ea2e324a5c399173a52cc5cd8b9312962e44a6394f929ea2e5c96087af2c5d53d65c9894b172214f4a598b9b07322e743e694f92b0e247c37a87f70c861c7449882af07920f0ca7a8421170e4b345a681491eb5561e3ff85f32506062c5c783c90f5a561aa7cc35f170a52cc1f18b9aa9eb1f343fb87690ffe1e641e487af03162e142f98b8729f224724a5c399173a1f545c9876928e210845a692f5299a252c5c68b8f0c4252ccb2b93a91736527e41786f5293d51c63ea8820a7af0a4c9eb52e7829244d21ddc17b02b90e665c983bb2966)) (q (ReplayFast.packedGroup 6 0x4b8293ec04124f95e463a180dd064d5e3e3e98b909c0f381cb14576986c65da2531c16f14c55e3619d9524af171aac33f57898c3e17babc3d2a31031069e15481a6af0b0a8c171834e91630a8c12f43a192c622c41d043838302202c1c196deae7311b4b9c84708b0b1edc33745758aea16143cc5485812e56bc3a180de99c3084ca42874319c152161099484af07011c0b48838aa1f097ca878260af03021c04083450e6e0d3abbfc73506995df628881f9019d5dee39a875f2ef31b6429257778baa16e2bbac5110a5d5dce385875eaee304ec40580272dc6095c05d576f820e5d12bb6c0eb011a1444b65928ba51614babb5c6d30dc60bb2052c0a7014a1bbabb4c36100655d9e0188260ab9708f4ae557658e6a131438486eea6f71ffc9bd57638e82108c412576186c20d8c9b7575f8e121314a09830f0147040c0514ea98976138a751c32f0e9d329e3c1878b0fd525ae2dc87d112d616da64acea3194e325430c8cac9d473aa475186211dad3aa6313861d1d515d763fe8741103a1e24377575b82fe08d2bacc70726094a76b62811325390c96425885f019600340a5431d864a1b8c18e57578e460c1abaac6430e3a2532ba9c7a910115d4636d86d0ae9f189c0639073217a166c85a5643ac8621dc4c692aaae835d0427d552f8c5254ba27ec4fd0a021c3c22d574d92fa24ec32d574b8c96191c238562d8de658b2ba4c101290954bea97964310ea262aba3c1052e8b026405d5743816e0b040545263856e22f292bd0bd24c6143492b57418e2e02ec28256f1893e110428596f0aba7058cae956e9adba142cb74573f8a424c4cb8592db0e761492b81c46d2e16111c28f4125875e5c0c0a54123824a048ab9ec4dd039e5cee046973aa5231c3c948573b81d602c2b9cc70f0cd50b8617086eeae0b1104b8257378a165c12316c5e90c595cd6041807f04695cce01d849f25d9066e0cd80b0ae6312b4044572f81265b22b96d2ed1226172ab95c4d10a5d1a163e78684ae53075411a5727829a21a448b85caae4b4bb4b91c87f045d56960d681d7045d0bd625a963a85d70bac36d82f48033009c0108019005a5692b90c7db0f314a7694e814aac77061cb5a55cd8fca098cae6963aae3f0824b08571d804e02eab8dd28b0a6554b6a96822eae3312cc2385717895e123ab8ac1052e2713d405e5711820a02f2b87c10501755c36017843f02b2164c23d570b888a12ac23655bd81e214442f480cb2b7a18bab84c0f709b602c2b83c08f01615ba647a88f311924f64b749705893211ea9f0c16503ae4f840a657039172219ab80c29f07695bfe07584db0a2256e2aa1c2072a855bf604680eb01955bee256848aadf3136422b56f7823a056ab7ac09701fe02f2b79c2132d755bc62cf847aaddf56bc20e967aaddb0a9c96249fd8a5e23d447888cf1096115c00880ca93f727f44fd808890471cfc41156eb893e14bab74c01101615b9e04c8d96adcb045cad856e38032008404456e1802e007c04456d7adae04eab6fc11b02750e061c0837b0f315b7624c850b0a5d571e9ec95c6adb7138405856d9888e11bab6bd2e5023515de27a857708d95b563e887cf091d5b4e93d82bb2ab95b461bd8262827b04f41be83830f315b3e222931309161cec343409b8136027437756cd8cc611bab65c51103ce032aaeac4b32ba94a6614d9298ad93143406556c783d60bf406456c583d6567ab49c0372d255b0e01b816f094a5a4ab60c20d2c215afe10b8ce0ab93045cae440b3811a136c059562f8e1658bab5ec7b310115aee0be9542ad732d5c5ae861f16cd5ade07f80baad6b00f40828088aa8b127c07884db011a551429848d7892e110423d84571196235ab59c521098a147caf587432d1d5ac62248472ad5f1c1478b540fa81e5abcb5886070c062f9ab58d6af180a182473e56af8c0217e42fe8be2861f0c3c18c86eeabcf04440dc85612bcd5ab6040807f08e200c413156ab82ca044c0eb93e10295298e5318130ad53124424980810056038aad8c1832b615a9e01480dead4b15042e887ad0b1957460b1810f03de06e4ae856a391b24bb4003847aad43028418780e2a5d308bc9748130a027070c0d89012ad3f1ed43d88262ad3b1c543c08804ad37071c0d88f02ad330bb41798107017924ce4998940ab5703b4ad548d1acfe2342793c0ed1e4d5a5e2bc9686816b136c07b80b49f5b058c087814a9f3b24bc48f4f939f263eb47ce569586ee5642b49d2ed10b604c2b48c0ff2d1f025c06f4f07838e3c1ab46c041007a0bcab45c08f015d5a2607e80ef1e4d50b6a16846ead0f05dc08a813a8b6b11042da4f9385260a347c94f5d846e3d72798c1c303623cc2b42c0f301f63c2aae3c8572b8d5a0e2c084f508e55a06081831506993c060e18f00acff007c03680bcacfb0dfca55567b812e038a780c1c71e0159e6432814cacef3fec0d98f72aceb05e41078234ace705fc405566b82d216649e6c14d279a171a2dac5950b6959a608b813e801705dc005419b833608baa55c6470c9a52aab33c027017959960b2814cacbb0354292565b8d9e17c2a37c6fd08aa51bab2bcfd50aba3fdab17c3430ec1585e323864b0aee11c29eec6470c922a3c9ee92ca924b249441b49a19342268c04455c5872e3d2252dc03f14b5556e0c0880aaa032f643478bd6a997) (q (ReplayFast.packedGroup 6 0x58ceb198974b13b4a8c9cb421f8446087c04f80e2a7131cdc9c4589b8c462a52bcbc7372f2d626625785b8b12f16ec2dc85470919625614e8344aebf5d7c99d55df8102577ac49c347240d6246155875ab11f1a6c3af588d8e12605a8c7d0a3228a077c8c7588b898a13fac44c193300955c608781632ae1621e463843cb10b107ca3255218e2a5a74a9057e7865e5f9ac41c4b108e962063ea9762b0ff0cbc3918750b0fb010c0208670b0f71f542db52bb8a764aeaa96c1ad2a5961e639b842cb0ef0f8c1f48bb4b0eb216447a587389525cb2c38c1910be1609e3cf87f30a72609a0c6c193031a3092c37c61928055eb613c97acb0db0ffc5c457c78bf25f1ac35c7ab171555e60a487c92af20812c34c2292529619e22a8ea8b0cb1d0c29258638d1a114c94f5861894e14bac2fc35f2f7161763c2878d0fd9616e2fc8607184961663978930b0af0144029868a912709c44498864b0ab17e4628c62127513116622832b18a135f6694832b1af94f6e2fc86071841254e1ff89528f731ee49bd495384de254a415d3db0a5d09ce1d183a506b601244158272b0a700ec01a84ec8337023c07981af03356146088812eaae355c40a5552d822205aca96584f806e00ec2b4584d87d22f62c25c631113223c2c24c1933011611e390874eb04f190cc135845823604fa4a1c02f0062250ac21c52b1d516106a35865ab07f1e8c37b963711d960f622a87a30c8212f42fb86f71276239449888ed0e92138a4bcc979306d60ee1338678b073158c480877ab06f17dcaac5835a7026012c14c721305160ce04c81a8b06311c4282582f83226012c16c20b046960ae09181a8b05314ac3a64cad832232b2a77c72325f224bc4a994ef2691609e3e28964b04b4be449783050e9e53be13394eeaf3f0d84bcf53bb8e721f4c34346cd8ff22474491896527761b341de5823896211b2c02c5f7300908ee23c823b10e15e7e15e979eb043010401e82eab03f0f441e78b80835700ac0d5581988926062c0ec4b10c6d606ea6d867f303312cc2364e8b8dee1bcc7455817898a14020d5c02f035554663dc9518afef17dcbfb5815810601f41a242018452031c3108200b02712ec27558118e0624c2c07c2a90689417665c832f18a5408681081cd219243840fc905ca04340dc80581f9204160360c095beb0170f8462d4921857e2482c04c53b0c4212fc2f9538d8e424e32c03c3e5188d09563dc8254afef1e8c22a97f7300b14ecbff58038fa216eac00d55d2f9d4df649d88e526f95ffe25e85f0affb026c05e57fbad3202641795637ac6e1d3abfcc83d12695fdeb18865aafeb13149c357f3820e0302bf8c6d30dc213eabf7c44708e55fb62588470afd71c4c9d25751aea20f22beed7dd2fd30f941f08cdaafcf1c8c3a757e58d3a5f8e3e7868684bf2e2c12f846ca69f00ac9a757e1888e11b2befc41d2f555f765da97db87be2e0abecc5fb1de15f5e03488f90a5d5f0e0408d8d810a08d269ecd8d2f8634f29d9c26727655f563478efcafa7240c4aa57d182fa0562be7c10904693636198832b1b195f3605380990a015f2e09181a2af9318142fd8e88af8f14ec2f857c5809e0134111444f889e152aa99d5331bad5f0e1978ccc8cd70d94bc783ca84bf2e2c04384b304be19aab74c4dd2dd15f06393847904764d9abdfc02b0a9511863fb853b12c50956387929f2b8609542304b8b8ce22e2c12f4977881218a44bb57bd8e121cd426294130a3e5adc22d84fea70f1d0c9c357bb880658a2bdcc2c5083a0f2abdbc4090c46205aa57cfd70a7a186ca578984af6b026405f57b3a69225344aa55ad86be5ecc08b92a12b5a0e22bd9c35f2c7e098404182a502760e22bd8c70b0ec15ebe8db82d9209159063be96409bcb0af46f257ad8e7a0c7cb238686af570b1494040d581aa1482bd4d0a1077641d2050d46301ce02841e457a7822a0562bd2c61d22a95e8e37d879d0ca93a8e3918ea2af430b141af82792f3f0944122579d8e160afc176579baf1e57fabccc3e107be2dd2bcbc2bb0e161bbabcac4af09154e9e19793a6af1f00a401681a2af0b1a3ca0255cd855a5732b0ec6b52c39544e3ff9512aa9b1ffcaa64e078dea381a974c16b25d15ba607b96e8824b059c092413d830204f2b51c04b2d4508ee310823aa9fb1fd4a7e544d8ffe5132a28c05328a14a6e25e929aaeeb1294bba4ea38dea3a8a94ec1eb25394f8608993e0ab7b024cade56c781265b1ab21c6292c8556960b295a48ed71ebc3b55503822a540a460c62311814aee3d192baa4271c8c909572f8e725e3ab14c71f2c515b3e078972ead9303c4b6456cb81e25b2ab4ac4ab2d9d02ce07880b2ab730a1cb4a48d1807a2342a58c0eb2b7119163e794b08b2317e42c844438c8a110aba1c1072f0913262649742803304d400c56ef81fe5bbab68c2a52da157260c195c8ad9b12ccb664577896215daac8c2872b2121c63938870ac3f047cb0f56518e0a5942ac7c2a32b1d568607895a0ab3b03f4ace54d38f56534aa83c62b2a0d25be3df896e92d3058c4b449678f7e259a0a0c17f028124de01f89369713080c5c4548581fe5212b5bc0972d6d5e4e0bf95bead43040cb504009808a002222dc4ab08b559ee07f967aac2f12c4b0b54db8f72536aa5bc4ab296d1dfe36b877ea5e308f497852e18956) (ReplayFast.packedGroup 6 0x3e764538e511cd6398c72297591cd24a144c4892f31e238acca18cef0e2a4c12731ce6b1cc64a9c7154e638a9a229c72884d11cb612f42fb8f9d1cc61154ca48e6d0c3652bc925871b0e564c4cbf7851f1c71652673587a9114e39443e6930b0ede38e430c924a9f3b39ac38684bd114e39447ce8e690d562e3c78b8e6d1c72651e39594ae9f3b12f44538e511f3a39b4ca2c71f295d3e764538e512bda4c2c6af8e39065e649c7ce938ca91b1814a46529b8e0602b494d594386624e32c48c7c127354aa630792a8aeff186ca2e5661825a115488548a79cd65dfc4534de386a61e9c4b148a7b1e2229c4704aaf902e16444c248e18baa18f2453c5d5114e5c2c2dc99451cb6083c1068e391bc651c4736861f08064892453d64f1c56229c5578e391cd61fec72d989111c25982c48c7fb25e65986736861f1c8a4d44801826b0f7a5b5a558c7c32cc12abe31a82332c9e2abc55899450902022430b99430e6a1c1cc4898eeb28b16e41068520b28739ac4708e6d155e2ac43e8977f0f52175472287e70fd60ab472d863d2c9e08cc9d192c52eee0834b43852104d6187c71c584d8baa18d2735d84d1cd53666240852091c339a4c788e2b328239ac37b98811abe0cbc3ea92f51c7214ac25d938d12ae396c470882d0bfa138c2298d98b2831f54c9fc81d0da6552ac78d84d254e39aa6ccc3e71bf60f8c6778e6329b63662453c8a71cd21c7c3918e6d3102357a453c8a71abe1cb49798e6c914f64fc453994104fe6204736872b1c72037438d85250dda63c419d8bd907ca33baca0d8811cda1cac71c871b328164fec408e6d0e5638e438d993f32830cf406e85252ef61bb415098f0b27f6204736872b1c7203745588aaf327e08742908481328208cc044594181ba08c410e593fb10239b43958e3901ba14840a998811cda1cac71c80dd15622abc38d84810112149419f86d90ec15dfe2e786110c693d762048bde91230a1c7ae401390c6224400940a38206028cbbf80e4b27b05740ab87d12c2564ee90290f70aba47dac9cc4bd0e0602b4274849f2ab164de0bf8944b26b216c099593391da11544bc593187c230d2c97c35f0ffe0b14bef83c9014a068ac96c0bf2f6a0b2c1e4592b804e01f409c5929802a21bc0ca54d7858a535ac57c82f315d649e29e8619272d55662ff955885cb1cdc15d833b05ca0bc2c92c3d132470f3c5c159218e121d82c8fc5890a8611ba990c4bd12614a6699092990d0d4e263ff93888cd70b24335581f87a6607abbac0f12ee95df6078977cab7b07ccade56c781de5b1ac71c7c131c51ee632387b8aa371e8ca8d58b38f7e62cac58c79f3161622e384988aaa431feca9048ed8f4623b2745c6f51d1554c637f9530aa3f1eb4a8f56d1847e5b42c8ed2c501120134290480d8e2a2032c8dcd771b0e11e46b6421f843e040c111591987d63102c8bccfd2a7a368a263c5010a0a57ac2639719273d6456c8a85f70c0a2eaac8acda30bf62e8abecd7d918694b3e40e92cf10411ed63da9446b22752d427559118a7614e476b587d8e1a61f22abc5572215643e06e92a4b21b1c743a6590b88a61a3497755b5821e56d29c6c6f7271964261e883d31869200e7a18802b20f1c1c403590587a20f345d3590387a20f345d5590187a20f345d95863888a11ba3aec70b0e6e1d72b23c71f0e994f360b493ccac731d34c3184e6a6bb1edc2c7858b08d24d723ddc67f2c8e58e209bc7bb0b0e162c2328136b1ff162c2c785dd08dd63f63da8808b11f1fecc475431a8622062c4ed8e90c3e6272c7dc1491a4504de09b8088b1e31d0cc7858f98e86548ac7bc6291da963d615d873706760c7ac79d2e10b1963b62a098ecb1e3037419058ef8e0e4c62c76c5cf2ce15ffe2ff97feb1d71cac6d758e98e56187c40c58e38e56189440c45538e5a638a2a8c5530aa2442ac73c2bb06410b96b7a832085bb0b7417286eeb1cb06ec81c58e38e5635b2c1cc64108aa60e2931c72d24c531c6638953518f51bae3758322acdf0afcb3758e18c4a2f3ac6fc0c70c564292c6ec2bf0689636e0c79804b1b31cdc3ad46bd8a761af2c47c7432a41594e39e96529d53114c75456338e6a5d7aad1c731311d1af62fc95a30d7a1b0cb198802b1af1a3434458d58c06596ac69c6f5100563461af838d022e58fac67c043007a140abd6d469114a4a12161c2c32f596336303965ab11f1c14c47565b8e3e381a1dec1912cb60ef2c08d2810db654a2a4dc1490c3a063c9d0949b0bd925c63fc82b50976604245fc2a105011b2e36786cb117e25c2ad1c7f312c625944c2897b2b451b36206835903261b32c65c72d31932574c63d2a31fad631638f8fd6b1870264b8858c192ca24742f545658aca4e442f558bf81ba1d0c9c386ed064520fe3fa86430e4a20fac5ec0c3064d616625f9858b1771b8c17858b98e0a4a7aad1d5a3100562deb3d8220b16b1c2c17858b38e4a4d9a070c10101c162c63019468a32f10e48cb54ff85620caca7f57a7808200fc1c6417782ee5e9a5c8c4890fae1cec5c85183880e627a89dd431102942568c1913b03be4252c57c97f28d153b619594ecb15b062cc025351a6a224e2c55c69b2a6962a606e831c882b064c31184150bd9629e88d926f0aba4922c52c61f2751529e9aa94a6b147186c54a58a181ba504ac4fc72d2649))))) (q (q (q (ReplayFast.packedGroup 6 0x3b441f38d1a80331b74373879500324d04cbe83c30792067c04f8321085933363c086d5100a0ab41f68683296666ec9d187e50f261fc4b2b8ed107d2303a588c4ff0c2d0fb63f283ed0f121b7437287930c92013c02680531672148c2de8aed27622c421f6c6490c9a0ab413f8faf055a1b546ff8d7333ba0fb40c299de87db37fc15686d507da01dc035952907690fb632586470d6a33343f299cf0c7e3b2cb8c8d730676677436a8781154e0ecca0e880507da6722a0ec6e50daa1e04a0e84ff33c3201430b541d8dce1e54bb783c89ae73334ce786b50fca0ab43c486470c961e0452593f70c7e3b2cb8c8d72999b673c35a82ad0dba1b543c092e3067e58bc4028ccd07ce363a6ffd9cf0fca37fc084863c9d971e4c323864b1d9537fe32482f7339e1ad415687930c8e1b5432592e3068a5a74b0e806b030a5074cf08dff1d9767043f84dff9d9609bc6ff59e18fca191c325854d2e32595acefc3b526665872ceec6dd0daa0cfc3b059db855a1e2432386490f022a3c9fb99ce9ae7595c6b959d9820e675eb7080bab367191c32699b2a7e71b9432386d50c9650b46cec50108dd0fb69f983ed07b63672ceaca5b33a70f24cbe59d1ab0e11bace7c6dd0daa1d82b2bd6571e8167367a28f1b03be3d7ace5c07900ea0d12ce4cd3f079e39cace3c20f2f9d5ece25f97b2b38b15f4cdb59c382f208d2ce0c60f08dd5f56bea8ef8b37f191c3248c2f0d1e30aa401c8030ca566f615084d6a89f1e243c987950f1e1e04107820b289d66ee32386493373020403f86b8b36f12c4ba559b58e963ef274ccebb1d32186476259b385460982cd8c6e50f26191c36a864b0f0212c4280858b08e5665e25a86b888773f0c7d9843b1efd54ce39b9996a94354cc76747b38f665282aa7c5d52a9d66becd79161037a40e2cd7c1b3039240bacd6c109301d66ae37a9356b3534eb49a298b2aa8b101c19791f085ab49a493b9207237a492482b90c324ea14443a582d52a895de63699778b34f092c09690f0b34b0fb41f889a0a4b71c4434e95c2955317443f34aa78d6a1adc0444aa18baa0134029852115422a9c55486193341430693390c10a1a496acd1d0bb0a2a4952cd0d26b24be1434862599f8e6a014c02684c50a45667634e88a68fa71ce43e99856a90f1ea4a43599b897e52bacccc6a10d09665e385833b0ec15bb602096eca76f0ac49db51b58f86100c8da5995809e014c2e0599388064da2c67d8cf0c52189464858cf994618ac74f58bd8e2e4e92b98d7e50e221a74ae595c2898313042f9531b8b2a166c8aa49498a2252c245bc0532e6120c6397835907ee1f24137998d129220c445b9315a6364c52abdc6ed0db6633aa3ec26731790c2625e947c86070c24364830287430d4c3d383ab07410e9e1d393668da31c5415f957b0da151a62fe9468a8af12fcc9394570a3561962629864b3234da49a2896eb31f1f043148818b31b1f14988598b8f7e20627bcc53b1ef1036626680d90a515ece31085ee89db1be4bd944e589da1afc2724f43b1623d0ca8d5989881e58a2cc3c7af2b9609ec14f8386b30b0a9c130436586ca0b241e544478e0a2e4c9c49465088e1e145c553118e4e4c42946c53d0c361f049465789897e5e22cc1c7c30c464de2a49c92106be5464a4992933019660604c80329c1b38342f7597f8e5a101c40c597db2122f7c1f48e72b2f71ebc020803f071565e63d7838707060e3261bc331186d4ade15f92b69123012444859778e664e7acbac53d032617cacb9d9730be55ea606381492f5165ce4918877040965963209964af1b1c2cbc659718df653e2c4ac10306266252ba4c2092e9165be0bc85bab2db17e46fd596b882e596acb4d9691932186c64b59698c4618a475a5967a5465e1acb2c6ff2659658e204840316a1353620c8d4ca98f531c4c4596187d22f8aa95c4072a55657e0d295bb057e0bc2167c6cf059d54fe08395baa723115437d955903760734c02939132b94a0e2fc9283105e54facaec53b08aa17dc2b453778c3e4dda34cc4bd0bee14ec37e84550fea190473689392576247c48e893b11ca24c447e88ed09d6138c39285690526129c07b816f0d3125e622a89792a354cf6379860308aa4cf4c5858a38f82628acadc71f102d53e629d85f929f165663478870b2af1884a7c423b8f8a08eacaac18b0be54cf699e9842b2a71a3c4ac8ea2b21b1a3cc865951af7a185a97ed80525fa62c23acc7590ddd653e0258049316515ae01b803b0ad565363849388b29711dc13398b2af0f1cac30f881092bb186cbc3895cb28f12fcca3594983166022100c405040163c62108820917b0ad445e57ef8bbe1eb43f5529b810a020c7cec6b90fdd2b863558762859f0b3c27549258e662b8234cc9250d3139b649c96312a3539ae38f86290f822042734c51f1cc712b42474e5b865e4e32728c7d10fd92b863828ae09c7304241a74c7b84522f660c7915e914f229c63d8e631cda396c5ec81a5031e45ec30e86211ca2511471c4e63914e31ec72d8bd91c8b0694311818f22f538ae86281df22a9357e2ff929a99df17fca5748a79cd6398c72297591cd2229c7288e5b19de39b438f98f11c5612f4a5785ff17b133be677930b1c7133be7358e631c8a5d6473488a71ca23e7473693052bda396c38a8d5f0c3233bc1a3832d2411) (ReplayFast.packedGroup 6 0x1b740618523093203c437387950a5e23c442596cf07922f3c0c98bf69e130414bad4f03836e3cca666cf5f03763c121a5c34b01863f5436e86e5199a3c0cb0b8f730a463cdc78485812d0e2e5c7e18f4e9e1b401ccda8fee9e133f540618f031ee63dac79b86e50dba148c7848fd52c2e3cec0da8f0d1e163fcc7884f3b9faa585c79c8f3f1e763fce2868fde9e6f3dccb0b87890f2616da784cf09036a3cda7b9c6dd0dca19247bb4f6b9e063db40618f6b0a1a3dac3728fd50dba148cb0b8f6f0f121e4c2db8f731fbf16547a74f039e0606fc7ff4f039e06074c7b84f4180861e4c323864b010a020c037807d030e5d2c7a0846e9eef14949704ccd869633327a0c1370f261e04232858b02fe5b8c09c4d9d9b3a39ec3008e769b3b17fc3048ea6999b3f54323864b199a6714b418634999b3ddc0db8f408697030c7ea86dd0dca19241a58ff30a4a4b847e187891b3a3ecc3c986491faa1b7437280c30a4a4b842e08ffd2e8e5a740218ccd0c923f549708b971f9b177ccdb4f539ff63f742cf8f54999b1b7437280c30a4a1e2456d8e9b1d42180479e8ffb1fd23d540fc8969191621941058ccd10a220947e68e352efa104c00c4d9d9faa1b9432386d50c963d4ccd88d9c9ea7030c7ea86dd0dca192429292e11ea63f0e7e18feb0a1a3f7a7a9cfd52c2e192497087930f1216dc9658b971e9d200e3ce86fb10053d3e7ea93b11ea52e5e7a78b969ea70fa47504f4f9ea616542cc8f4e9ea73f6c2cf8f52a59705e4aa14ff386963f547f996170c793ff6323864b013213d4a7097129fe760743c987812e963f662ef858a9f67013c08e84d69f3f3ccc7c381cf1e0925163c4878105564fdc03797ce91a31e4c323864b0f0212ccce8971886973f541a581171f6616047fd8f89128a23447ec494582fe251408b86e50daa1404be68f9f0352068c1058df29fb3074c788434b9faa045c7d9858106963ffa7d5c6e5022e3ecc2c080c30dba192429292e11f863eaa7d9d74b010a04ea7d5d9c50f261e2432492e10b6e045c02186470daa19343258ff31fba165474e8adb26825f34237808709663ff433a827f1f550d2e08b87890dba1b943c98fb314b602640299411332a06a428f8fc306962b6c56e861b00313ece37285f51faa030c36e86d50c92149428092e11f663f0e28885151fb13ece3258fd50c8e11cc36a8fb31cee18249828ea69f671b542ff8601260a39ea7d7d5b7015d3e96a9c81969f4705a4b934f7f894a172a7bec7890f26013c02985bc9ef70134a854f4b822a4d021dcc3b9073a2eda79ac2471de53c8e9ec968a89af1934325803d33010c4e14e831309ad3c7e0c285c49e330414783c18530593b2e08092c89bff0614be74d49821e515269cc2d92b2132de2018d48949b29340eb81d91e310e2620083f71901006665b838900320e4c2188faf173a3ef21c4c389196f1b543c088051c4232b61f48bca973b1924326829d04fd2a6e54d80510dba1b9c20e93c915371e5454d4b3782025d6a526cf4903d63c7a0c6c18d195a2d9a00cc0191f8d0fb631987ea87130e241f6443b88760fbc1ea8e72887730d41eb8bde87db0fb4b4e97dc87db61dcc988dd887131e0400c8795070e191c326838900e20984b4e83ec87131e54526843b0dce0e241e48b37100265f259bc7950dce10ec5268389079219243c08019070e4acc36e8b9d1aca39ccb4e99b325960c8418f821108510e2659b8389173b6494b4e9908871300643ca997b0dce0e246b283c3199a10b21c4c0190f2a65ec3c08389022e4d0404f8649070e4acc36e86e706420c9ccd983392d3a39cc61a841d197a540cbad82291e0e57147bd4b3780321e54cbd87810712045c9a0809f14b619241c392b3048e1b74373864707d20f9c5ce8c2b17060c8437d978d065230cc765871d2c6e5e8a526c6491bfe1e3e3c086d5100910ee324864d05ee0a0c21d84271f4a09bc3c783d3079e3bf4b4e8d3888771b9c3ca83c90c92193417b8283003210ec7d18fa5085a082c21b8f7a887710ec17b80190c9229341378b37199a10b465b8c2f1f8608a41cb8f7f1e9605e4be7443b85ee00643248f35149a09bc59b8f7d199a10b421d8fb30d4a0bf47914f7d8dce1e541e44f358c92193417b82831f5d3c1e7be81c31e0e296c79a4f9f94b601b4ba2478f914e09bc6b2401980321e3c7cf85df28855076042808707694ec632386d50c961e04982944708e53e7ecdb94429def3e047bd86751f153bce37d879d2e9a37ea5a4c6490c9a518259cc59b2e591e3e3c780190dba1b543ad4a9b999a5ee21f6c3ed1691293654d8b3904de2932765d9bf186537fe77e83e9185d1e3e6ff94ab06fe1e4c3f88ecb1bfe52ac1bf87890dba1b943ca878f0c921e04a658fd52cae3d042b08fff0bca175431994511fde3e3c801851f1fc6070c2858c009d9700648034dff9bfe192432682a904fe00643c487950f1e191c3c094430bca1754a2890071faa3e7c7d78fe30cea19447794dff8032191c8038fd51f3e3ef43288ef70e963fba666c19d199935ce08b9568999b067c9a043ed87d2278a00cc6e70f2a191c36a86490f020ab43f283ed29661a0c54799bb274601ec1da8805199a0dfc00c854d301a674a00cc7810daa2014324864d04fe1b9c3ca86d500320d3ccea82f280331b9c36a82ed0032)) (q (ReplayFast.packedGroup 6 0x192c7bd42379e2a03dc7f742199f521b9c3ca821104123f2c1e58f6d073a37745df81911c01018eb428c0901f603a4298804d012e0c4c7d48063049e08dc10c842f1f95093e32686472b1e3e6452d8f392b720b34bb7423781f63d4460480cd0c9a191cac78f99049e19447f6853106263ea4026803d012e4d0407487930dce1e547b683c9024e06c411b83b91f9508de155803d0f121e4c324864b062a11bcb8b92c5030616ea031c0fb0c9a3024323958f1f3214c41898fa9046e013401e80972682043403080e90f121b9c3ca88831112216c3488f5100c63f2c18a96bf01c64bd41e495a88d2300f4468424f81f6193460486472b1e3e6429883131f5208dc026803d012e4d0408680610d223f2c12788831112216c0318f5111a33ecc4688f311e720ddc097406380c2018c074839d2bf1093e11b8063049e0b345cc469198121a4415480fb0c9a191cac78f990a620c4c7d48237009a00f404b9341021a018403180e90f261e5418a82192b165afc06f846f1ea2049c16681d525c6093c7f584ad11063f9c42f859902991a4607d86908433086418a80de9127110423d414b9126052a604c0f91f7903367ea8fcd01992e7624c92ec971b12749764691886e3f12066cfd5019a1a44a214b49835e5c1a3b4cb490ed1251615693a291f330b460485f9183d23460278f4a9007129429793d30b8d033606682270c7d1da602580491f4d14c607d8f2688df1b74372851f2cf5092608993cc819b03341248f8e86970ab497142499faa0924298834b0f121b7437287930c8e11bc22d876888df1b747ea87890dca1e4c323864b0c1e11bc25587698b6e147c7f18fef1fee400c2858fde8d23191c32584b333825c62298c34b0c690b4e326864b009a025c16942499faa09241a5d617338a2344cdb80430dba1b9436a86490c9a192c28085cf2626147c796804d012e56bc169c0330f261e541068209024d09267ea82492886191c32584b308de010c3c486490f021fac54799db333e26d2124c50700861b943c987950daa19343258249338a585c46885011e5a0134ad78097041a0824ac94249849212cca2142498c8e192cba5942b08dd03360668fd50c92141c9708fc28327058cada40cd86963f5406681931f02192497080c30dba1b94292419381863f5436e86e50c923ddc06186dd0dca191c2918bf90dca1b7406185230c8e192c7ea8193096611bcb8c824905a6183c7a042d39faa12cc32386490d7226d4325846f0d1a1b949d196b50ed24fcc2fa86908493030c36e86e705560a847da8fa706420bf45c6419381861b743728f730a463f8436e86470daa192412440cd8696030c7ea86dd0dca191c36a864908ee064c7c180cd0a463fb4124cbfb0a622fe2066c477019a03ac323864b096611bc06186dd0dca0922066c6470c9612cc23784d108ee030c36e86e5019a0754a5882498a463c2c27a8f41136a5ad415582a110063edc17e8fa8819b11dc061824905a603340468802819b030c23b82d30492191c32584b308de1344066884d27b202c4401c6470c9612cc23786dd0dca1b9c2918f0b09ea26d47a08b8d11f25ad2169c4b300862512124c4b300860bdccde8fa905fa25147db419388ee0d2c06186dd0dca148c0c982491faa3e1c23b86470c962fe4169868d096650b4348c80317fd0b4e3248bfb0c8e2fe436e86d51f163bdc3478bfd173a1d7a124c1931faa09247ff86470c96585cb41869084933f541a581930dca11dc36e80c30a46092416996170f121e4c2db92cb1e2120962c0979285a71b9436a850111a23eac7fd42498dca11dc36e80c30a463f544da80430daa512478982490a022342124cfd508ee1b9436e80c30a4626d402194491e263cd43c4879305a6043407880452c2e09247b785b71fea2fdc5fa81f30c362d5c00c944f104909267ea96170a9a2dcc3238bf908ee1e243c9864d0b6e2fd42ca8f3f2d860a1412482611f353cd63c487810c8e192cb8c99b70fcd3c4e23b87890f26671408a85bd1e232e5c5fa42d38dca1b7429182d289af14e42b442d3ad3a2ffc3238bf90dce1b5479a82f2832711dc24c834b1faa064c16984d691a31e4c323864b0f0211cc23784b10b150b4e2fa86e508ee1b7406185231faa191c36a86490c962fe45fd82d30a0211bc5f084b309ba3c4c298c68f0eb62ff2169cfd50bea1b9423b86dd0186148c24c80f1008a04142988bf71e2223447a089b513661e4c3c08fd9338a0b4c7b74f1197c203042fe969d17fd0b4e082804309a2119429796b511ea0a1444388392f0605d47a28f67001659f44b092d306d63d847b28f6305a65642468cbf70c8e192c2398bf30bf24a9c5ff45318dca11dc36e80c30a4626d47ea8a5b0a621a4646894428a633f347ea44d78dca1b74061852301e2011432386490c963d7c7888fb31e922fe45fd89b514b6135c799810d02c63cdc25899b708de153426895d32d26216c142869111b63e2c29887470d713cde79985f50f261e042c58f850ab62fca788c0f11e0a023426e882b016123e6150832083271b9404984770dba030c291849901e2191c324864b0326134426e846f010212cc78896c910a623e42998bf70bfa2fe45fd8bff0d1e5a740608f129e23134478881d50c8e192c237808501022ffcb4e80c1046a3c12788c5fd17ed064e372818b08ee) (q (ReplayFast.packedGroup 6 0x293a4f7c585157629a454887c308060d4c35e8b16903f19b4529455191a216143378077007e010c03c855113de19b440f8a0308aa3d0c301910906ea0ed49084a5387c6280a4f7c66f0aa223444f785510cde161401f804308aa180c8848a5314d204b44e94a538b0a1544c58897524fe00fc021866f08aa180c8848f43157601dc03c97bb076a293c1ba921093df0f8c4f7481f8cda207c5064a138e3e1d3a4f7c5850f462aec01e80431406294c38b8503098a297c4f7997114a915464688a6111a2284c3378551167a2a642c287a30c822aec3e1840306a64c9c533c98508c22c6a2a8ca2111a2284c51288d10b0a19bc3d1864115761fd403b803f008601e41da8a070f86100c1a983ab264e261c4b28551243529865018a6d14431c544034a138cda641c51448d187be0b34337807500f20f9c53688d1069e29a41988a130b0a010c22a91f691a30f9c53687a90e0e19bc2c28abb00f2293c20188d114ce4da44c4893b31b21a344768a13a54e294a468c7cf0d42505a337c66f14c2220c4158a6d117b0f9c501466f87be19bc50e83e310d22c9a337c5850f4e2aec020804311061eac33786710e1e1a7441588bd141a288451486031fa22342444c71f269120ae02080431e151a663d186988b0b20ac4448a130b0a2a963088dce9427010c01f96a5157601045448ac514fe4a443348a7915221c7c7a08a828b0b22243d6882b0b0a22f41f38a1294fb0ca49684a159e822c5a509c043164e19a459e45858f5a0104021858514262c9ca6c8a289427284c1f18a6127fe0f4c555458595760f9c37c871f0f8601040218b270b0a100cb154a1395761c7c3d68043007e5a9402092910ce21c4450a8a0d1e82286245ec04100863cdc33486710e222892444c82b157601040218a7d15e619a43d58afb0cde19c4346871114261c7c9a493352f7520ae01e8041105622245528ad1117a2bfc7a48abf2af62e1450983f113713d266fd8b098c1226e245ed2a7157e26e455d88070e0e2bec38f8715142600fc01e8041015a415c81d901f049606e445e8f4a95a320ac55285f51bf62bfc9538abf13722b444348a1295a300f402080ad2076092c1ec8f4a95871f3c35087e6954b2aec01f80432d4a373c3f885f50c1e18443c58dfb16362c2456884bd295e1c7c3928b3d1ece2cca444ca7d1b9e17d43088dfb153120ae01f80431e925a947a78f611b9e1fc42fa860f0c2214dc3cb8abb0f8625d493f8f6d157625d4561882b1112186c58d83f1138522269c08b03161212f42f883db03165ee4552482b901e01dc03a807900f620ac444862916053db620188149ec3010c01f96a512ea49fc55d8a7f1ec62a447b0872515163dae3e78f678d423d963d6951c9e9f010c01f96a512ea49fc55d8f4f140e29fc3368a911ec71c7c7b0cfd715053d4651288a114413d3e55d87c3008600fcb52897524fe3d3c50a8403102a186c50c4f4f95761f0c021803f2d4a25d493f866d080620549938b050c362c5a7a4c97524fe2aec53e87c31e92284c3368afb08064c9a7a4cf49079e3d2e52c93ff15453d261f589b89e6f3cdc50e4f45807e010c2a085cf0b193d0625e85fd295d3cfe02394789e7719049f44f39880261a279bc66d16453cd60f981eb22693c9e84381ef20c93c861e999009e37456c840912e95774dfc55d4f13a2fe467c32891949e231e7c37a94f89def592c48e4abb95763bdc788886914593c464ef83eb14e13bde77b89de9e171eaca6c4ef795762d1c1f78a709b2f1154056903c9577365c5a3953d145a0f3c9ff8aba9b2f30241af8fc898131ebcbd34b0f9556220c55b4ac59512220c54c4ac39586186c5624a5b8f4651ba4f7ca550c3e297a4f5c455251d234637a936c911320ac311861d161d220e3d8987c90d30aec38a968c864f014402686ed0dc20c9a415c9fb13de186c4f54765ae76143441546e78956618a348c19d06ce5ee22c7c40907f635922bfd2f5299a1242298c56f0afe1e62237c2df05f10c4e1898bd087db1ebc5d087a907730f8c5ee4313b1462f52169c6fd0ec908de98f8bda8433086491f850d2471086628a8511246d018e0318f5a80cb008409c406380c608dc07487950c8e19340328313043206141dc803d05a64b221dcc2492b1e0aa495f4313819a114c37287930daa1e0427d858f2aee5bd4b4e940f1fd203c4794424fad3a185a10cc24f00c5019611b806300ca086407480270daa1b940668453017a13ec127c7890f020fb210cc17f0f2a191c3268781049e04e4124958f070d019603182370dce1e540328f190132045c1e181a880cb018c0bf823701d21e2436e86e50f2619243258219049e57f4189824905520ee429285bb09262e5c0328f2d01e23f9a1dcc0cd08a61b9436a95b10bba13ecb7080bc84935a2479080f11f6d01962a6806501d208d40ea824886273c6c0788f6c8433018c11b806100ca03a406684530f121b7437287930daa19243258027021a02f427d8f0903aa18cc10c85250b76124c5cb814d10ca21a446c89170b9603347ed83b91fcd086607482370dce59f40138d970626018c36a86e5019a114c0748237004e02f427d86e72cfa365c31987890f263c242dd81d5007a00844b0810d00c201944478b97029a0864432886911b2245c2e58fdb07735bc47fa406380c63e3a127c03d0c9a) (ReplayFast.packedGroup 6 0x1dc1828b47164e1d1c03c807b00361ae439c8077060a516c5a3401b80ee2a6403c83a1003609ec5238305168e4eec599868f04de472200bc01700ee0f8c3048acc910714548fc42ef903a1b4c17746ed89b64882304c0750742220c30440df8dda13fa00ec1e503ee44aa00bc0df060a29c400b807714da1f34a7a83d314a1005e52a801700ea0e84071888314d228bc1978079069a0c14538801d00f64274a6692090a2a12348fe40df910629a41d08a2f065e01d403c834d002e037c4f288bd14aa031c84e48bd860a29c497a83050f9a29c2441c077110629b4035870b117922ee29e85f0910701dc1f1806b0e162b32337d04305b246b2209c1c1035a409a177c3a100ea00f402080790dc61ccc177434984de663210cc219215642b428590a880ef59b403b92a7154a220c182801d00f201ec1a48b01157e2bec3e692f5299a2b5c57c848d0d7214ac347954f24a611e4577434980ee4a9c18283a100ea01e43368a4b15aa2d0c4ef9645145a0d2419684128cdb1f34c9f4077a54e220c4008305074201dc03a801b00f201ec5968a4115921f3497a8adf0cda2c8c29594cd04f62b141a68b2104de0cbc8e1466d91060c1403c807700ea01ec5c78b2c882700f40218d9687e317ecc524305874201d403c8305069a60841f883b70826266c1978407074201d403c8305069a22ec441880f0082010c21391ab23da19b44aa866f079e2872337c6f30ca25f9a336c3f124fe0f3c33743f18826266c1978407074201d403c8305069a1cb41f8880f0082010c4ca93ff0cda2c3c504842714ea46ac8f688130ca2531a4cac3a100ea01e4182834d3042268450183e11329268603a807900ee01ec1f283df1341266e1d0807500f20c141a688bb0082266c55993ff25be29a41ef8a2493370c1433683cf1449234637984070e5a4e9c99a9368917722ec18283a100ea010403c88d1069a46b2468c3f1060a2cf4197841291770fc41828b3d08260cbc1f88305074201d401f8079069a43dc45d837714d922ee1d0807500f20c141a6803f08260fc459e9545101e01043d792a1084d22960da9164903f4f8c117455589ba47ca182c3f10826101c2aa82b10e5a0cac40f918313124be4182966d04ce2284599826f1531207e1f887c315321efc3e187072c6a2a2a2aac3f12cda28a4385806a88271554209466d874201d4304c079103d15563d783f10742291c01f8041254228cc1e7953d13fd104e1f883a1148e28bc2098a430e0e266c1d083eb13fe0e841ea968d057e28ca209c747074228bc1f88a471106290403a804100f20d3420989ff04960cc48d64413874201d403c8747103d0fc630483f10826155433683a1114a28ec5198a31081e63344cd48a58c12229453a83dd134922961f884130aaa22ea304c3f10826155433687470c1222941f388bb140d15563cd879f0f3a155457948bb882619b401e8043082e596c2fa8504914b19b43a384130c120e841f389fe90571e7cc66466f874226a44ff4609874201d401e804100f21c5c15f82ef869a0bba209c609080e104c9ff882b07e219bc3018b088cdf20ac33787a10cda596c1f789a490570fc43368abf14f21e7cc6689ae8c1319b41d08a3707e228ecc58897524fe5eec518441387e219b41d08413146e28ec51998b112ea49fc304441387e219b42098aa327aa29d43cf996a8827104c1ee89af07e226e4336871f0f3e180c70389a48cdf0fc43368a4f14b21e7cc6a4609b31228c21f8cdcf07e2183c1f489ae87e319b433783f10f36634ca34860887e319bc336871f114a3d041f898d30c1318244e143f18f3a2c4c41589c307e22862452cf45007e010c58194690f42297445d97a68cdf25d493f87ad1e8a19bc4098a7f0cda204c7b1466f8cda1c7c1d08a3d1e8228fa336c3a1114a290c396866d15f619bc01f80432d4a285458248bb8f2e1fc2452c8a51176234452949a99026281a468c8bb00ee01d403c807b334922ee45293ff1fe1229638588a490d31cc4ccc466f87ce21a433788a5900201aa434c3e7074201d403c8a25103f0d34c10466d903e19b43cf854d074228c42038079003609ec021866911422a2454586fb280e4db240fc66d15211dd613791b48cdf1c243858a0c8cdb19b433783e314bd19be20187c30f3e01dc03a807900f61af41a983e9134119b61e993ff07d226a22c2c3531e75154645298d2877b1c7c20c8e068743161455d80430742154433694db27fe19bc1de8a99167a2c9c55b87c32f7619043d1835914cd0ef61d0855127fe19b41de83d315650ef62a883a115764ffc9fc82bb0b0a153440f8975270249fc45d97bb264e29d43b98775280e26941de8a82903f00f402098b107a62e1454e466f90d215462a883a10cde0d7c1f283cf135119be60483a08aab0104021870f0ce115461d093ff14120f444ca43a18b0a2aec3fa866f0c821e8c46885511406281c3e1840306a6286429d84610742261413397bb26d23d422a8c5510cde01dc03c83b513a627bc4c48985125e207c2aa886914d9155655d87c30b0a19043fa804100860eac6f18a610aaa0ddc8d84a618de600fc020804321ca43ec3288a13065260824e9c66d0b0a00fc5348a910756274c096910093df2aecbdd881f90d22a622a8c5510bea23442c2866f0f462aec6fd897524fe207c4f797bb07c6)))) (q (q (ReplayFast.packedGroup 6 0x289c634c737067664825cecb31164a1a3457289cb173a24d493f890318132a5c4388b070f8e50145229881168a2c6420198e8973b1a344c780390076195c32c86f30dfa1e8c59d8acf15fa1adc35a860f0c7e2cf6118823301112cc634686ab116b2cec45a8a96964721c49a29284916b1eac57289cb164627dc5988b450f9a00f4af687eb156a29141d48359081622d2598c9cb15ca5eec2019595130a11dc23c9355160e2c644d48afd07e2275a591c7c70f561c9c321803508022b9c5228b23168a1fd4bdd95951312261423c88e5125e2c1c9a48a2716322cc438884bf15fa522c56786f70a5658e2598d3550a766024c248de303162ad44908a6a964751d458fcb0704762c62573c401065e2b9a58ac72508f2189494b4ab78c5205249b88b14922700e401d803721d6198c88346778d565aba2b5d3bd0a72609c1cd85a880b7105c55b405980b2016c02f805d007600dc2b585690b961dcc48988db2d4614cc3478676962b18a495544eb806a00ec25e85fd09d52bde01d80370b8617542b38539160d2b2e2fc8b4894cb1d0ca3f4a1f807200ec347865693972c544e58b2316620f8453287af288e0f4445383e5143e0f845328b2316621c54aed8b3d163e00d401c8acb12f2184457b4b498a76613a5a3c7c131392d0e3888b3d857e248412e94932ff52cce01a803b30252cbe3cf85f90a76613c47f88e5006a00ec3809836965b00e401d8b278f3a196a591c3e913952a6e1cb957085df05ec10782ee91d71f1423c87270c3212fc29e88eb0a2d005e00b8a9a9643005cced4aa7802e2a9a45bc017116d04de00b81369637005c9ae4b17802e647212ac01704a92c4e00b9760961f005cbb441a7802e069a584c01718d12c1600b95129607005cacb4b01802e553257fc01728952bee00b944c95f3005c9a64a8d802e2a32579c01727ed2bbe00b93ce92c3005c4b04adf802e4efa56bc01726dd2b5600b93528b7f005c2df4ad1802e4b4a566c017258900ce00b80328113005c0444ac98e5a2572562c20b158a5d6c0bf97cf00fe04043b18aab0d421d8436d978f04fe0c845c7842c8aab2b242aa91ff09b647d22aac4e10aa92b26820903f09b240f2562cac5020a0424080820b15562b2421684292f1a0f049fe832124fa568c9594ac984162aac5628109124a1d8cb1781a52f1e66149fe4ac5971e082c2148f0714b92afe3c687ea95772c745858ae904762cd255bc26f15512ace17882c1057e0682555c73330f12aa6cc68aa5a68a638a140c28129c60a843f74aa38c821e941a98962953b08c4a0a427d8e821ce413e4a99ad3e2012548c7a3272128be0258a2e95171fdc7bc4a8983065782542c61928ad224601c889095071bf4c3342cf8d820b3a4aec7c112b929fe3cf94f894f3616cbec42e58e160b92525c7c91495291e3798a468e431e4439046a38a561a8a53ac7ff29ad0e26201838894e31314b2e4a6d8f46657211dc727047529a637e993292f31bf44bc4a678c3a53a2530c5ff3271224e37e97f6825f058c097453f892e224a03dc4cd00f501062568040898314fc2604a5f8c265faa52ec7af29bd29663d7937a94ab011c8aa46a584121a92529c6272af129463d19838949f1ebcad644c78e12131a35ec79f0d79292e29e949a907f1efc41f4a478e3a4e9a521c7af31a1106e20d98de94831fdcc2c4a3f8fee60f2100c18f040128f63d7963e94771bdcc214a37802e12d415593ce93735b2c9f289b89467081ca81412f821e04ba518c2e32edd28be07d8b9c92b7136c4ad4a2d83f2058c087859f11b259e24e1c3e9138528a63e892c0944b005c23585450b7e4d4c05b85029447454c86181df234528768a981eb218528562a08a14943315042e88994942b014c02785d10fa216f2506d14d0a1a453a504d47f0a425214af54a07927258c44764a0392964cec38484c50e6a192c32480cd2e2e114c291988b150a5a3c19d96b693ff005c4a5933b05561cd426294130a3e5d7c08192c50f021e4c3c485db283616ea4f7c94b26760aac3848735098a623427d810708a603349b1938906890e2e3d7838a8b071ebc2c188a293cb1c24b1a49df812e5c424e9c59f27c114c60c185312bc1270e1f183e716d5236642888d90196004423d425b827600bc03f808704b65dc4c1849b983ce08ba21fc4d1087e11b24d7cb3b0e2a288a4d4c5410fa23ec24d2c0170f161f9c65382ad2901170606e8743083a4caa06cc0170e861f5c244868b321e036413c936f289605542e049a196ba32643038caa933718943158c9e932b1eb42c5495b81e62d2245ec49f094e48ea390c1830ade5782351c4bb0e42145a304c54503450e863e887ad15510e3e015802f03510e1e3d78386871b564459796c6860b05ec177c95b0f5e64f2163c2152335036e3d78363071901ee16380db015101e63d4868d0d1e1f9c3e788a680ef005c04481a705561fa203ac7050d56570a035c44b2e2d010e00b804f27f501062d7838f005e123a01fc7090e621a8c3ad401b8da61b8c1794017807e1f3400b801b05de3fc201fc01700360c147e44017a7fe005a01ec7cd31e1006e00b87af007e01049508077156e006c01e8041079e0bac514401b802e01d403b804329b6006c59e870b00d501d61d099ca80d701dc035401b80ee0e84523832f0e8e0e8403a8079069a) (ReplayFast.packedGroup 6 0x519c56997bb14ed001e48182b90f5a177c000868d000a001c02f847b280a13ac1388ac128ea28d2275d30b10e228e448c83d3153d11ee02f87ad0bbe29dc138c60f08d64a442c385890a8a0dfca4b4005a4fe1c74bdd800480bf1eb42ef805d8f9a1faa003cad329164d0c586887115d50016481927f000e001402f805d0f7e5e1c7eb918312de259c23d889704e10ae615c83e9136d0ae63cf85f9169252ecc6940018fe61c0425e8b2f09d6238c46f88e71252257c596879b0e3a5d541f183e7055e00045788a570f762842000c70109d6237c93f85fd11ca25f41e983e731a61d9c1f484bd27021db42f885eb0002239c4af889b13b9000600280030002188c8c18195057221ba44dd30b2a3e4dfc34697e70e9a14ac51c479b8e0213ac4718929165a237c9c08b2f0bfa0f9c1f183e913a222a43cd99272882186c44d48a995e2295cbc58a108f3726f43cd89c69137226c5758b2b0cee2d0244dd30b0f9a4c7c571479b8d560e8232cc2a507690de602c83e9138101664e5837900b1139e01a803b0bee12f437b991316910de632c8379254e00d401c954b0e2a1c345058a1b12f2285a1bcc6590f520de4a9d8a1086f34a9c3089759260a52a438a89af1436282c1bc8935127a49fc47384e7141e4c2c51597bb1409196632c83e529aa26da32cc659254e0f944d64659806a00e432c8979255a0f944e3465987ca27022b3c40331390b6e01a8039007646ecba1904c80b3272c02c85c30bbe175457e8b070f8a0b6c59d8567144e196459286770e0a24945728b4508f21894983890b13161aac3ad997f0e6e291232cc5df15fa00e401d87a30dfe196ca358af68acf272c4c785670cb22a341a087628cb30d0c3b14567931e179c2ac8ae50bbe2bf42ea8b070a72170c3468aa7162a58bc3998b448ab31c2c99f8aa71e2d0b6e2ef8afd0baa2c1c29c85c3139600ec0668039006e2c7c51382db1312261c49d88fd154a159c59287a714d619fc12e87d921e23e8454442db93960b6c4568ae485b7272c2ea8b070f8a177c57e85e50bce170c283847909220b6c57b88fb11ee4c1c30c8b1885b72bf401d80cd00721e6c3d187a7164a29ac33f825d0fb2244c7cb96de80b3272c2ac805915fa2cc42ac930b168a272c16d8b3b0cb22c1c4d4847711362c9434783791266259a44dc9a908ee4c2c5a282db16762c6439287bf0fea190c01a803b26862b3c25e86f713ae556447188df262e49fc4a693672f6e460c9b482af04ce27dc52283f52f2119662ac930b168a272c16d8b3b16321c9401a803b1fae262449d88e506f22c949a18acf0dee55644eb43798de6287a16dcb1926162d1439287bf131e4cfc38586771e2e4c64592868d154e0cec522840705b62c1c30d88191312327c54b42db8f5a1f44a0d938480b34c2c5a28b33160e0b6c59287a300b20de459d8659309a24f42fa890116922c621bcc7250f7e00ec552868f0de6234449a8929148a49fc48189590e860aec9b493470e9e0fd49d94059964a1e8c01c803b144e1bfc32d892912b20164b2f8b3a80b32c943d1803b0072289c37f865b127a2404473893512062c1c2a6930b168a1c94283984d2f7a17d4567805930a50b6e5998b070fa215349858b45131e00ec066803500721eac54b8403115226244c389851276226c97c93b911564d5432c8379167629ac5328a2712a61be419883cf148a0b6c55a86cf06be2964bef8b050a6e27dc0c58b190c4617ca532c7d126162d1433f94db0d1a1ac4a8b94052b2a291423b8a6496674c2c5a28725007622b44c4898512764ee4497865916762a945928b330d1a4d2451393550a722d143df87f50c8600ec0668039152e100c6f1940514d6291412e8b190c3624e4567960f29265fd42148f94966714e49858b450f7e1fd43218a971bc629ac33f8b31944e2c7e1f289d6954b1e8cb164659807200ec33b8735164a1e8ca8d8659159e1a349cf48ad952e22a698599931689195e3f7980f0ec515664e58ae5163e195c4548b07152e1564592868f16762cc457e8b33115a26241bc88b514d62d143d78aa496671e8c3e28039007624ec9dc865b26221bfc1378763144e0cec5224b318ab22c94a8f8b4500b622d452289890e6e1d74472939f144e2b3c37f8b3315cf17d431a45598ab22bf4a33951f159e2d1402d88b5148a262447284e716761c14c6c45598f56156445a8b45154b1f343f348b58806638a2acc53908f21f144c48987130a4ee49de9355262209bc5228aa50b52168c1cd88b50ab2649c58c4aa58c4a189c5a295ed13ed22d63e2864308c22c621bcc039006e0eac1a987a706f122a658f89cb15ca22d459d92f30fde2ab45a283a90f361ebc3df8a6b152e00e401b840306a60de4454927f31d22c6245acb1f13961a3c59287ab1559139e01a803b09761bdc29584e68caf2c7c57289cb007200ec5528b3b116a2c943798ae70cad22d64e58ae5163e22d4552cb31164a1eac4928aad168a2c1c54b887108062a92598cb3115cf24d493f890310e22c1c5738c0913ed2cc63f7898f007200ec32b86590dfa1bfc3cd87a50f462b3c51387e714d62bf43b1878b0762183c1a18136963f272c572868d16622c945ce89f7163e2b9e54b8c9f1312541c5a292f328ea2cec5738a44993f00e401d893b2772195ca0286f30dfa1bfc5228b3b159e)) (q (ReplayFast.packedGroup 6 0x1af4380905709b24132380c4db09ba492235ed24320a21384934466fb342144428590b688c7241c3374423a0c2443c88e85152202418486b90d121e6059c5154237914a410a03cc35f046e2f745db8af700f254f45ef8b6f0f86108cb368bda88471e14a238bcd0f1a4c9c38f8989125e22243468aad0fce2f4c2ef8bd50c3650c45e8407986be08dc5ee8785288e2f342118bdb17aa2edc2318bd700f253545e840798fee0d442fb853b00f21f1ca6688a688c70d7c11b92ad17b9108e1af823717ba1e143838804846f0d7c5db823717be1f0c4d58af7084625d493f989f127e4c949b48b890e56229c5e78b1325724e1c5e9862916a5108e1af8bb7046e2f7c3e18af706a2108c5e886bd17a9108e211860f0f2e1e343c285df0b160df4bf7442386be2edc11b8bdf0f8626ac57b8bcd0e0262c45e8842307ce37ec5b78bd729b609742318075161e2f6c16093270e3e4cd43dd442386be2f342fe8bd4846f0d7c11b930b179d08de410835f0f1a08dc5c48423259d08de1af878d046e0d7c5db8361299a229c13787c705ee0a0c397850715ee1d1c37a832f23c6472c1a38b0723b2142c28a987f26620c0a583c8a708ee4b849b394db262e654c5eb48218f1a208257bc35f160e2edcc36835f160e2edc57b878d08065d8c5ef4b0795ee1e34583976307ee0fe45c34b0787ee0ff45e54afd8f822efa208c40d1795102e2058411081a2e1a205cb4d08162d4257bcaf707f60fdc5a84af786be2d4c2008bb693030df44c04af1a34606e48714aeb8a7a5274c934ae58662330a571cad313110d16119834495a71bdc49788e509c6642c3a64acf8f4e555a565cad5265d17b629e861d0bd92b1e15d86470e221bba560c6010bfa2fa255ec73d2a412ad6a7d88129227045cab5457b89621f743f196d10f3215ec4894aa582ce043c1b9813291bb136424f80f70a5e23d447988cf27b24b54b6d4849822612947d1447d8f0a1e5c2c3444188825be2059c49708821434059847d11ba212254fd61307312a5e0ec8f34951f41e48ac81df22452a1e2958d5e950b1f245e54a11ab06284253bc5390f925412535c7a30f4e2eb2528c61b127101e63d1864114a220f42e1893500f223b21b4c02906d1090e121827e94cb06346404125872e049252bc7c30f7e1f047024a3981aa2c5a2e6c4a50b9928d6081808894570e5c94e4a0f8246283a513c71f31d5148e262873b0a450da60138368944b01441508088943f44740d691a494371f3c3f54a1782f664f2502ca0528452846c22955b10161f3c94d4a0fa98206a2505c7a30f4e3742502c7d10b7226743f38489151d280eb5c86230c562fda4ffc61b0c3e2fd24fbc7a30ca927be20b8b8893bb2f544e8c40f1781272e16c865101cd27063e89384937b45948ba874b22f926b623c8a84933f07ec894499d8fa262643f348098f9e1a7494c4281adc25b8c0d440e7933e26f466a87af101226f466a89ad19da039c1408d350c22349c68b899d149d26f61f08b7a81cf2dec0738d33135a33b41f0956519a926de3d7835f2ea126ce4ff8a032c6526be88d958324dd269e1b08260933f34cc073c3e916f5039607380e5005201fc13d4281850226b46764281901e24646648cdf1a4e533401e82811a5e310c68f899f0f8e269a4d6c3d116f5269e13797c11a15267e9858d348503533469794451a1633249798d310faa63c46218cdf068e1884137832f238e1754140499dabfe062c3d7979b2fbe511c66f8cc919fe6014417898b1025263e03e83b48bc70d9c0ce83c488bb11742f1858c92df1154a36951a8d3749f434d92b292bf0a9c156838a92a71e74a2e40d781ae0ce4c73469b8d3662e2499c7250e3e3612492c4b312271124238490b85520a94175459b82d2126c2cd85ca8d871b1c36198c092071b6437084f101365c420cbc11303d6065a47bccc119ee031c61d48e386620cac6b3414b8c4617b2064c6470f561e62009ca0729864aea007c7112b8500361448013109e0324006800f0295237e28880ce915b12f42ff85ea91570a8c1c348a99e763bd244dc7cf0d3a1eac3f448978f9e53123f9c7cf10d21a8423b87e70b86168a3cdc72533151cce320837706de5fe432d471d8dce5ac4c4185b68cfb12f4a3485fd133917c6383963488f70aac14e8fe486f319f495942dba626148a15cc7f7264109c605f80c1004e54da02cc035007200ec01b90ef202e13d48744007897a52ba000c05900020de2002c7d10baa50da000c9cb000a00041f489d08003001c000847b0d1a0ae49cf873304e21efcbc3898912760b6c275c03900761bec5934001800200e401d83e9138e26b44d98ef307a617d44f789a688f700e401d847b09d61bec3ce865b126a0fa448189dd10e24bcc4de44eb971e2caa23dc0390f7e5e1c4c4893b2f460b6e1f489c68573000456386fb0f3a2cb449a893d24fe24045658abd2a3e0e845698ac10e4a3f5a003c00107d21eac4e889ad0d562494b118aad13ba26dcc5189bc800b272c00086f50572001449a8b2d07c60fa400389c684a7094c5128586800f0f9c4c9899f252626b2002c9cb05721eb43a3803b019a00d401c8037000e00143fe87cd2a3e017c54784b3221646ec82682db06fe47dc7fc9196800b0014138c3e913b9001693f97bb000a1a3c5434007a4fe0ae400080072a3e) (q (ReplayFast.packedGroup 6 0x49a28ac51521713f2e3198fc9a81e2292475c5df28b61b4ccf088ea9f8b44a40f1917a943b177c30b48eb8c764c2c9bf950d1042516c36988070bbe503ca6685c3143a539c4754a1da8b61b4c40385df281e1b8c9bf87cd0e8e00f41198d0b143a3d162f385e51e8928761788fb491d7342c50e88ea9a1745e488d81b520ad33b68a891dd072e4852599cf9903823d8a3a5cf811666342c3a588f699031f7cbe54af181925fb2341c7810d061fa24e5c6cf1c3523de64091a090fb070c889449d8d7a118c47b89ca889321f4b92849d19d90716224854a83670714578911b0366435a7dbc1d916ca2d745ac8b5b16ae1e7cc37853b0bf24e527dad81f16de0f9c5ee4241848209ea7d8d161036e438a7c5c16302da450a209c41328013e167c089bd1f0a06b47c54a4d949a67320e2caf1035a07148bc4af195e245827d7c71705e13eae8ab91410e9645425cec74b24692aee55d8b9c999f56341f28cce801b480c8ee921522a242ec077816700193ea61ce8397241d0e4e8a491390726450a7d3d06f213e0e5c8474fa1820e4c3403880769e8b01dc038834c943b28748bc47198e32462421b91ea9e873d147a14f9b820e01da7ccd04320b61d2c8284f63a1ee447c3a5911291d72d5c7b18b5d16b623ac5b048a5a4d2481c3a592768ac3481c87b856123ed076645281d920fa077c8944f0d865e5d5a49fc7470c92191cccb8f0c83b3076449f4a8f951e3e640ec81d720d13e6683f81eb22553e5e08180769f2b4f747864b6996da50145b44f8ba1ee1d2c88f4f87a342444c0d691749f0b26f47c081ad22253e0e87b81ad22c93e068d39188813f068c56b809e9ef744cc0fb90849eef3ddc7bcc1c3038e40627bbd031039a43627a5c68f16f92a6e0b38f4a842b0854b5d47b9a1ea2a6c89f41ab8962620cc1194cf2b8603240d587b92979037e36d80de9ee766dc7b04f6f8062152a7b6c35f32593d9e0ad82249e8b06c40e58f449b830f441f483e519e5104e6e08413035e40627b1cb570a562d52441c88321313d8636a86e509f5269e4d392dc9627270c5c083df1765178e5c985e316253d461658032934f269c1c24f4fabba149254dd1e7153647127a5c39700191d063a0834d1c0d3d260c195be9693011c5a4449d90fa1274b924f1389621124b9c427d847a09f2586cb0d27a1370620990d298ff0f441f48c7e9a673c4c8cc8d33233a44c42cf8dc0946b0aac51a4f45838e40aa7a1d0350376457279bcba107a62eca79acb651e4f0f8c5a74d319e4234c41f483e31741182604c860884870a741214f1b85be0b9c3774f0b8132045c0d44ef3ae8202f2708c6d929d5381e36998ba9c0b381c702901503a6437a703c1c70386072c80d4e0583a2073481a4c438842088a07ccc4301f1373e3fe817d2c29365e25684909b0b1c5c2804d6782165b82636d6f70445317e1c48c5f07fa31b2251c7b72bf50ba6a2985551bdd0b8617482e0893b128c24e92369a6b05f4b7b4d339a664372516ca2d06e60dc48764d33a3160dd48bf4d31914e395471e88eb1cbd28b68d9837721f901160258049008a4232079c0f3145933b6929849724812d260258b4881f333b4864816721b503ce07c80f2945b03cc07e80f5206522f629084ad1179027e04f8524945728b451549438c96250a697c0fb008e0594b999722967703fc04b8b3b2b5d347e0238d1e986f0cbc61b48bd8e7e1494265c5210996123a43ec0fb045e21f443f8839145e22f255dc0f9157528ae78d8a2b20ee07dc8904b9d973a2aea693c1d703c2078c8b54c4382d6310a5cec0fd1739347e024804520cd345e028829d0111342e8c4909d03be450267fc0f701d642ea604c0fb181133b60b6816b02c644b251ac04d146933060748cc1009a02224add1652086256c8fb4cdf80a202224e5d0af218e272c8454a2d945628b40f281e120c50ebe1cb83ae99ab3354936849d24a93356253849924c1332615182a9070903ce66480f301f640fa664d03101ee4612661cad72549330664f8cc101ee03c48054cc1a06603ac8414c9f81e603ec076900c8c1717a43054c81a176077c8a84c4382e205948664c3b809a03fc0444c0981da42ea55dd5a12b3a42623aac2a305520e2a3a9cabb13f11aee3aa86bb0ea52fa6198832f198d1b5e36b86e90a011c6621c84352319197632e8718973b03bc8414b8d80a612ac0444b87822607bcb354b7b84864acc95e4b49808a41b25a2cfaf2df92d06087814e96775d8c0714b33a2ae077c8634b3183ce077c8674a0186620cbc5004b2f80962e32596c70927492cae38883d78f564a7a0c9c969036e21840c9886d07ae0662593ce6107ee3842592c4d92bcd14fe28696cf2c1a14fa14cc20f25860bba14bc299164a0a5c14491cc964b0a648e0828d23d10a661458299052a472258fd1cf051247aa1ccc20f07312c661b98377235d2c5e45b84b5297d2c4ea788032956f1f0455b4b0d838e404a2dec7d70b79139605584e495c714ac5714b07930a063c9aa814a952f56345d083cf16d528b6892915b03be41ea515ca2b03e2076c0f6906494573c6c0ec81d720d5003617e800c927f075c0ee9072920f145451648a5914a2a5c79348a5a0ee44840fc915e90430844ab947bb8932142c5164701a27e44f481190cb0ac213840e78be28ae31e642b898188d7b) (ReplayFast.packedGroup 6 0x41c1229743069a016414282ab055203e45a488f719aa06a2380c0a906d2042c27c842309e21554aa594cd001a5a4445e8d97020e1d1c1a68cc91e6a08fc380466f83523e1a085c00d08461d1c05481072b76042a2aad473061a5d720f3c1e703c641d2085c1070215108e98580a90f9a2ceca2d86dd048a00343fe84230cde1d2c054800d0f9a4c2ca668d971676155411f8b568cdf0264640455581520034a2d86dd2616108c04c866f0aaa1c061f48c928cdf1f343fe87a92f951556054930b299a365c3e68b3b047d108e98580a90f9a2cec12281d9299a365c9bf800d08462d845ad8b57169a11e4197909723f614448fc4423a61602a43e68b3b048a53346cb937f001a07642118c4d065e10967c19188884719bc7c3438d934217ec3008c9c86d318ec122c0a9020a061c0068234847f19bccd199a082171f349bf945b1e8a1b8c3c283c9259d003600683692bda02a4a6687470f9a5434985945b0842365cb3d86d3043a042c0839743069a577caae82a905564a9cae182851f421eb4000838f2fda59ec26880f9070a2d2466a81a9145a34cc43e8f36835319bcbeb80fb01e24222085c0a926160034af6967b043a543421080a90132516c36e87cd0ffa06a409187e30e31003631985df01520914082818706d21344af694cd0b861d1c3e6950d2616516c33684210416365cbf884b1001a3d141a68d1705520aac3d7828519aa0e34698866f084a15ec83081b920f90036a668369015254342ef930b28b65fc46cb820b084219b43e6824503aa1ff4006810a824b15ec74b85fb1d4d00360c38105096228943ef87e5001a19bc2aa96b5050a0a9c35989252fda00ac4a1970f06d60b3411f857b024a43dc07e8422824b06e48949167024a458a2aacaa107a62ba2085d50d299a4c2c6cb820b0cda177c0548245114a3d8c085857b0cde15522bdcbf317fe17e45fb455599aa42ec92a915124d6480c077890688a303c407e909c884b19bc0788423006e2d24211852f11ea3e2c41c436981525bd421283690bbe02a43fe8c43043a0264add807f020e1f3449f86170f5260aa006cced0019109631d83698c66516ca86820b0dba108433680a9048a04142ef95ed299a1ff4b3f80bd2aee503c0158029004e2a3416682830a96109415595c1054e0da41b5823e824b043c092423f847e481a212d4cd015204142ef967f048a2a34336940f2616365c2e188a519920e364d792692186454c93a925d19aa03c44834245abda0844411967a847f47848bc90c322a60e348de410b9ec622940dc89bc81e744dc8d281f92111034607a80f7240502a63fe87cd28b61b8c36e85df01521ebc07992cf14b20d7c1e4812301a20714b0140d18f9a02a43d7945b0dba1ff406880f3259e1b8c1af83c902464ff452c83b10fca1b4c2ef8245047e3dbca8740f3815203441d887e50312516c3d7836b0dba1b8c9bf930b2a1a1f343fe874703aa108407986712c0612c408583470dba33047c08f632a5a26f42aa81231ace06a2085cb8504ba15ea079c7fd0f9a516c36986dd0bbe02a40688245084a1f941eb874726fe08fc1a381d52a1a4c2c1d8836b01e63e047cc8f63166605aca9689bd0aaa042c546822f004621ec13084632b8d1096a2d86d30bbe02a4068874726fe08fc1a387e50f5e20147e542458fca12c4a6798830702570a11fd45b01521ebc06883b10da620142ef86e30e8e0bc43a081090489034698585df28b61b4c05487af100a0e1496e823f06c61d1c3e687e9299a12d415386b90cc6580c3708d970f2e1144a868a5d26fe109412e834706d61b746e792f10e02179c3dc80890066034408547b98e8e0d1c5008f771f691c060ea8747068e082c1198633151a503c5008d0b0f710ba637a86f717dd02a617485df0e8e516c05496030dc61b4c9bf87cd068e2e14151834d143a5ab22aac21728c50ba63e68555259e1554054945b05d21b8c36982f10ce2543410b8b0d152d1556174945b0dc61b4c17880a9254e4c2c338937f2a1a1084589946316190ba655980a928b61b8c36982f1254e177c98596030e02114c338937f0b860ba42aa81a51f6d0ba6380945b0dba1f343fe821d071e5fb43d58a0f05d12ace054945b0dc61b4c17892a72a1a177cb0187010ce24dfc2108b130aab3ddc2aa8c36943b198ca1f47018f9a1ff40be815b005e048408f8af08ce318ccaf54555a042071c0e18b31201102a605485df28b61b4caa586168357071c0e1901e8153543405481ab093a18ec0c397ce893b082c31d41aba8b61b4c24e87df100a06aa174c12301925efcc1541ab943a516c369880703561b8c17882e8893b516c369954b0356516c37186d305e23e045998b1285d3381458941ab8bbe06ac31987cd0152516c36e87fd0fbe048c985866d2a1a085436994cd1b2e4dfc3ef87e52e92061c1058747046a2acc9a799b9304661ac338823d093a15544e182e928a63e9c38081f92401155635e866f138639ea24ecc370aaa32141f18c5483574c2c7cc80a92e92061ca86820b0bbe516c37186d326fe1f343fe82350c6601fc17881ab07ae099424e48eb82e24402054c5df11d61ea405482458c2e18ea054d45b0dc253349858d9711d61e0c2ef87ab310611443d487df0f0a1b8ca86937f0e8e061c41080a91f9604241a6807105460a741228033338e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf761ee83e907a2395471e8e6f1cbe003457395ed1ac52b9ea6688a71bce09bccc6897b92824d54573992687af1a341eb45a78f561f9a1cdc53908f21f144be897b27724ef4c138871331a0e6c34694770b4d0f767f88e531cae0f747734e539ca60f4472a4e539fea0f747294fb78d3a3edca5c4ff58dea0f74726935b1c693fc67f8997c9fe70f447394ff187d24f1c1e88e3d1cbe1cac29e84bf1fae3fb6a578feb930a4d540df85f284bb097492d4fe7a62e2564bf34b8bb1164c4c3dc470f8e1e2e2a7f2c73b2fc53f8eca1964926713f86951879a9fbf09bc4c14fdb897e4c24c93445f8a86117a7ecc5f5320d0c9e00b8691083a65345c9832715a92e2e23587b717153f56078928b2b3d3f464c38985294e2a2a7e6c4070c3617fc9444fcba9b61604a8c4fc981ba63e27e2c5392bb13edea5b8b2a9f6b0b14c6e49658f920d644b24fb1a84a46227d5c5ff000d3e9e13b960a943f287c8bd4fa18fca0db27cbc10705c6675a636cc6d04413e2e01896fa9f0f429490691ef228e474454dc0ef15351b8636c86e10eb53e163c687e89f071e0c3c587e880ab01549cc4ded8f3a4a32337c66f23e1076e6f681db23213e067a5915b03f644827bdc28b052a472a64fcc9f01d642227b7d91f26e93d1637382db17191abe2c78f6e8d5b1abc35680888997132c7a2977a89971cd4292977b0d42132a6f6c1db1bd93dbe852916b03d6451a512c4b314493d760b4816f02ea43320edc1db1a4e449c0f491249ea31f84b904f4b83de07d4897442f887210bc8f841db83b6075c8a34b45832e54e4b62408d811a2d127a2c4af0a413d0e08793cc83c307847bd918e9e271a9c3e78483297d042e27e810a9d9305247d54deda2be07b489a4cc9897e37b2205c40b19922e22715c7c10f862efa6e0cdc11c5539a637a86f9170138ae06294f319753706062840f1b81373ec7d8ce29b83106463e4d7b8f3e1e743d08db6853f3a5c6b88eb91bfa016c7644241853e09026b3c6db064134d638f93509a6712f42ff99449a631c7cc6385f299db5e645d34cc9880e10145b344d7a96a135a4ffc3b313fd33066e08fb499031e0c3c587e6989b2a9c3f34c43857a00ca5cec7ad08bd2d361289978968312fc48dc91b31d12cee3859372966745ac88181b5208d0276b5b80bf013a1492598d11d20b207048d24365a2f641640da911c835f06bc8709037036a457a0d7c36521aa06bc80e4365838206b48164127824e0d947a883ca83cb497c93c867523c507860f281e103be428a0f2d14503ca41c2500c7091401164694185910d8e261440b4af1809a014c29045658a76159255dd25d2c4a4782559c33d067e0222550c34106860222516c3fd080e312a2b3c7c30acd2876201881326d235ea507c4031bbd2806b01876093ff0ec404449bd87fa101c6b0483faaee415a15ac2b5107d26e620383f917bd0c3e9a5830e935f01347cb431986324daa186c6f527390bfe18683170ddd0beea1382fb05fe424a4d0c1fb03fa41d24cdd105209206d48b64237846e43da0f8c943133607b40f89074933741f40fb91289287429c8a481eb22d91d16049890288b31a5c22c41e78d121d12079c0f303ce38aa481c0fb13711c0624c8700842b538c10a46838f121a0a2b6c56d1e2523de39a965c88bb150c22e48df81e2237a475c61f133522f60b1960480b3041402c487d82c62d02402c6e912051ee639a947e8e431e2c39047658fa2553a007c6b3001d09f614d827c8e971c8cc12474183aa5ea2223c647088d1c0607b87648d3f47c48b281f52411007684a801d20d2078483f466f973a48aa2c7c4050b1d181e1fd8f5c8447088cbe2811d006515ee29085af044915de37185248aab1f0c5cf4523a23a148c90e41978126065a291c375237d145693595e5241113e627c88a4824b15ec09286070c023a52218d233243a10c490444f99ec6073c7cc44e1a23a073c82c4337866e499c82a84db248d128e25189ff17ee189460844a39836309430c8c0088474c9c99a8a1286d31b9c34f931286c3192c32486e50dba39a21a6d6f5317a5ada19bc33720961364827433789ba138491f431f8da61b6c18f42db84b2128a14bc32f06623312141c339066e0222122d6771f110856ae5828306c20e1a085c5230215003e12c800e8353589c3a841219e96039a085c4c52bd60b6c28240f981f2458489b81ef234903e67e281d703ba4552054d9af1e850166b3395fc808b1454927400da8b6003436e87cd0ffa177c544400da6160034a7380a9001a06a407c87cd28b61b746e787e30f521ebc0be815b0ffa586c10a802d004e047c09080c900b200bc2bb810b2cf61d1ca668d9708420a0c0228245020e563c1a6959b050a02f426882971e420fb214bccd51f6219bc0e188ea848b003408580a92cf653346cb817d035203e40ad802d050601140ea87cd28b61b746e787e30ffa586c02c802f0aee08547b18abb1f023e1414b803702d611220d4c63300b1042eaf694e681f351cca738d35316d016608580a900b2041c07c800c80b30164085c00d02fa1ff43e6945b02b61b740178121023e584c06487ad2fda5fc207cc17d2cce056a02cc00d02fa1ff43e6945b02b61b4c36e88072c36584c3d68fc8801b1c043a380a908460da408584f909e21554a66800d2d2222f46cb84d10bea) (ReplayFast.packedGroup 6 0xfc38747318ace3822387c3e11b89168e15884bf0fee168c3b98777129e63a22d1c4bf0fee4e5cc4e891f0ee24cb201fc3e900aa4f1c069853d0f82298451c85fb0bfe1cc46b68d711ad212fc01f85a3130a4a122d1cd470fee4d542f9818b2bfe3544551870e807f35a45228a491ada1d1c2a9803f1b0e646c2d184031aa1168e3e098e3155226244c391d527724ef428b851b10e216a42d180f109520a34bc194588e634f1c20387f70a7a1f0458e84bf1fd6638a01fc731007e64841a08aa1167a394a58ecdb132fe261c4c288b31bea46d4551826f1d5a59447554a6180aa0fa42a993c71472298456984bf11c6335a569c3e51a1d29862a993c7112e17fc2fd87c10a7a1fdc51d8dd51b162cfc7668e8f32fe1c5c4c282531dea2a8c70e4a3b897e238a51cc05507d2154cccd889787c236c212ac3ff0e5253fa02ac0d307d23bc47538ed5163a4f1c3958a610f5e0d7c51d8017058a1a4420e97b91be6067c6958ad304aa1cdcca68e0f097222d44c48a3900aa3baa12ac7af1de21f0458e8eed250a26244c393b9125e4ef4444868d04aa3ba4cac8eeb0e7a1f3c44b853714b12b4e6958ef11d0e02fc0568e0f0806412251dca611de23b543e093c71d4e35fccbf89891476383c02d8eeb13ca3bc46bf84070e5619ec776832f15062ae46bf8eed065e24bc97c8d2b068e0ac49db86f91f7624c4284987e95732484904820b2aba4aa48d295bf03864472541cdf3068e47c251dcef10f8235fccbf8989125e3a9c74383e5147634ac15f89210e165fecae58e0f00b622847754a6187c2372a51dce5b1dd914063848500947311e48ea93b90a3651f4cc646898a96572c2268688937b0f846ec42538f5a177c307929108d6094a471c53d1fda6312387cd830e1e35c235fcdc507d6348a191c73d06451a4e73b80ad1a11034e003930b00270f44069869301a60f44b22801307ca33a2349d645019f0f9467a401381a6001c1e89645254e004c35f8ab9000e034c1e89645254e004c35f8743013a037417b850703aa238c3498e4719e2397429c80ad0c3629446af900f123e03c447280cf14c25c6a349d2a700261afc06e87430d26238e7148e2d0e3e389425c85248d7f01ac47186931ac2391c4de8e5d0e5a1ee2349c71f07ca1afa009d2a70c225d6498286d3013a1a4c3e088e3002635846788fcd1cb9004e38f8fab0025238e1a38e2919ca238c30d92088d7f1f0467586bf19cd23de3e0861b1a691a8e38f87b88d274c1436c938680d71c1cc778f1705562bc403541c9953a2a9a035cf17281658d454e8aa7147201ac47b40138e8e2fa41a39207208606f40e4916523120824bbc400781a619b41e880d3000e004cb368e708027001c56983d101a61a8c0098e351c8214ec2fd85671bb9004e95386930f52004c3958e24802714f430d87c11c76388c456891d105e4ef44c587f3114e004c3cd46a3acda3972003cad307a2001c0694693897e12f471140138806376a003d2a7000e38fc7188e571c9614ac3028e610c324ea448f88e523aa28ec54186a308a61a4c73340078026001a349c479333a4bba009c71f254e1ea471984bf0c3e38947208e270bf60fc49a8891f0f7a1a4c0098e4e9c4b33bca5785fb1c4938ce726871f254e4a144c488e51c66201c38a8e431c5239246754e3391ca17d47218e29097614ac3498a831cb1001e38f92a71c6638d47118605000e38da72ace991d8a3aec68d8e810a7a2a1a724c6052671135e22a84d715052b4ea6a80d28d2714ac56946378bea5d4a069c0d326160fa41e880d31ce61a4c31b46bf8c364d42349c6931caa4f7c35f8ab91cdd1afe72497f51c5e1c7c7fa4693afea38bc72a8e5f0a7a186c456882f1316379cbdd86571cdd18de1f483d11ce6034c6b18ff70c6e105c737463787a2034c1f48e550c6e3ff445384d1080e392439687c10a0e0754197918313124be44978e5f0bf62b24a5786cf0d7e0c1cbf3987f0d263f527fec4071c9214e439687c10e7644440618e5f0bf6186c40c8989130a4be49aa85eb0d9e105c183832f1cdd3fde6b18e73080e395431b8e490e5a38bc7face5f0f731f0430d94308c6f39543e08e5f0a7a186c31b88a732fe26149aa88ad1c5e4d0c3078e6511a21ee473746379cbe186c29e87c10e76101ccbf8987130a4ef49aa88ad1c5e183c888947f08ee168c2e186370422082491781bf22d53c4e3a187cf30ae3c4a7f9c25707150f763d783dc9e271d0c789827716793fc682b81cd22353c368249231039e4412596d5eb0a0a4c4ca3f46a99e1a35fa020c52100820872241c73b09061a9c342427784ee1aa4bf147b98f724c4c5964f0d9de23ba477688d11dd532de15b83f91e19195e32b8ab981ba5de45788a9d0996502c559465795e22a742ef85592c9a2a9c32b44178e6a29c43848af1153a58744a543dd93fe1faa0bdc17b2c290f662038cb681a70f745c783dd082e0fa47f980d307a2395455c8e3d0a7a379c2b385ff0bf638bc7f88e4881a73b547538e5f07fa638c4c493b907b234ac385833b0eba4abc0694ff18bbe1cdc384992129222ca419e8b3c882f0f741f483d11ce638f46b18e5f1caa14f43e08de700b6105c453989d0d421f3c4f28f65281d394e2f0949081a71a344388eea80ab228413b86451586179c5468ab301a60152573c4072465)) (q (ReplayFast.packedGroup 6 0x5c069964500d6094c03594d50ffe08541118041013a113412a409d868e1c64223955b2ea62c3459885f503160cf4197832b013a34a2129d6450ffe0854a6a8223008234f41a3844704a61136104819d04162e4c578977915ae15dc9d74253a9aa010412984478e32556c7bb44139a5a0fac6e642558ffe0854020825529aa59ca12ac22300d60d1c11b8365067a0cbc19595630c36348204ed8cb06563482020c09d0e760102129d673046d085610a82548447094c111433d867a186c2094417acd23812209ccc507be350a19eccc707be3512020d5772d6e5ed4020863c84ab1c4c3098a5f302e4c4cb5b85208443623c5c98ad6842b1cec389861322224b5cb5b95d6802f072498580168393034c00b803f042a2bc439a835f0f5e195c20b8617039108560698017007e0fa410a8223068e514c2098221067a11342038254867b034c00b803f07d20854111841304420fd458e82559266295c12a833d1c3a3b8c69d8efb0c363f7a19ed32513124be49dc83e519c60cf469b42559c1e3bac6958a1d25ee0952110c2150446514c1a3873b0f9e0884223844d9aee35446bf861b080647ba223c40723de113430d8e091dc6348c22397ba844319243e78a59042a088ca2983470f5e1ffc11084871aee35fc6c58d331ad1121e1fa873b090e1132110c7cf0e7619241104487890e38747718d3b1d1e1f247e644878e5a121ca77898910263f5c70444879a463eac680444d8e5a3b547768d2b0f824c94223d4ef1311104e0698017007e0fa410a855284434444a3f96b70422085c24392a90826046c2a542159be62d0c4908221083a082c10b86a9088e24cc52b8921031637cc1fa9325130a4d5410a8d770c3614f4c6488ad0bf635a49548d70842b24cc52b8df307ea4c944c688c713124ee410a892103162d0c226861b3196072c0e99087230240dc17e9187087a0b8c1d49662889b38247718edf2f0a3b62223ce211dfe3be477e8d8f2faa1bcc7f3978486931cd4b5b94130139094e06e85c1270e4fd44a886e0839318ec31a82330bca2a340e489ff0ec61b843f487550a3e5b5401795fc8447107406e92d104461702110cdf3083a19241104223a4f60a7471c8c6c84431cec3e798571be624849b1819d033e085c110868b2f3e094a110c2bf2b965de4b4c403f87d2005c06989bd069200fc3878223083a4b442e097f50442090c7478e1d1df63bb41e285ff08061c944a74223807e507c1f08d951baa100c32b84171b76369c3dc8dca807f1fd439d8223007e3b8c6ea8e1d1b161f04776853d0c3665fc4c388b30b0a46d477a82672fc90d26069801707d226f438f834928520f846e28dd31b2a5eec201898925f24ee419e8d47083a48cc30d8dca867b0cbc181c26f06060cf49b34349937a1c7c324873b0f9e00fc1f08dc51b2a351cbdd8403065e2624a778cd92e624d8c7458da70e961b3c6778dca867b030c23b8520853f17940d3403f8e761f3cc2b803e84a7121c0194223ac6a2284350870b2ef262543b14221883a4b442e0833d1222519202ac3e11b9100fe348841d01ba170478982790442067c11184871985005e069803d01a60fa401f80172fbe26f200bc03f01a65f7c1f48055278e034c01f8253002e54cc35f4017883a0b1429e80170bfe225c25f83c7064e062c6f785f3254622d200bc7c10a7a107416280170fee225cc93891d2a660f1ca328327033e0d441a4829f1e76159c6ca43498e0a111c2679388853f159c70b425387d21c3c1f48055278e034c01f841d058a14f414f8253078e062c6648db107be343a129c5ff278e0d2422687170bf61f0429e87f7093a375459f8e1d1d9a22d41a982531152261a24ec72b1475113639584bf11c63a3a1a4c1251b3a3ac4c6289870e2e2ba46d887c10a7a1fdc1298df50b0a3aaa14fc05507d24f1c069803f328e1f0429e841d1b623ac438f98c5319252bc0c584bd2f7239ec1a88df51fa2100c74b860f246100fe1f4805501a600fc14f8ee71d6614f430c844d0692649c4568a791d22525476843499d66186429e891d277a247c9dc8d8f1d661ebc71087c906921fcc77e444d853e3acc2268a790bfe3b44748849d0aa70f9469f449d9be6248410592a8889b3bfc6c7872f1dce1fdcc93891f12764ee44978777065e3a442268d3f068e1be41588fbb1fb5113677380191be62d0c490820b1df2067437999591dfa4aa43e78ed1148629643d182472b96152c22698d70ca90a7e40b85530bf617fc14f8eb9292a3a0a14fc5ff0bf6127414f8d68893b4f1c24e8ad3097e1f0429e8aa2853f1c24b1a9495053d12762fa8df3093a24822a9c8170aa64f1c51c8ea11aee101c2f78d230b461c0c37f87311d063b6429d96231d7117be25f892103161cc42f78773105e262ccbf4817a78e205c2ff891b1d4235dc7718e83097e101c1978e090f86291469183470df22982522cee31aee0cbc2038ab91505246e29e87c1148a246c5548b1d87ca332a554c53d0f82291425f8aa39fd665fa530cfbb250d246e25f8df312420fd40c5891a948b36746b68eb1080e0cbc1f28a831572343a40bc553278e28e47508d771dc6101c1978817131226144979355271a0fc4bc48e831d72062c3078921312528e62a9999b0aa62b4c6f9892107ea253e0c5895c807f0fa401f89bc8eef396c77f403f87d2) (q (ReplayFast.packedGroup 6 0x191c32687950f264af4ac7878103121e242f282708f27091431e81890b891e3e0b28f5a86c30d84a0784a31ff50e366058c2708aa2fb2138c9af019a3e3c7f790031e5a3c5424f84db2ed9092600c84a3200509167de84391f1d077e61483d317ad038615383868033033422986dd0dca1b540ef8245049217542ef85e71e925a1c09d802704e218cc281945b100e0d8400c940f039203847878ffb1fd23d547b888eb1e52127c26d81ef1fa909c612282490bbe3d240ef8a5e849318f4127878f0491093e3c087890fd61f9c3c98f7d04e216da124c63d0f021e243f586dd28b6093a122c1df019a114c37287930daa192432587f1048a140c46b82490baa398c4038361281e290cba48f0f1e7a3fec7f48fdd25963ca407b893e849318d4122c1df048a18cc4c742458f26033422987f10f121b543c082450fce1fac1c682492a5200fa1c6c0cd08a6077c37286d5162109c64478b20849f1f9c0e48249830a1b7436a8a45259109164c781df819a114c3728a610bbe179c0ef813b004e0924543824914c2177c0ef8f490c92192c2ea8e631ee60914b4386dd0dca5bd41388529043a0764b4e838d008a3d4c64542498f021e2453085df03be3d24b4386490c96175473186dd0c6620741b080190492511c0e495af03b22a6c6458c891926628c6464249849e09c20efc1df0c761b940ef86490c9629842ea8e630bca179c2ef80cd08a61e2436e86d50f020414a2d88071ec23bcc0e4967f2dea503c0138f9b1e523fa479e8ffb1fba5f44124893f893e241c7aa41df8c92192c53085d51cc617942f387890dba1b543c08633103a0d8400c8a791f6624fca2381c9282256bc54d8f9b0ec23e5404e8c911f123cac0ef8f56927f29842ea8a790f121b7440e801906c256eca9f97b500fe58bcb4e893f0392633c8014a7994c218cc53c4a9b9f8623ac7954a87820a3bca530c7890dba1e4c3c0945b0fce1fac156863d020a06145308acd0b6e07249644a799e623c0c7af4a61a54e5a740604a5fad363332522d7cf0ec266ea521d40f1ee23c3c0da8f3c94770b8cb2c48bd804201bc09d4759986e31121ced56f11790e563ab875887270e4c1ca839c8e0b1c1493e45278a4e1d8a2c5c5bf0b1528e67bd8b1e944f06d4868465d9c0e0bac70892fb04c513ce279865c931f3c0478281cd1e65235ea068f9e9153474c7d49148904700fc0d248179046205c87148978aba235a180c5bf060116f624485bc807f00fc454898f030a225c57a8764912f00fc454898f030a175411985bb041e081c57a8897155916ee3e885b90d7e16ec029899d1349287657d83ca808727041d089a9095e010a2f1c5e3033e00ca4c7c63d0baa00fa4a8c28d165d253e39b8ab30ec122a6454891b007d24ce01b803b2215246e3e885d52a4d0e761ce91ce92232444c729160922306c40e3902e915b0b149e048a9807e22a4456804f0baa25ac3f782ab095e238e59e88e0916b1e1455f48ad8f7200fa454c03f0e321f442ea87b90fd6081c10788978f0a0f1402a47319fe2074c0e8901e85f30afc17c46ff8e62082c0cf8b9307861e3437f47318b72014c39840418c6201044964823838606dc8b041ab835640e40e690e2902f06c486b430188d61edc2c642fb85f647c48e5830121391ee62ea94228a7f47f484e91f70a7e45923bec6db23511dde39a97790ec11d561ba91ea8943454c8f0921b240e2a6c861413f8936128491e406b80d6185409f4731ac7a1c3a389c107067a5ff209fc80b027e01f4b8e470f8b761afc3cb8b048e07136c40146ff8b72014c581434d8a0a5fc41a691108d7f1df43c185ba8d771444acf46a99aa218046a5469382a60ed2022c0450a1614448594683aa464bc418e4657aed63d3a32ac5110a16425a2f7c51121611726ae592f12639168e252852f27a63dfa2c2c4030f864fb4558457793864faa2a9cb1921ce0dc487c446fad3a11ba1ecc3fd07b10af615e8afe80ab0f8402a454b8a8263ccc3d44d7894a1722111c3d1199d00fe111803e88df0afc38a8e071c221bba19ec10708de580212ac07f131d088e01e80d280832144b7e403f808200fa02ac3d107d2366a020d2a729aa0104b2292ad00aa59b41114055808259141f094d5254e4ab43fd87a92cda552cba98a270daa284402a8255067a135c6d28db91b26100c3dc44d7aafe370a267c3290d75121e06984211045119eb398d0a889b1eac3588466888f1ac42348b2a84a714f469842238826111c12997c90445111e6d983eb1a210cf630f84bf0e5617d4a57833d1fc60f7c6d0433d99a2344c096911c84ab095419e83eb1b5d0cf638f8331067a111c6cf844d1cf1111e47b83eb1b550cf67498fab1ce909566868cf71a0a23dc68340558c22184c12a80550bea184c308833d088e3f8c1ef8da2888f1cac6948cfd1a3a12ec5719284867b0cf4223848707d63722243c3311fc63a146d1844db34e04b49f790f6888f3b0475a8e7d26724c0c942433d9a52334c67e80e71a2a347429587a7025a135a12acdad1a123a943498e95025a0cc487b97f3203d094e72a8ece844755f472a99110446094c30c8a8707c236a2129c3eb1b8d088e5058cdb1a4a340c073812d0a56135a10ac80b027e556c341802f005a097c508409d813a187c30d8e9e813b3a943128ed280d702fcc9580c08083) (ReplayFast.packedGroup 6 0x71631e85d51b2e179c2f2836d15422acc9588d87171e177c000877f100210b40ea80170c2e128c227939f038a1f748d281e524f2478c90e8cd524d603ec0b889cd051a5c9210ec4790c8d07160e287af138507167cd89af00ee34143f4960304aa087452c819d0389113e3ef8a35077e0f040ce8c97089e006251ac7d9146a341410e436d8c7a179c2ef880115c2363c3b185d50fca2e3c55c88eb06d92ae600b84a306d923ae64a88eb1571363e2ac99509b0f18f42f385e51002360c5508cc09b071d8c3f2871891d73254475861b0c46322a6bec3fb0802377a6b8c1430b09354e6a983f71ac9283e1fe8a0e856b0d5415a4d698ee638326a5c62312723516417898b32b5350e3e88aff14b134fe5f48d7c99d70f946754d3b8a7a6272326c7a708060d4c29d864d28612b961978ae49a6f54a41114d3586a653f212fd34f2f1e097a699cbcd12722f425ecc62317b12b4e1fe819115a534c65b883df174534ae1ef8b4e9a530f7c5d54d27af36348a54cd79b0e2a0afcac297fb153201fc151995e9a474ab452795649a430f4c5e94b9b97360f4c5c44d1387ce2d2a688c7cd259d343e350875c957323ac55c44499836303c5e58c0116ce1124617493f8e3e38ac408893f264d010e1d09421055a010a686cbf331462fd2685c62315c7187c6494ad3885245b21caccbd15c62b4a00cc01907290cf600c833c8e270064389417b803205ea5a6c0191699342600c8f1a9677006459d42ff80320bfa682c0192c290b8600c82e0959700645654571803215c214cc01905312a7e00c8a9e94230064508480580322012177c01905dd0c1600c83049a030064b8f4a75803229d267ec01932990b7600c82dc8e4300643904531803214c2514c01914512a2600c8a8899ef0064cbc4cf1803264f2677c019325d028e00c80a299d300649b14ce780324e22052c0190149339600c960e99b70064bcb4575803215d266cc0192ec9296600c8a588137006404d4cd780325b02091c0190245334e00c96de870300641c0413d803204f2668c0192dad16ce00c85b2999f00649604ccd8032584a665c0192c21332600c9618998f0064ab64cc5803257a264fc0192c01325e00c95c08237006408d4c8980323fe263fc01925b11bbe00c86ee8f3300643cc4c7b88121e6a622c6f52c8d307e3e883dc95e3063cbd94a1780321ffc3d69421142e2702101cc4512ea49fc60f8b5d18f6080cbfa8af098f7204c5e04c1f881253449b4897717ee307ca888c10988b0f9c6fd8b79183a0f8c5a18baa8f434a343d0879d174e301c1f38b4316e930dec698c32973b187ccb393a8972f628c5df444988924c3c4384159831e0562181d3b925f20c0a59fcb4315d52cbe4179548943b1ebc1af8a1c8297063c0a54b2186be387cbcd8a4e963f063c1864b1d8e3e1c9477d4a95831e3172419c6f50e3e20cc54a818f18c52a5637a871f10661f0c54a818f192d2256203889493df0f4c5e8440f881e27ba58cd84b0a652c5e2018bc896232d843118c1e948b29345228b66961b30d46118c1917fe2f24581c53d0acd1b6e36d86e30eb52bf6c0d8472934b26945714afb9dde187477240bfaf6a02fa578cbf717821cac5584a45948a2d6c30d8b5c8bc72e4c2f14159af66539410040bfadea02fc06081d9004e01f40ac4aeb87d2601a571cee70c3a3bc2569cc7b1de12afe652861b19552ae674d86291919027ebc7809e95532984b524aa38dc62aac1e34a9b845244da54bc3d3114d0c36311830c950f527cbd94a65831e299253cc3d317b52676654899d1da529de3d687fd0f9a547c02f8a6180320604a448f5094bf00643ff8a59271d29365228c1b0c3a3092522c6230c523042187d3610405040e00c8103061d290e2009294940b247c4979828934b188cc7b499d845218a4973498f87fa2eda3c7c79d07a61e3a4b7d3272c522bf249fc3fd31c22f4a46ec62b2871235e5ac8b6516ce2d443cf99632cb51b960ed86e51f02349c892438380321f6c1c1488fa66e60a20f4c1e91f01207e303879587fa2d4a3c9d32526d21f0c5e2441188222f7a3c7cbb72cb62f723c4c3e930150b9e17397f28f03324c6528c5318d6016c65a4769b20a2f423b3c3d3179d010e021942084a7186c12947419e8a5c2a399c3ff29fd1b960ee8f4a8c9302ac64f408d81d602322a1c5431739176604286488447088c54b43af82ce0eba1b0c72306c109c62ec82708adb1e0c2b6445d8f5a117213bc73d04ed1b762fe938b27361d9c25e8773315e17aa36ac5930e811afe35f8a048d8b1e94399456b8f9215aa361c173103d096e041825a8c9b1b14361464b8f062692324c087162d191e30c8aea875f0a2c1d7451f839e2372224c62714ed0d861fc92fe84e31afc4ce424f8f4625ba124c5cf281d033663f8b6500c70f4c5a9401980c6033400c406384e200660318f7d00a6013c00c8b97137d018e0318249019b1754066424984e2018e3c087890fd6018c3c487810fce093c36e945b0dca018c590888f0a3e0922066c6d5100e03342298f6100321b742ef945b06c109c63198062848b061457a406580de0192031c0631f1e10dc7e340638c7a1f94066845304e259f43c08189048a006401d87890c92193432585d50bbe179473189af0ed25184a178f931f1e018cadf8a4d0f1e1122138c63d048a)))) (q (q (ReplayFast.packedGroup 6 0x22c31e80e30b7620cc0bc8aa681c7022c35584c718d25ef402d863d0e6e648419f85f50d6a1adc34689e50e124a9c268877f01c6005cbe792c902fe269c2bb40e389462c3407189e3167a1122071c49102062cf44dd80e3137d040e081905924be49ac38090c480b7022c35584c70bea1ad44f28709254e1dfc2e185d50bce1f643198a89263e2e2c4ce805b129e0794586405ba54e19ec04586ab0d1a279423d805b035e0c644df89cf136a278c3bc8b1480b72f2461a8c1917fe016c616431993b626fc4e789c9137626d43ce86e48433086482f855d24ad0a7e6078c030f423012045c3190ec61b840458501020e1c2427d875b0e6e0d0c24a95c3053e11c41a08a8d1e3e1fba238d781120a177c238802b2e1d12560838a3a853f1d8c370808b0a02041c1a187af053e59043ee8634872b621c4c6429f8fce0a7c3f443438ec61b8404585010e1213ec03980250686570ca478470868701bc03880731f2d0c663b186e10116140438484fb0c7e179c2ef85e5063201c401297ed1f2e01d218cc763011618fc2f385e515421b84280870909f6177c0838a8d0546570c238802b1731022e18c87ef0116061431e408b86321fbc3b1808b155a1ebc2e241e5937e278c4dd80e3b1462712045c763063224fc1a187ef0c1e1c243ad87370dc2252ccbb89e5254e1d1c31e92c9002e0794550808b0fde4c4c24996a909fe00bc171813b01c64ff42e240e3b066109c7b3408b892a128c23d87ef25920b3415484d1096e13d4389839501c608440458781137248a4aa390468f0337cca0c83c48e273c1c3898df30b891c4e2518ae732f90e560ea87ef0b8a24840f48427208e4894a5890a483cb014402981e4863317942f385d50b86183c2fa87090eb61cdc3b1894b32ee27949538319020e345c1ca89af039223ac3898aa12ede2a8c6604713961627e45248ae90e262cd21cac6330baa365c0ed88bd03ca07244759411143d0c66319894b13ca17546cb860f32ee4a9c18c81db00a222f44ce81e5939e128c0f243198c66175430785f50e121d6c39b8763129665dc4f292a7135e072418c89cd2dca540c0ec8781072927364a599770baa4a9c384875b0e6e17d430789af0c6626724d7cc1908f630d45ff8c232b4e101c5a3499d839223ac598493f8ec61c243ad87370c7a66b4a4149058fde66b431f48d98baa3942342d565039108f6959823d25d61a1246bd093072e41d231cc5d50c71210e66688428e27141c063847926d642f46cb90b4867b175400642e78e260cf41734869a54e2a621cec39d12d120ce027943282bf33340af466b8cd607223e2d6452a521c34a6a97df16411e3e5f2878f07c236823c7c76d1d0654f467d83e517c91db61f48be48e47082c49047118fa21eb42a087988dcb190c3e28fc510e111ee23d8b8887b3548c0f4d5f507b1077e0f481df197519ae01f89b700251546a668b2c88f70f4cb2a43d987b2354a208c2c11885103e2a085cf2bde16da1fbc0f10a1a23620c6c18d17be2994730430d8efa0c82181cfa10ec5087e39a85248407069450f42018c36315a0efc1df15f507a60ef83f71945076e0d7863d0bce17942ef85d503b6080400681e91002005c37a85f50c2e080c5e58c251836303c3e4879f186e25f44ba892f270261bc60097f517361c8c1ff832f2fce0f8c181868d176a30bc3d787cf0e763f943f48a7115a1080e10f820333563434bfa840f2cb61e7c3d08c02843f2ef45cb8bc083d318f42ea8201001a177c2e194e703d220042fa821f08f60c341f48c1a861b0524bd28a9b1849087e2a883bd08221e7c10f41e98bea07a4656421fb2d2300c4198eb483d307a46fb8c61163e2ef20f4c79f043e634c07c8975031649fc18681e88aa3200423dc3e911ad104638f83bd0eda2ada100c1db035e18f42ef85d51002080401e8017043b30cc60b8c0b31463082100c5d529ce03142ef85d50b8617d4208930b299a4dfc2a88edd043a3b4c60b8ca31aea3a7c10094e518a1087623d821d195111ee0a491550c3a189c7524411882219ac372847b18151b963e198a33136328a335c99d1841191e29c8a67156e241436394a28aa3302c760847b9936292c75b44119dca32ec6198a4b1ddd0fde314861b19510876648821d1965087e63298a318c507a67358e0083bf188c3148ed283b706bc31e85e70bbe175440085f5043e53340f4801714f2076c3e7880132fa33043c781df0d3a1c4412e943e843f06bc31e85e70bbe175440085f503d2005c10f87cd26165d8c0068bfd17362a5c5e38bdb1062305a10fca79043e076e1fa8c6d03b60db65ef83f71795076e4f783d90f3e03740ed98d2843f29e4400997d13de295c993879f0aa107a668881af0c7a1754a7385df100217d41f481e91b82207c20888d683d310a491991932292078c06641db92ea49fc49f41af835e228443486a10f9e18f42ea85e50bce58d43b1870b08f62accc4a827b2ef23e2a064d4cf019107160ed81e90dc906be31e85e70bca177c400836d154206bc33b9950835f18f42f385e506da2a845598d870baa07140d78c6d043e5a84b7b83c6835f20042ef86170e1217545c785e70bca23ac33581af273e1b8c551934f2ede580c2388075250222c20d7cb8f0efe1adc3ab87df0fb2676466881af014a113e09181a2835f06bc205c40b2465) (ReplayFast.packedGroup 6 0x96414890f70922482431a87bb23fa52dc2e781252952116a148c40b06860a448fb425988160d0c8fb825921ee0a46ae4863484b3141c205920724060df4228909d08920d0c8fb80471f8200dc0b1810f08e2410c082974731860a4427784f709a2149490485210c6a1b8c0fc84ab088a2e3466382850b26173cbeb839d08b6129c12c920b235a0cfc3aa440b86fa4274224834323ee480c31988252412481487b81f90b3212947a1437d8892480c7e0810104123404ba490430a0e5d6c06890f702c6043c1be91fd0932115c205920688af13740e7852f30ea04c2205c37d04121a94080975b21ee3f046809043028618cc0d292090b7224640e68a4486fb082435281012eb643dc08781631f82340482180d12e921d0c1be8449068647dc9018047088a1474904840b08ae1b9ca2f8ac7092a18cc0d2920514ea166426b852709e619949058293235912560689203240e18d45ca81cf030e22dc098828506d2216c97684a72415115e821860f240e2e540e785511489102e1a191f70956102c27e970a88930d0c8fb8fc10a9a5e4c87b840b240e156c90284b10892082468086a52e921d0cb8184c509fa2822224c54d2f2643dc904834323ee480c84e84510f7647f4b8584d1068647dc2a6979321ee102c903855b240a12c422284490b265cfcb7d44498a9a102c1a191f708b6014cbc990f7240e156c9029209213a07e4901851108a212c44b4886110ca4f6446d973d30c2410c90586b32c75102ebc990f7068647dc9018633241248142cc84a50816427422881f9120e25a48fe88652e16236c268977488174824bc990f724063f0408082091a021a94ba490430e86141c068840b09a23634b81440b8b32058c2d1434388a6102c1a1993b0c6615821a1c40b21ee058c90184491f82124422b8d012086034428f92070c6648241a1920488af480c2488449093e4274228852f11ea23c4467884b08ae004406581f9241112462839749213a14449044471839e5584b9e440ba4125e4c2a692030892127c205909d08a207e428889fc8893134426d8441b186410a205c117041255a20dec0d1037a023c26e88410161078e113863a81db48140f181dd0426427407686c283c7072c90341dd83ba45040f1920886fb3f0401a8ccb208507760ea920903ba459408e8d4f06f90f667e0950319963de21bec2270e310dd60b2816b2282540c87b4291a40602140bc9141030e48140bf90f7030a058484e8451094a0a448fe890724110a4690290f7052215342ad993b240e13d4ad94291a3d64504552885d122e1732099c10f05220dd4c9a40c1820a4b240608105007e04cc90381bf22ca5d1c78383419be63c2a099c0c1030a04ccadf860f318504ce9018633240a1294904803f06fe0df48b28b87228208341079687078a47c43088cc101a65daca3883d88183061408290f70682459408881b9240e48243198235240648140ea803f02de12941b580c102662e1c42a91411096083484e84510d7503062a6993b2e2613d40158afd01810d0687b83411f82340484e81052412480c288845101325c54c6184d121ee4b243198207240a64ec8a0816f06871664401434183a2481a19fc2ad15990c8686190af2176127c2204319941a41ca181d21706e64452122c37714d908663b6861d190d00162ea8005155a23843f781850f5e17143b1415787c636f2081c42d15560c82002c1030d6a016c35b86a10baa1dfc002891b0c7a25840ab4005800a009430b984c83cb0f941ef89c3176506be76183e91809055ec7781568207016c35a86b711c5001600287d1004a1dfcbf780df0dce26a206fc5410f5a1f44554408b8bea641c012940e80b71754419402581161adc35a805b004a175447088331679009602d8b8f004a022c35a86b70d1a2794953877f002e040c2f387d90fbe038c06f8b3d1f36360a081c0e301be2cf431e40df939e26d44f18b23137d016e045805b0fb218f43bf802501162e3c02d87d10fb2038c3ed878d254e037a071c709098a1cd499d809b1a122e6206fc63509e2037cba381ae81bf23aca9980df085a10c202dc05b0c7a038c02d808b0d6a1adc4f2877f1366055a071c05b171e009404587090efe038c2788ccb043e18f4475810502060694ba3941119ce037c553842d030a10c2081c05b01c62e3c3bf863d2aea00940828ccb09e2087c475808b0d6a279495392b500de06141ee88b5020606be70f8cc082071dfc665953301be22fc21681030d5e07a47c340e380b618d206fc7571a11016e012808b0d6e1ad42f387df0baa2e3c02d963b1f364cec475830280b72e3c953802501161adc35a85e71876177c2ea85c30d1a2794ccf875300b623ac5768a7b15ba2b6456d864713d1016e029823e804b525404586b50d6e1aac4f2877f00b6038c5c7863d004a2cf44d9842d02ae23ac0d780df081506be0bf95fd2f9e00bcb8c8a0082af3e44182817902ae2a4c4b540df885a1dfc4d986b50d5623ac06f9719124a00c49a78b3303d2040c52c835f12421f6ccc2838a82070f1412288b481bf1dfc4d988eb085a037c5008961116a040c1e181a482070f2c0f48b32804b022c35592a700b62e3c31e802500de667c41997191402040c0e497ce820720cc45e8053009a128c4dd82191369038e9538c6901c61f349b08cc081c71cdcc90833f00b6)) (q (ReplayFast.packedGroup 6 0x481c7e0869f03e6587c84e879902021ebc45190f703722c948fb96e9208656bca4296b32e0501069049203002245040139207259645942f480c121ee06e408880930081032e6df86291b99024e0ea820d213a114404985111f4a032a060c011285e450205ac4d109ba110204bc2d92d1502362e180270c69015eb86846d23ed009e0089141004e481431996972312480c87b8057084a025c84e85d50119025e10983d880af025c01392050c66462400891412d2e43dc0b5920301f60774904822f10f221fc46a88db00ae173c2e985af23fa142cb8297372dba10fc8fb4057812e009c90286332312077402b8b5a812f009c9028011228205f42c9815d00af009c9028633240600448a0969721ee023484e96f3084a462407d81dd02d608bc43f88db2412015c04b80ff016a141c25195ed2cf5015e0089141004e481431992032d2e43dc046909d2de610948c480fb03ba459408892e90a9a05ac117887b27b205f4821895b033612c4268805708d902d6b7a971309a25bac8fb408da3124824008914102fa0234b7b91648163034c0e49811007d02360b581ad0e89009e00891410b8618f490480270b2616548fe942f0022450496591652406129490481790b863f0487b803702de04440469043020a335c004909d08a214440f9959f109e216441c8285021e2e34c9d8130811b00dc008914125964594904920302f203440da804103aa08cc1068009213a1444acf96ff109e47dc41c82851719010600895752281009e00891410b8618f40bc80270077081c9804027816200448a085c30c7a009c82180412a0600ec106909c808345948219203094a4824008914102f2170c87b816f0222298c2a6855f3276153c020909d0202083411a40418222023c28881f312920234b7e804109a2135426f884f109a5c2c464885910da47f4c288195056a11fa013d165002245042e1863d240648247e08cd7213a1144288809303e6032c42793e7004e43dc0b78f7e804f00448a085c30c7a480c2528fc119ae42748b2920903e614447ea84d12e22009c05881790b06540c0059687041e16048f8853f15ee16cc0ad40b1802245042e1863d240612949048fc10162335c84e84510a2202d48b2809303e63f5406584d1109e5c449f38027021e57f42a680c10b8e05d48f5410f836e43da05ac11d0132081c0d140b1802245042e1863d02f202c41069503260208da058c0112282170c31e9043213a00ec11b8095823a081ca6e403b802245042e1863d2412480c28884a52a065a1c51981d50b0245948fb84db1fa900469018011022618f2008c03b213a004408991890c763f04b7285792412459428895ab0b3e47f4ad88a89095a00bcb6a403b8022044c8c480fb03ba18ec7e080952d6e332cb7a80ff0c7a1a0427a96e5030624848fb920922ca00ec0698d2f13a60a1445b91fc8077044c31d809500225bd427a91f7007618f434087af1f8256c408d810d030603fc8c4816503ba164c2e985ad029a5b8c8fe8865050a28ba04ac011022618ec82180b1012a3ec2058c0110226462407d816503ba18ec117887b27b202d4b8480b123ee13442c0970b23fa482431e89d32dca459205ac1130c76023c8b28095adca18f2008c113231203ec31d85f502ca07747df8fbb21ee043c04a90431ef208bc974887910f621fc42f93d910ae232c46d96651f5a04bc29c87c906a6378c3d3883d12ae23ec31e85c30ac6127c26d8d2f2e1202d4440853500221be422c9846812b43dc0878113231203ec31d85f503ba3efc7dd8129240a482404a95a52a5a06b443c93e113a65aac974884b0b3a16848fe83530f4e12b441e88fb0ac634bc14283ad23d6062461d8124812b044c31d9209231207747e09165032e164c2cf91fd012a332cb7a80ff042e13d430991f123ee10cc8f58189116e0a1400b8d2e812b044c31d9209032e16842ce810f231203ec2fa816503ba3efc7dd909d0a2206f411792e9120621e443d809510962264192885711be04bc1a98de30f4e1dec4c2882f102622ec31741bd8226070c8c441978226462407d816503ba25a442f8879038608ba094c1130b8618f2092c6bb2139044e0948633240a04948b281132412166490184a503de3e8a094c1290c69064e015844b1de504a609490f702fe481c09291650226480c7e0920903de17a40de9043020a064c8fe84ad116e09640cb859305220904b7a4291a40e45942f4909d08a256f45a2880f0cd608d2120c4ad25b622dc04b96b71de61c5c2be824084b304149018fc10a0e144484e80972dea332cb5b967b04220aec7d392e126be5d020cbc1ef022618b4495892d10c6236c428814d00ce0184b62852f213a1344b7a419383de044c24c850b0b3e18b4495892d10c6236c1fb814d213a0184b9596f48253481c0929165240648240f7812923fa142c2cf862d2b3225a2094d207024a45940899203032e156c902920903de17a40de9043020a061c09485610a9a06e47e088b72e16134427b82410b2625a443088cd03261832120c44508b65c2c258848f296e331c185869d2daa1fa47f282770481065e903863502c604948b28113037204c442e892710aa21ac9018187241207bc2f495d10c1606f40cb85930b3e134426c9043213a47f4ab391f7020a2e341b48740824b480c1a191f706fa4274228840b240e) (q (ReplayFast.packedGroup 6 0x27a4001803f003e54f402680530a42016c011800729aa348a00fc04d00a6148402d801d000601bc036807100e605dc00f81c913d227e44fd8183335627c200fc00300b60074010801f002e27b2010c00300b6007402680530a42005c4f4401f82ee016c00687d3000600740298021003e01340c489f913e6060c23c8045009e494429589e70c1e22f40d1905f036e45c2027c053009a013c2cc815a83130624001417782ee000c00e89f50313016c00b4183830600760c4801f004207540d1801c831301bc03697288307000c30089f082ef000c1f4817682fb10840034177acda014c02693f515d205c6029804d047d05b638f81a882d749c498d925e82bb4d5470d4061a3ca059c030415b8bde49320a9c98931c5053e39b830c809f014c026804f2296144483640bba12214348ed4051827a47ea001c00313b6591400189db00da007c0118071133202ec95682612cda0d3c231401d809e01340ec400380de01b4010801f009a013c038814f13aa01444c8823507c6268c0018a2b034237cc4cc834f06620072001c00300a210a40289411029e2754028899107c6268c036806f046a01340278071124226641a78331151d014600189e300a6013c4e280510c365ddc4df4051829e000c4ea89e300a211ec20381530316271438f8053009a2abccad89bb130a28549aa89bf1c3612fc29089b480a3054c0c583d3135627140a789d50dea000c4f1806f00da014c0288021009a01c42e0841d136a0c7430f84bf26ae0d3c53f82530bea37cc4dd89bf0272103a0a9c3d31356053c4ea83e313462484c2f8151868e0494008414f80a601349fa89b5138a000c4f19359004a26c2001c00307a626aa001d30b136a1f34026830f007a26440638002808b0114860414d8c561884778413da13614349004131868e34f4008412f87a2357c65f412986562dfa092c32f08f503ee39480fa823b1ebc5878798822b2e449b28489090609d466f81532219044e24494b8821f1c5c37782c1057903febc297d3148d03ee3e3826f074d03b65e085fd1771030679080c100aa2f72060c05507c60f4c5d040b59b2e57c43f3409b8b0213d402c40278e1a1ec43fd92a729524c14013821504be49ecbe78816812710246f4407b813601ea046c3470021019e06e841d0d222e4c2f184851985019642185b129cd00262e8800c800701bc039807100da0024ceb82cd0006428402990b700a2424c0279075004201941b5953d00ce276c1e989ab00f224846f98f192112059421c801105c6422c95e8a3d016a024a033c06506d601bc039807100da0024ceb82cd0006428402990b700a2424c027907500ce418445e837f016a422c046908902ca024e6048890811b019c83088bd00ca01bc039807100da0024ceb801f017a000c850860f218606fc83e8f190681019e032806f00e601c4036800933ae000c85081c3036e422483e8f191be60a02032c06f00e2000c1da90a08013404400190a100de01c49e5800321420144849802100ca4184a4b837f211634e4446888511a60144849800321420084a4b837f21160a1c02990b7117a02d42a6804f20ea00240b490bf0af215f41904009806a002467f883480cb000c8508053216e013c83a806d02c60194097885510b6217442f8917011a4b240ea806712d1023601a80032142014c85b80512126013c83a864912a2431c3f2859b217d019602990b7009e41d40e781c12186422486285210c66167c11f85b915b5000e0289093009e41d446b808d0126000c830887d10ce22e41d7400381820234028804f11ae424c145907502ce014c85b8009117a02d40328867029e054400181d5106e3c24604908880cb019445e806d003e030405e806f00e601c4ceb9293059a024c02890930046222cac8908b2b1e034621a801081830234028804f11ae424c145907500a642dc037806d0012404401a88bd016a030467f816725da2194b948150818310dc84440b5892e126c857857d217d027e25295f68127024c1b9906081270dac032408d809e41d402990b700cf167c862406185160e5c79f405794065ae461286211801012e0249498808300fc23d403b8b322122008c0270c6a010400891411f8200ec8c4817102d647ac87b811500ae010401d9189002245040b590f7022a05840ad403b807645940208061004e481c0089141240648242f4804b03aa0834107909d23e256f4288959f101e2134429886d118a18b42c9866b13a20662025c041002245042ea8177077643dc0b691ea807701040b080112282012c01d91888097012c2c98011228204740208067004e3f040b8816b06ea03b48f590f700af173c2d885ab0279012e0089141004e4b2c0f191888083009c31d808d240a009c90380112282480c90480410b9e16bc8fe850b0096081c106820f0af65a1c8b290f70bd206e45fb404b811a481490192090022450402085af23fa142c24c804b0ba6009c903804f00ae17a48b28a33012643dcba48037213a114405a852f2fae23cc14293d92c765cf48214057811a4814008914100ae578c8b24093823a013c290810119c2027a02bc08d240a480c9048011228201042d791fd0a1612642e985cf0b2605f40139207012618b4646892b14122324b8280568127062c0089141011a481402085af23fa16ac2e985b10b9e164c9049203004e) (ReplayFast.packedGroup 6 0x24448f8097b00a2ed401f8a9481231a343278dbd14161bf42fb8455097a29bc539893b11ca546c2719837052603dc253809701220b3c11c8885110e20d4422816f015e23ec01f938131b6317204bcdbd08aa1bf44729837097a17dc27180f71276546c1ce864f141629bc5398641057228fc38d850f1bae14cc540824d11e637649ec8a9102de23ec9c080972f8d05be29d85f708aa29b40b78562873b1bf46de85f708aa12f45378a730c8224e450392bb1cda247c48e882f0d1a0a4c25488e511fa25fc271983714da03dc0b78835110a08e415c8a3f0e36375c126996d1bb10936383875a847308e4167824c86fb5f0c2ef94a91edd0dd612a92c8869715141b38798867f559401f4297a9aa009e013966d2c8a302c1f28d18835f6054be74027ac8a009c48c8300804f0a5c1a5802701ce0f7c6db4027835e0dd414b8747254e0ad4676803f067e009a1bacd1b06ea0a5e956834b052e3b1a1a5c34b0cda346c1f28c0e86eb0f7c6de43018e8e0c02161c2c50d22107439e82c300421bba1b4c4c514e90d2e3278747035e1fec3d492a7056a0a5c508834b067f12f438f833116ea17fc01f8c3d0c46102419f818f1ad10d2e3a3801124f65fcc676803f2f9e18f459885d532d10a5e953871f101e1d1c0d787c51a4e348cc0898fd2aca3db41a3802d07ea082c2fa818b0c7a25742ea95b1052e3ddc60140cb8402032c62c42018c4608021a0d11d039a416219bc3372ce618f2184c18f06110cae08292c884e349cc8ab859924f104be49188771e71037e3a383310119004e09780df002609c46b192a70f521fec09780df0fa2175431a86110c7a11ec6648233007e16eca9e8207041e55dc0f4899a8027004c23d427187d211ea097c0df085635941958c4b1aba188c91940df81be4c2c6ab40df971e141c3fe8d61067a04bc6ac951f00be09c42a080df30f653349704271825e35646b0833d04e250ac6aa42719aba356c30c8d61025e3564a6a8d630dea547c3468a05288104be6b0833d1aba04bc4ba938104e2358c95399411aaa356c30c893884e3141c6ae87cd30de61546ad8c4b28e2533431e820f04e2625a097cd5d0a7635841a08d41025e358c37a83438bf25882097cd5d254e6504a9e8d551ab611ec2958619025d0d061f1866d1ac50cfe58397b6866f177cac1432b8b1e28b206bc74301ad0c962ef87b286431e8cc208562861b24bc47286f709d21d4405583292a490c2e791890e86032b9404642d9880a1d2a15ac2b519f20f945f142b5b2c2591473f428b88ee5c2c1eb8966835f06bc7219645079e3452140c1af1c860f4460241af980a0a2c140953d035e35bc140966d1d820cbc04641af835e246476241af980a06bc64c97df007d06be6fb81d5180a0b64760979b04520f94bdd8d15131206bc4978e7d05161bdc4908b4303163af4a978eb504be029c15a871505010b66602966d05010ad663f8a750e7a3a5475f868f30510a2e1f08db4835f4a9c0d7428187d23b0a031c2d916c60ad45b2806312ea49fc140828b16cd0bd631981da85b30a045b382f508f60ad45b2806312ea49fc16c42f586022d8415a8b6500c625f449d828105ea5ae45229511315654d4c768b5516be1a344768b5885eb2d741808b61056a2d94031897527020bd45ab94031ed62d6217acb5d06022d8417a82b506162d6c3eb98ab2a2263b438e834932a20cdc5aa430b856a2d94031897524fe4e041408b670f8251045aa84c5102a33f43ca4301856a2d94031897524fe0a045b3996326d10bd615a8b6500c625d493f828116ce0bd415a8b6500c625d493f828116ce2d44cb197bb26d22d8c6878b6085eb11ec16cc81316a10ad6b228b4b1a560a46148953d16950a4614083cf16a61f14216981085175eec5a840639e4e344c031828b16aa2d0c5af879d28d22d72145c28116ce200414582b516be0f9c79a80cd16961ffc38b82bf05222d5c2628cd914ea4b5c5b1847b11a22d82148cb5f0df61e742fa82910ffe0d7c49087af16be0af4123825705b21c445ad42d983161c5c1408b67250a18944c4898512764d5432d845305b2140c25c8e1b16b90b6605c86090b0e17742f08006857b0afc49093fd12262e1215acd131e4e0a2c949829196b217e45ae428b90020f9c6fd8f2716962d7c5a180cc85071f4414183a0850f00846624285865e0042141c5410f5a50845308a1885030a045c78b6285031d1c3368b6516a253345b08d11123211ec1f1832f01fe2d3c0088b5f023b2d0c1a3400380060472087c003021d019e001806684eb000c208425f8006350a0edc00303b509660018c1e8483000c50e423780060f72117c00306010886001858a842b000c3874213800608820f1c0031679077600186ac83b3000c62641c1800627fa093c003024d06f60018282836b000c56541ad800625120d4c0030ab1069e001864a81b3000c06c41a1800658ea0cdc003146d01de00180768333000c1a5419780062a9a09bc003026d06260018b1a8307000c58741778006069a0b8c0032d69056e00182f48113000c584407380064e8a038c003160901be0018b0080db000c57f405b80062be2029c0031519013e0018af2809b000c577404580062582019c00315bd008e0018ad68043000c56a401f800616fa00ec0030065001e0448003809a014c290801d02e2))))) (q (q (q (ReplayFast.packedGroup 6 0xc9467688f71a510a2e03880630e3e0a2c4c48985125e4d549918293079e2f749538bcd0a562f3c06e977917aa4c1430d8d3285270b3406f428b80ce0796bdd82b280e3019c03881e507ce30620f2c3e708121c7ccc7828b079e05241ef898b10ea261c9de88b30df20cc43e0862902da01c40ea816f0d1a203c5d98bdd00f2387c0c58a43086e0e942c282670ef216a452981e51fca2ffa145c071057107961d283e70cea30b2038d2ad059a037c1e783df00e201e40b7868d059a203c0f287c52a0107963d487fb0f9e1cf43cc97e324fa33dc95e856f0fcd01c6204806702de1a3438f8ba9175a1f04314998f0d1e261c5d788b3277a1f3c038847b0e7a52fc5cf97e308ee052413385a90ef24eaa038c4090e3e019c5d4998f13121be419882b103ca0b6439d8ba480cf0cc40b7868d00ce018c20480710d1e4da44c688c707ce1d9461487ab04ef23641d4843d044e2382038c16f0d1a01c413b406782de1a34038827700ce26249dc83cf02de1a3c38f92f900e20a4c1ef873308f60a2c5e797df17490a2e06e938730ca1484bbc86e908ee62cc13385c117ae2e84145807914510a4e0b7868d059d019e03897bb052611ec16883fd1776019c5db42d180e205bc346936904ef1d941f3827685271c7c0b7868d00e2101cbdd87932a6a2eea13bcbff2a6a30b2038c07108f6101c1668747068e05bc346871f0fea1d9413b89892f760ae213bc2b10df20cc497c892f060e4c8c28485111f724cb20f2d4d125ee53b2038c27700c653444c282930ffe4d540b7868d059a1f443b283e703ca1ebc1af8a2900e23034ca48c22859f1d9415cc3e7179109de13b829382de1a341668765198109de20e97ab059a05bc346876503c905be37c8331059a284c1e7895912ae2554494935524fe5eec0b78277176e2f04bc389730c3e12fc3b987bf0bea17cc1f38bc503162f2439e89b710122e7ca988bc284ef05bc37c83311426255493f97bb12b24c5c1e7871f04ee1024031829305672efcc628bc085272eec06c8bb7178a17043df983a84ef05bc37c83311426255493f97bb0e8e108c9b487c107ce2efc2ea8bc9178a2eec08987fb123609dc06c83050d7d05be37c8331142605bc4aa927f08f6101c8c1921304ce227438f82b1060e54ac3fa877109da144cbdd82930f2505be4aa927f08f6460c3e0816e85274d945dd412b825630aa122c245052619b460d4293832a305cb368244832b2f4c1498195049e30641ed8b7685272f4c1e68ba8850f1c1ca9e8d3684d31cfc6744263ac8a037c5bb424f849e37cc1fa8263131225ba131c92f1276093c5a18c130de637cc1fa871f177e098ca9e8c190f3a596c1348c450e9e5e8c3298329048e136495b878e84d32d0c609879d1242062c3ff87af0d1e305439e87cf2f4229640918537050e1e3c33e8c1084c7093c5a18c130de624846f9835f0ffe203c23d842d2fce2344105819d033e1a3460a87cf14b2098c00f825127fa14c431e426394b21a2451e424f832a09166908c18832b2f4ca9e83cf16ed05bebdd8bbe82af0c44bf1412b81223092057c3e91379025ebcd826281230054953809707c6024204bd931012300545da92a707d23762034c01502ae4a9c7684015832a025c2fb84550a7602bc048801517be00fc567818d306a23ea00ac0970bee115429d80910f4a005448f891d127623f4a8d83770ad1005603480970bee12f429d8015012224e4c02812b02de00fc1f19645186905be15f845500c62b3c1f788ff197a1c549be412b8d1a07540c78057149a54d4617868f000a30ca04bc097012102be00a8091015e194409588fb02de3a045f8853b0bf62b3a0b7c12b11f602bc0488245049d04ae1498091076e10ec048812b27020d543d286410fee14ec41e982f150a005460d80f78d1a1d92057c0af0d9e09a49c080f71d022fc429d85fb30e103de13480af0d9e1b04048835500d20b343d2824f270219043fb853b08aa17dc449951b12f239b4c17883d064224f42cb88e71202138c0b780f706163dfa057c0af0a760a4e1278090815f02441aa87a50c821fdc13480af107909a604889350256546c127c3d5181d04ae1ea8bf0815f02441ea8bf101220f549c080150c821fdc25e86fd129a303c22a85f72a3625e47369889049e24f4254859711ce138c07b87490a1e2c62034c0912fd25f6a00ac091002a025a024c61d32e9005600a80910f4a19043fb84bd032a14ec27384550bee29a450388ed14b624d449e9381120260145368acf011e04ac024861d0b2a165c221883d06aa0d5c4f099288093065404880150fee14ec5348a070bee296c3d284bd05a603dc25288ed126a4e04c02893d120229b40b78455159e04ac047852b09ce172c48a890d121e245c44c93d90c6202bc0fa81ef11aa22bc37982d10d8a0dbc1b997550f9611fc1cf84430092209c1348068832b024460783e31da2009c0ca42398baa59c200ac091002a08e41f18ed0847300540488027181e06561ea8e4a802b024400a809787c22fc200ac09111da24f44808a6d025629a449a9381300a023c22a85f70a762b3c5038a5b097a1e9416984a50dfa19043fb89e1294200544378097079a065204bc0051499005607b803511b6211c29980af0a1e142c4a6844305660052048cda91b7a024447689352702025a048cda91b7a) (ReplayFast.packedGroup 6 0x2e8439c80ab12320c3c07286d5173d0d8e5c78bb1261600245d1834f17520d5c0318ba50c4e184c3078bb3174e3c445d5435786ae4c2c5d24357869e2ea4af694cd173e11ec5d78831007a2e821a7d44525e62ec40048ba3069e0d569538bb2869f4bcc5d8947508f60cbca3883d300222e84aae84210baa5f3c31e434b97de002461841b38f9a169a055c68b2f2a1a1a054c06b290e0ad2035ca2109a202ac11398fd2d7a01ac20b80a880d763f4bda806b036502ae05585ff0c0a5af414040ab869602ac8d1834f31fa5af4233434fa3460d2c1aa98fd007e02b4268834f29525f0c23a80e7291a009a1aad8fd10450d3ec7e9937007e0df21a5c4d1107e468a0b3c0df00ce26244c380e716de2dd449d86410f4623b4346876516da091429c816682530d1c008812588f6049409443259dda4f6c140413f827e491424b925885b31e147c242b9830a0b620b3c7f912c9032e40780ca8267059c099429d901e207a0eec7b703b90a6e3c182b882fb16b414e40a5890e05f203dc0a500f5043e3c8810e847b0a6c11e4323807e1e22190c7ff08dd0c463ff834a854302042ec427baa6a4d9415084890baa1cec294831b04f61f5c4b6807d2d4d0c361558197069d05d60ba987282171314085430b94b24b3a183c8d721410bbe0488cb085b3061c94d42d3a41e0dc48db41dd88d20774c5c42d1872622a2167c8b50f0a1e340cd87e8858718a40b541b7a2da06dc8824183a0920734882406d8d621fba001c1830006333c5a6806c832711140c9409f90be027a15dc5d50b750ae63c5854119a50ace080820d33850a2e107828a82ef12d40bb42b184aa08d2075c0eb0a221c0a01dc1ef00750a763e78e628533332c0d5428b853201fc964426386c60e1a109c3790245079615386632ece5752039c2ab00e506f614e804c822b058c01b804709362ce2005c7d10a82286452c800a82271eb43ff87d10a821c442e88a19295a0d2c52c8a5f0016525c2358465010616f435c985c81ff06f415d87171f5e0bb405c8257000d01a60348ec68013002410980ff01be07941098115022613444c29355105a62c4a0798a5184507961098115022630349ac8c0481ff045407f81130dee30d4607933d3162079430183e7185625f43468b8311ca3aa45954213801203fc109805724d5084e2ef863d0466010c251926a823b08cc0214009823a002408981958f5a1f343fe805f2a3e18f4156937f299a543441082ef047e270405a411d822a04740ca41e58dee223cc584195822a03fc268940f24d105960338b74822b044c07f866d24d6128c02b85d50eca246c470964f055a08cc56685bb041a08fa089c11317fe04543368c00822b044c5ff80ff0dee1c7c03380df16e626244c38715125e22ccc3f874d08f61a3408a8bfb0e7a2af4bf18bbb0972099c8da8ba52bb617d4186411581fe1bdc38f811317fe037c4c4892f0e9a1a343a8832930fe11ec472806716e61c543d4990d17f24a7c2298715100e54942fa84e48227044c08a8c0101fe037c1f18989174a24bc3d78c450d1a2ab2089c11518021c7c0898bf4822b045419e94cd0c6a05943d6854114ee152a0b2c801023b134430b411581fe2fd400694cd2a1a18d40ed926b24ca16642ca915124aa0e64017849281ff14ac08a8c0102ca0f8c5d28767299a2fec3a38919177611ec07f832f17f2047400841158a56059408a83e3174904562958165022a2fd43e880df130a20b4c588bf30a8229643b341658a562ffc3368c010a562ffc033964516e50456295871f02273d045fb40d592ea20b493f80d481bf5eec0338b6d01be2edc1e983cd179254f45cf40df80ce5eec5b680d526aa037c23d811317765344031841d178237ccbc384bf0c3e25cc5cf87730be617d41f1818b0da22f22089c0df08f65eec0338b6d0e3e044c3c983f532c637cc3488b9f04260f8c58b411381be11ecbdd82b30e3e03640ca40dfaf760acc0338b6d0e3e101c197879301be2eec089873b2a6a12246748bc30d1a26a45dc983f1779037ea9597bb0c3e2f0206ad7bb00ce255c06a8b6d01be11ecc3f86f52c8a2f2206fd7bb01be0acc0338b6d057e03544ab88e90e3e04543df8bc502ca065603197b71781059638f841d01b22f045dd84bf0c3e145c28c84770186594c191868d099d04563ff871f264a20441fa99630d222f0430f8bbb19ca4b44109832905d21d4206fc11503ca227cbdd871f131e037cbdb806302ca2edc9b280d904ce0d8423d40d58e3e03540ca82450f8263144ee9324832b5eec08a898f02ca05be95c85d509121334b3885b90a4201b4b0488e082cb1c7c3c94115af76037c08a97bb0c3e2eea08ac98f32b5035606a871f00c65edc06f40d5af761c7c06f8fd7177e5eec06f8957128203548c1978708f62eec06c80dd0b822f14ca5852081ab019cbdd8b6d01be1ffc38f87bd0f7e2f1406a8bbb26ee14ac2038bb908f6591438b8bc90dea0b0a06ac48901b2035408a40dfaf762f02033c3e700ce01c460c8195101e098c3e283df175101c6166807101bd04e6b92817302ca4e82038c28b0f821be41988139184601c430d816c80e30a2c162807100c6107438f8bc918460f1c201818b12ba094c26984bf17de5fd45ff413980e2018c348816f0d1a0cc41668747101e4a9c3e280111a6249ec2e281391f06)) (q (ReplayFast.packedGroup 6 0x4140b58bf507ca62d468341818c7a042408081d9029e1d8c3f08233000a1dfc3ed815f0d4257c45c78181040a3abc1618e9c840b08146c4974f1dc10816216862b244a106c6a641d98c7a04243b186a100fe061400d8b7b15e9060611f8c8e80b3065c3b1401b8c7a06043bf8025000a076402c955b07064b9409d876b06fe2b0c017801b08e61d8c3708045335a5f3c25b93870925006e102801b04e907660ec87ad0efe087c7b28a610ae618d210fc7db0ec507667b587ad2eb206040128005021201140cb81d92a3e1b8436d878d0b8a50bc1bf97c30c6a160425b82ab043e277c660870b05e5087e10f822509250aae9408f07079108961c782251e5e3302045c5f5291e022a0b9c17310750a5e2ad855684eb1d8c3ad870b33590886c118634840b1cdc3ae962f032d0656b3681218bbe009430b40cb8bbe18f205cc1211daa291476b83e1019654f41f280b882430fa4522411383b618ea05cc0b90226188c3148d1c822734b430e8d2481733124620861b187d0226044802516fd02260448b8301724c2c5b940b9817202245c1800d0a0e065205cc50701122e0c2ea8194811302e40128b7f0112188c30f861b00c62dcc5bb97f526865444090847a81130224a33868d2686534c5b98b7d1646522c5bb4089a54e2e040738641004a2dfc73480b9011212fc110820508f6037c0898989055e2902090cb6d16fa048455a4221a54e3302102c0b9097e00945bf82c502271ffc1f180ab06be1c441558b768113039c9538b810f3a19040128b7f1326265c05c87f70c1e2dcc110898513164d5443a8cc102262ddc29e87c112c60d4404482f7058a5194bfa83c907ea2db4031818b06ba0d6c52181491c3613041168205098620a2044c0250c1e039c9538b810f3a2dfc05c8221130a33040898b770f8219043fb853d12c60d444c493b901122df40908b68811311ec012860f02262ddc3ff80b916fe4a9c110898526aa26243d68e690f9e1cec3cc81250112101c0c589cb0e950886c6293ad16ee54445be413587ce30d46188071183103ee3478422817302e45bc40d59842019c5bc40b987ce1854611401f8f5e117c38b87af1bca007c1608275026a088200fc7171bca0bb41788257016e02e400f8136815702ac5d380d501f65d645d88009254e2e8a07dc0e51e6d02ae5d580ab0bf20d54c8a40ab975602ac5da80d5174a15545ce40e581f60d5407d80ab176a2eac06a8ba50c3e0a5c5d886f5335629fc2fa8ba70bbe1eb4072878d0f2e4e0c23e8b9f14be0604229846b0f8661745d697870d1a1e74a0440e597560a5c5d880ab176a03545d2861f0dea29fc5d380e508f60b143ff84bf0e222ea4155d55504a50a5e01280fb81aa2e8c0048bb1052e03545d1800917622eac5d284bf01562ed43959359295e3f645d940e5975603545d280ab176a03945d980fb33562ec425f872b295e0a5e0028ba881f703945d98bab0bf22e9c2fe8ba30bea02ac5da80d5174a187c25f840726ee26244c2892f26aa03ec5d88ea30d1a519c5d6868f0bbe1eb45d787cf06221fb4a4b89950a6e655404440fb975603945d985fd06ad03960558bb501ca17d407d8ba7101a2dac0339907176103ee06a8ba5175602ac5da840726ee26149aa80e50bea262430f84bf0fea14ec2f9818b0da22daccb294a9175903960558bb5080e03545d28bab26ee26149aa98a5052d03561a68ba911c20d345d480d500c608cc15d80d500c608cc055834d175203941a7816f175e593c5d08bb507fa050c159820f0a4236645cf8477000e0d6407d847b0eca0aacc5f40d5975603541a78611174e14ec0728ba1015617d45da88c1173d0d3e0728f36869b03545d580ab176a0d345d1860f0c262e9cc518bb2869b03540728ba1175614f40558bb50c3617d4a1a834d17660d8c36e8bb0869b20bc4c5891d277a2eac29e80ab176a186c3e087a901be0ff45d8879b0fe62eba072c0ab01aa2eac5da80e517621cd41a78bb30e0e5d64309875b174e2e8c346836f1752186c503834c86df03940028bb0869f03941a78bb086c703542fa8bab01562ed4946879d069b19dc5d640e581aa03945d98363130a20b41a689c286c702ac06f8bb4869b03540728bb3015617d45d58bb531a637ec3cf8bad174e4d0c007844703b62e8c0f186dd142e0802072c0ab17562ed4309861117462e9c06f8067130a2dac9aa98ad2b0903560558bb501ca2ec406a8bb300ce59145b540d597560dbc06a85fd17460d8c229834c86c702ac5da80e517622eac1b88ba9318a262449d836f01aa17e45d385fd17464d0c5d68363174258b45d7873b19d2270a1b8cbab06de03542fc8ba70bfa2e8c1b18ba101ca044a1b7c363174203945d880ab176a1c7c5d5879f0f3a2e9c5d6934317463d045d4800b8016270206ac0e5176202ac5da80d531a50d8e0728bb101562ed41e98bb300ce28845b5434f869e0d5e0128ba2869f02ac5da8bab0bfa19dc0028bad1bda2ea2072cbab01562ed4c838bb301ca2ebc3928025000a2e8c7a08ba881cb2eac0558bb5004a19dc0028f6b174635ecbbf8ba881570d8c5c78bb1261600245d1834f17520d5c0318ba50c4e521c5d986f501562e9c53f8baa81572e3c5d8930b00122e8c1b1948717661f345d2835700c60d3c0068ba900be547c2a18bab07521a3411d83d3175e) (q (ReplayFast.packedGroup 6 0x147018629004a37ac0458e0b0a7a2cbca1a40e1810e01fc4af80070332038201bc163006d0486999863d024218ea0e7d5530791073615488aa8373037c613417582ea064a0cbc67f035a536a0bac17507ea5eac44a817515ee0fd40c48193179637cc162840117060f2c0318209032e0ca419888ad1865065e5e5840100c608cc0ba83f5032637cc1d88053000238e40084175831205d40c9c36d0806263a0c4c47b112a0ffc5e54175830a0ac41fa97010b8a095457a98a9063a0c7c162820d04124e4c1e587850f1a1f9c15d8f650c66128c4038515043a30c201bc047006e35220b5d10506ee46da0afc31d039d049ec5385890a0a049a09fcaeb00c504363e78f6481df2cfc1914097830a025a064c0010fdd00ee0bc9025030e414c82c803b20a1028e7ac958b2d020c5438580a280ab032401f82352f865cd40b880972f9e1fbc02a87a9255a59b43f587cf337101562bb80b300a9032601f97c32e6a05c42ef880b0c661cc205ec0c908e902de3698d66812f00fc15840619ec607347cc402b9726197200dc0b300c257fc15f83c90f1a0d9c04b81d908421074108801b016e083c490803f03aa1e143ff8c890f2e0394ac2802b2f3a195c0ba402b820a02f4015863301de572c0af84a1281e63fc16d8188816f041415f8717016e06d4176801d25e218cc0af81930ec614840f3401b80c20afc1e487852a760afc04b81d9041e1bfc1088061124200fc21083c90f0a02cc3ff878d19120414086871701ca0bb4077801b0946148411896ed30b9006e3c287972b0e0c0c09f801b032d04fe1f18c0d1792156c1d590fe80371e143cb95870bea13d4135801a821b0afc04b81d9041e1bfc108841d00c2248401f83c90f0a02cc3ff878d19121e5c086858d2e220394015813f02d65e740bac3e3069505ae07788b4827f195c29095cb2d9a5a52086c09703b2083c030842101660afc37f8921007e0afc1e487850ffe1e346448105017a185ca07801b00560884c5340ef830a196204bc2bf00c20f243c280b30f1a041411a818725921faa030c0b3020a07641058235030e3c644898a5d2f8659d415f96e70ffe3404c618099254e07740b5827d123209a439c881b1a3e625c2bf8a390022068cbc78097021a048c11786670cc224cc09f81b901de018410291df2272478c8e7859902e9081617e847b07c20fa46a3406184e2455c030921e82d71ffc15f80b3318607641058105046a061c0ee96e725e205aa0eecc9f0c6905ae05981053186076478c820b2cea1c5c21683690ffe34049638235030e5f0c008934f091a16e4475816a83b302cc08282bf0ffe56046f994c901323404b7383670d0617240d1803f039f0bec23d41b9a15e428485f830720c215741b98d9082bf0a9c0ad40b386420afc7d780b302be177c30b85e50372242c0f1863a8373503c068921a82bf02cc0af82bf1c22381cb3782eb037207640ee8525039e0404485805283bb18ec15f8faf0166177c190861683b30afcb3783211f5e057c05985d50bbe053c0c0988305ea1af20dcc1b90baa23aa0dcc1b9039f05ac00841b98ffe5b443ee87e307921e642ea85df2aa502ce31e81b9057e59bc17596d107860f2478381010416057c7d787ff04aa18d47088e070a4a0bac16396d1059a1ebc128842d31ce51849e2823d0ce61f3cbbb857111d649ac82c925f218a02cc92541b9839e06e431e41cf85d62e4c6f994c90cba0a9cc2e4097ae6a025a0dcc2bf05d662d47d783212cde1fbc45a8635054e0f2410597c30d721f3cbf78616832f44641b99218830303a410c8e8882d710d490e415f8f9a381c40e4159986a2f749318bc8829f269455f8cbc827b04f414b98a6827b49bc88b81cf0372414cba39176802b005474641278d7a0ad208ac0010fde1ad435b81e3116a5f3c0bf92dc81d31e3c314861b1905006e14f8c0c800318f400280010036042408084ca80371cd40c28197046a1b849c38274800318f431a8001030a065c00d8763008a04540748235017600941d482270c2e065c0458025000a3d940ee87bd024e1e3c60893591831049e5c787630652049c5f38b031771049e251812708f61cdc59486f1027a2f2461184031a7504f6bd693570f3a3072093c407072a65fa074c185046a02ec0cb8763008a2e3c012800517c203a430b4115832e1d8c383875b2f0254f4a0e40e997ea5d640ee8bff09462fdc4a98bf8803718f40c28001046a02ec5c78c010c7a18d45c78185000208d405d81970ec60114640801b01d2030cba482b304220454bac8f6508ba1e34093997c822b30940028c1b0116009430b85f1049a30bc38d89ac81d318f431a8b8f030a000411a80bb004a065c3b180450552320400d823f171a19a43f88c2b184a185c048824d2a7a5e0205dc0052cda005a000c63d021208cc0808001000a2e3c3b186a12be223ac3f0877f0fb6057c11f800502d6322a000c1810c7a042408081d9029e1d8c3f08233000a1dfc3ed815f0d420004af880e9171e006c045820511d62d2434692570632417c0b48159043e089409e8115051202ea112d1fb24a2475c14484a52e59087e393847910e242d498b81f7130e663a0acc68d043e306c10f8d7902b23b5a10fc23b08f224246c042058c7a08cc5c7800511d618f408487630fc208cc002877f0fb6057c35095f10efa) (ReplayFast.packedGroup 6 0x18046b640bf866e57f43d7811a8173203c05c40b196da00541f48ce2815b01542eb996e8153174c2408d99041a16e204ec0151981024e00a803f01563c841dc408981122dc2018c2a32b9d00a6490819f04bd000e0188029000502466008c2f08f2306a035cc1700d6306a043c38918be0fec0494071941e2c9a034c35904de1ca498a40658f7e03ea013c2f70525005633694d500e200540558027002a4a9c3d4953b07be2dc2013c01500e24ab4095802700d201c403284090c4624e4417898b32b61e6cb228223105e262c48f893b00ca188c29d8015254e01c495680e514d634d404385f11789021e1c68b7f251e06e2034c637002a1ea40388065255a009c03497530256018c54e80872c8a024460b8195047a032431e81090619024603880ab00ca4ab43e0861b14a2193448f893b033227ac5b6408791ee54ec035c06716ed01a600a80710eca246c15685d50c7a018c11986930575009e0388015004e1da200ad66d254e1ea40388065255a1fec5088069002a0ad42fd853b00d6102431183e1029635146d2406b80e200fc9538c55025a447404380e880d301c495687fb0f52284401f92a700ca01ac25e85ff013a021c31e85c3310601a404880a90402186ccb49661194102a603292a700e200fc95687fb0f522844035809d010e12f42ff863d0b8601a404880a9015a21a410140ad81ce4aec61e4091845202e45ec8b312c8a5ed2034c03f012201a41778dd11db604b4505861d0ac902a601f80a907d60802054c2cd16625ed450f409d80aa18cc09e408784f62382038c0ad31fa021c31988e1019e02fcc7e80870c6602a403887b52a7a034c05882092a5255947b682172b625de404e8b30817f02a4038953d017e03dc09480672fbe2dba07bd8fd010e18cc30887b52a7a03dcab28f6d1e9206aa07bd8fd010e18cc06a8070817f63f4043863300e21ed4a9e83b7017e035413a40bf81520edcc7e80870c6601c4a9e92ad017e0edc06ac8e101a5021e06783d1015203dca9e8071019e63f431e80d501a61ed4abb8231046618443d787fb010e1f4415d8cd319ba081c10784031335021e0698331010e004207bc071019e18f406a953d2abd0356c08820b2ac9021e71c808704b1033ea9e812900e21ed4a9486d9270e5f7c0d68bdb079e2dfa05fd8fd0c22059a054c0710f6a54f405480ad025230cc0d680dd2ef254a2056c07131fa065415340a980e202ec05483d100e263f4308953d00ca4ab405f80d319ea392c73380ad01ee29a205fc07131fa18443da953d302255947b6841d041618f41a38d3d1e923dda054c7b52a7a0f946814071b1fa1844a9e822700e20a2406798fd2a7a1844113807107a20a22038c07131fa184403282270bea1ed4a9e80a90522059429d841504fa2f6a054c07100ca63f43088227034a17d43da953d255a39145698c3918f231f46378c7306621c7c47b8fe3307e31d4346868f18e101c6c7e8611044e0a1a032c19d2c8a02a4c7e86111a4e01c43198429034a1ea495680d5027a019411a8101017e35f44a140d5833a591405498fd0c22349c038863308521c1c0028001022a4c644758430815301c40ce97c3254e59143d492ad29aa59cc23a80a90c66035402a966d02790356956964500e20674be19735254e535423a828104ca30940558c1d16f22f9c033824b08aa30848dc8005148902a6c8380a901a901c60ce863d0baa539c2ef964500e2349c21481a5038a02fe62083cf18ed01c640096450c7a175431d819500e206749538219052e02fc20980b9166101c66128b79184201c4608429798b2646403140d581aa30920d6c00904e905960b28c0a827b06140d640a9b1fa02a402a8187027906b650d82b8833b06b40ce8e6107a230920d6c1ad033b067401f8bab07be59145bc419db1fa54f43da98112aca3db4999841d033a082c31e8129068e34fcad88f76835b4ab414b83fd053e0dacc7e953d0f6a184414082ab01ce2de4c8b845501a62a74470891b0eca08cc0d682bb041e488a155c3cf052d0a9ec7e863d0c2202ec08a823c853f640c14bc297007e2f5214bd53d19d62f52144d92317bd09f60ea8bd117be2f545e6829d1a9509ee04b891a84eb2fc40338b7082a31d1c0a842718d560654064416d8f8218940b640b983aa18a431180b884d3077c315862304f63a92128d5672a665ec439a967a849b065431e414d849a05347538d0b1d6509366558ae3197901460288655110508f60ca863d0ec61adc35a81e3004a00140008617148a1c1c3b08aab086108ee49084c5057a007c5188d84845f183c5ca422790d2349a112c0952bc618f210fc5d5300501963d487fb00ca4f0c678421d86b2103429e86cb009214f436641b5af1e06d210cc611066d02de39b875f2ee61c1405b4209807e034c052819d0d090816bc79984811302245ba41e78dbe1baa03dc74300f507760ee9169037641120eec1d3037e40a20ccce0b178606641f48e16833306643368e1883334a9c6f5819918ce08140ee41998332079c70a4205a54e37ac2fa8bc30c2237e4102891f125e02ec01f8e152a7a23dc0738e0301ee2222102c53b2ffe60bc0a5818b1bc20cfc63341e7a54e37ac20481dd0c22382c6a58df883bb01ac5e14199800a022c0128e031bd618a4705853d286a20bc4c581991c2e17c463d8e128333)))) (q (q (ReplayFast.packedGroup 6 0x99c06b8ce50f0e08da056c5e50bce03fa027c00f000e01d412282db26160ac49bf94cd08f620c415a4049843a3bdc0244009801e0024148930b009e0d2a004c0ad001e0abc1778245000e0ff400784bd0a7a186c05a82ad0012022c3e785eb1fc20ad205ac245097a001c1fe800f0e3e1a8ca5782c10bea523a056c00f000e175400287d106da0ab43d7871f0fd60b6c1d4863506b2161408d8143270901d6a8685d50215013e3e68009804a001c027800f055e0db43d7800900db00043f283b10bca01343b14009afde0024012876f0fd61fa431986b702b61af2027c04f0c7a179c0d4809c809f0094003804f07a60aba027c009000a0914003800f056212ec0a586410dfa013c23d806d171e0a42036c72b07fa638c4c489712a660bb2027c7f9056e1cbc1fc8b8f1262054c14840098f560022007c3d3000d0026012877f0cd201d4355943709623d943f4943d299e0e02003c00717be2e3c0038bdf009e003c5ed800d0c79001e004804f048a02b43e788a7000e2f3c23c8bb70c4a0b0c03680b517b6624459199a9130e1a342b5947b17a101b602782450f9e229c5db8007179e0b0c4be839b27722f442ef806c816b02b404587cf114e001c16180bf1bf62f5a056c009009e091416197ef062500260038bcf009e09141619285130a20b400780b517b600240568bd531464aa45e840b5858600940008bcd0bbe62c45e8404f8586003c0ed8638801f001c5e783ed009e003c5ef950d0f9a03dca668211016a08fa007c04f046602740498079001e18d42ea85e5005a014c0e08ff280db001c5e783ed0fd61fbc3e8868d10e20912007c04f0586024c04e8007179e1cac11882330bea0bd45db8ab1130a20b46fd8bd7001e065c03681e2809f018c0038bcf2e6a5f0c0278bdf0c0e18ac0b9404f87da1f349bf8b8f009e11ec1428bda800f4c2c5ef8007048a0384031829d0c5205ce214923281c34c2c5ef82c3013a05cc0708231012618d40d480790bea2f6c5db81932cb61e743cf8bd71f962f420b9c63d01c3001c122930b17be0b0c2ef8312800f4c2c5ef816f114e1efc161800517b6175431e83ed07c602ac03c8bd5000e05cc03140078fa2175411982310152070400380e10fd905ce161862331361b745e8822f0159057e3e6830e82832de417685f90bfa022208cc6230f860524b218a670a7a05cc2d4402b921600aa085c0f70c7902463008c4e80071ffc00140339a1e2f2c3ff809119ca00cc085409185ca0cec39b87ff19b61c2c04880ab0f5e2484aee8cef04261d72048c3e3052100ce08c8327185e1ffc08c8ce518021c9c6128cdb0066251c477894126aa12e419d87370522018c02b9855181e0504c7380c30a361c440484141a5664ada08cc33b05ca4accbce410b86761cdc61787c718021c9c08598f531ce5bbcbc6410b84ce19e4346875c817f022c334807504e21aac97092b3157502b65e683e90339021e08495f28103309403fc3e9040101de01f8055015a5f0c03e81a680b31c8c6f9402d8bbe00b2017c76300c62fb47648bb8805b00bc0808109020a01fc0409793046618cc39095fd2ce600b402c87cd0f9e562413f8087085207740af4059ace602fc18586d7066e0162017c17f0bbe179401781412bfa5dc40e0826280b349d4475973f02161af40c0402f8bbe014c0bf95fd2ce6046401781cd00b100be2ef86332bfa00bc2f2805302fe4b94b39811904b608843908337063a0e1c0cd81bd00ee1f3c0be8abb0d7a2faa1c3c387114a400464b425b8e42141436b825b192e5ce20f5d17b22aa07ac86243878d7a2fb20c0c181029d0c7600b975a80e701cc512831c870744a40fc907c811b0cfc046437d84660aea1bbc20906b2088a0a6c06705d9005600a814c82b300540ac414f802a053a077c01501dd0dc600a8b1284930054124436f802a50ea09ac015026904fe00a813e864b0054192434b802a0d2a1b6c0151e41030600a80c086d3005446e4363802a2c72191c015064502be00a80ae802f005400b42e9802a0ba2066c01501990d7600a857686b7005435441c9802a07221abc0151b9d0d5600a88f8869f0054cbe434d802a417219fc01528a50cde00a940e864300544eb431f802a379a18cc0151c1d0c5600a8e08861b00546bf4307802a3292181c0151aed0bf600a8e3c85f7005464942f3802a314a178c01518d50bbe00a8c2285db00545c042db802a2f22163c01518310b0e00a8bdc8583005460642b5802a30b2158c01517fd0abe00a8bee855b005461842ab802a2762153c01519550a7e00a8e5e852f005464e4293802a32f2148c01518690a2600a8d50850f00546fa427d802a388213dc015196909d600a8cb884cb00546b6424b802a3b9a11ec0151ce5089e00a8ee28447005470e4219802a3ac210bc0151b15083e00a8eb2841b005477f4209802a39ba101c0151d4d080600a8ef0838b005477641b9802a3bea0d6c01518b506ae00a8c84833f00546f7419d802a38ba0cac015188d059e00a8cf282cb0054657414b802a30a209ec0151cc904b600a8dfc82570054766411b802a185a08ac0f527e103ee00a80ab1e422c4cac083b881e3429c078922a81ef03a42ea94cd288a1f54be180f7312e01f4a5294dc81ef5f0cb3a989681d3175410782330b75039e8bc927503e6430a067c0151ad6) (ReplayFast.packedGroup 6 0x1d8c3988135018500e61b4820e805f17543f285e5008a1d8c3ee8039005a18cc0c3828b011202f4065806b06e204a41d88a59083a05c42b685050d7a00ba065d3fd00a902f6044802d030e00f4b9a93fd0769022600480d31a2210a201cc03900db04241548052807300e40448762807301b417b802d017a032c8db910500220a3c01c922b01fa3f4c3f187dd0fca05ec33792352292129c0238163006e0f7c19a40bd80da54340168633030e072402a97c32e6a3b2c04e817103ce4c741af87dd0fca177c27c8671017a077c27082d480db54340168633030e66b406b81c900aa5f0cb9a81710fca01b427c80c500223c3409884190eb1035ecd6863301960044918808b0249032ea8681748187007c17640b580660a4a059c01f032900ae176802b001102b61768df30011029e1af8121039a0d140d740a18b9e18f204cc0890d6e1ad435580250efe177c0658ca702123ed4bad80192db21fc2044c7e5000102067d582a680df007c149836f060e01bc031849d054d01e61f0806280df018c1f482fa80bf04042dd405d8f561ebc31e82b92e6a5f0c1da8f9c80672e3c9bf834d054e2e3c13a833d0c7a4c2c17d8075060e533413d84790c3200cc0b281b30f561ac4af8805d008a47ea019c97b32b100a616e82e101650086103837c803f02b41f183e901ca007c03183e700420f4c03c80330792082c089400380521f44001403387d2007c03180ad07ce0f8c072802108425f7c23d82bf05920b2c5bc8b8304be1cb45bb8f4131460222010d7df08f64a045c994f71be60b2c0c58b79028202c412f83ff16ee2b2401e8b82803f07541f483d307c602b407280790ffe0f9c00f80210bea050449094c91686062c1fa8c1d033217e45608c070e22177c609823b0f92187429e814917f212fc5a099731856031cc42847a8043007c05681d52f360fa41e983e301ca01e43d787ff00421f34c428a5908f6661c9858537080a00cc4908b430316048c60e819917f2068c25f80c70c420264cb9806f0292076c31c8c12806702b41f483d307c6039403c9885171e04a2010c1d507d20f4c1f180ad01ca01e41f38e1f031600cc5bc80b11706188c20180208067075470f818b29922d0c1fa8c1d0332660c61540218f864de200fc1d507d20f4c1f180ad01ca01e43ff83e70f3a008400f805f1706387c04094c9031610b46fd803312ea30cc9c08a870bda300460d8ce50e222fc497e8c0e80bf007c3ce86fb0c9e02b40ea979b07d20f4c1f180e500f21ebc3ff87cd310a2964cc3930b0142017c49081230346026403781db0c724b34511406fa69e4c2ca8697352f8603dc56298010916554c70395092a3d017e98583e3015a0fa407287cd14b214dc1f38b7932ae2dca00fc0210c9e02b40ea979b07d20f4c1f180e500f20f9c0a089212992007c3e6988514b24d3c045930b00ea554c02f951f07665e54b9799b9046a032a00fc9210bea5e6c3ff808130b610b42fe8c0f17e2177c38b82bd003e095c17f833900b604da010c79d0df602b40ea979b07d20f4c1f180e500f21ffc1f3880f0812387c010936d0bea0504037871104be0cdc04c80a71b0901be1f383e908121e7437d802126da050405683e301ca203c526806f011603fa037c3e90c9e10240109369131224ec05a879d0df64db405683d307c6039403c81d5101e387c0c5806f178254bc21c808b00ca3082037c1d5101e0fa41e983e3015a039403c83e702825324216840926d226249dc994f130e4ef445987250f7e387c0c587ff314614f45a0806f2a5e052421b822d074a09b408c406f81ae03b2010c0ad07d20f4c1f180e500f207544078e1f031610243ce86fb0f5e0f9c061806f149a38aca8a8141299210b4010952f17822f1407698a30f9e1cf45de8311036901be05683e907a60f8c072807903aa203c70f84090c9e5e6c3d787ff07ce164c38887d104be0384590806f0132029c216978d00421f0c407879d0df60754a8a83bd04d22c42061c409101e1e7437d81d507d20f4c1f180ad01ca01e41f380c301c21f0c0109515077a015c522862316224ed46104021901e5e6c3ff81410116532421680ff0e221f4419b835514b21cf401040ff849e305a070c40907d20f4c1f180ad01ca01e43ff8bc1177e188c38885911779030e115822d086e02b41f483d307c6039403c81d5101e387c0c584090f3a1bec32787ff07ce1f0431489772a2a26244c38141127622cc9de94c9016a10b417b80c3178203b429e8b4101af33945dd40c382920e8c1d287790b52169424d827311220a34bd140bf845605140ff40b589d6271a056c3e9001102163e786a705421f9a010c5490042043a034c6f50de6052a027c6410c86052c44d82b4801f021403e85db04b10026007800700120094156804f05220db438f87af00d209142ea87d10fd60b6c1d483590b0a18f40a1837d00c606942148ecb03e101a60078009004a0ab4027829101be261c459898925f2001c1b687af07fa164c3e082db015a11ec213832f02b20d8465b8fd30022062c034826701865574aef82b50f9e34140f882d100c6011410d40ad801e001c0048025009e0db41568291013a037c4c493b90f5e0ff405680b5029602fc1589959056a1f3c32287af0fd60ecc07f40bf99ca5fd42148fd2816b113433f825d0d1a0ad459199910562)) (q (ReplayFast.packedGroup 6 0x18f203bd93731860d02037cdff2f9e05fc52e4065807a0022031c7cd007a02a202dc17900a901060c380548053009c02d802900c6109c1af80410ffe029c37a83f501c6004419680b12c522614416806517d20d0c388830080cb01dc0a84063804e107404e40298052016c1fa87af004e018c046841d02ce0c7c37c83310f8658a4211898d0d1a231c13b8029004e016c03180770299018e11e841d01c5016e01e809c80670bdc04c8284804f007c0134029876e0272013c0b505e21f0c0198403004e00a414b805b004a06ac153814f2275016e01380048053009c0128063064603341af8063004e1ffc0d580b50e22039c183827b0e4a0202013c02700f206b2013c0cd0ffe0d7c013802900661c44037830700c602d438f82a71f5606ac672813e805302d417887c308064c9c4c4892f127602940b286f3019a0a5c03280b304f600a4346888900b502ce379965f0d1e016e05989f711da091c95b81aa8053009c066835f014a00cc0148e1e804f0334019842d05e637cc013819480531ffc3e787af02460d7c3cc873d2fc609e402d8a4f005228f2032c0cd06be00cc05a82f10f86100c05281650de60ca4032842304f61a340778df328ca029a077c42d062e055a052c0cd01de018a01ec747007902663a380a4810f1d1c043405d8e8e0172007c099001d03c6126800e811b1d1c04640ed8e8e600205bc0b7001d022e045800e817702ec00740eb8206003a000c001001d0326064800e81cf3dac00740e58e8e0d2a071c74702610096012800e800b001400740e1aa66003a00cc019001d036e3be800e81af0d2400740d1b142003a067cae1001d032e33b800e818f1a6c00740c5971e003a05ec7472da502b6450800e81534c7c00740a78e8e0d1a048c33b001d01263b1800e8083024423d804900824ca40e44091809201dc23d4049800a010600f8041007a0234024847a807b2464048930b003e029c18680a704ca11ec407803d016a0a24310822915e2063c4918877148601d41814091a616029c407803d123201d40af835b019e02a404880b4815302a400f830c815318040c784bf0c420c0c0978e1a814f0bdc007833d065e0044052c0870c79019637980648143187c5a0409b86ba0dc2049c791053501de05281c88093000c0e44031823a0282017c5d50fa2238411980a9046d003e00f800f013600c415685d50fa201da007c03100ea083411184030f8617543e880930f5e003c556868d005e08640b782ad03720d8c3cd8989277250144b3867907a2085c23b8267041217044b6402f806217543e887af0fd60ea403a820d0446100c3e181c531d2261c4c288b326aa00bc1d18143055a071401883f1009100be11181c500621de41bb85670ffe0ab42fa8283005d026e47080308127071401880930432187c03a820c81270714049820d0c4609d401885d511c25934118837d055a01541598d9904b1024ea228030809327040954031844601240188275012600f41064093901e00c413a81c90559012610483d1001100c60ea804900620832024c1c5044e18a4156818f04523ce4b2188730d8e0572018d30b0f9a086411380c504ea0714313950d07ea052429e84bf0062107c10b82ad018e063ccb940318fee05243e48049041100ae163814905b5004e2a983850155001e0098007003e00245c980930056441404d837101ca53240b583730f0a1e343cb82a30062483ca0b866304aa05dcae69223245a1574160409b865229746f997ab150666b40904093a9ee03ea015c0130012001c194802b241e10dc8c999371be65eac0538a82805700ac0098009003e24dc4c097af29920bb2015c0130012001c08382f9017a0f1c1e180e514620d9c0b5949705a5004e003802b020e004c8c981b10386072c21b916d220a48c4907980d0c1e56ea009c02b000e3f4c009818702fe06140bc922d220a06dc907914903a2630c6808a31246213d407891b72456488c252855d0265004e003802b020e015405e809d05c6004c0db80db3065004e00f802b000e041c02a80bd07a25f3c919950d069e0a7c30f82fd013a0b7c0e48fd31e160a6c8b68239037e0c7c453923133262014173809b13122cec3a194db277208240099785027900ae8248183038e06ec0e9919322da48c40bf979314662094b7296070a9a4524911922d214e48cc0b4922b0b3203aa003c01f0022024c2179193030a001c015805503060dfc175809d25025eac3be833e80570044003904905ae024c00f80ad0055030e313824a800f001c2179193020a024c008801f1fa6543419580bd001202741a783d124660a7c30f82fd018608241978fc90025030e07182510eed02f617c9280800f024c2179193030a01540558093085e464c0c28055079a0f7c00381d90185024e068920e80db2cdc6658d731221008e3488023270d01ae13581e50a45014691990c503ee4552022c0f72a1900be19285fb0c0204aa016c633030e00bc022806d00a201acb9a8ecb019a05c47088d85012600b43988008812709240d280e680d7011402882330382024a028c5d32f86005c0044045805e01b400d402f830e00bc15287dd0fca17542ef85e500a601140f181010ec601ac985833d26fe15fc05e8bfd024a014205ed45b0dc601541bd830b039e4b3a035c7e50bca011401782a5030e05c42ea802d0c66) (q (ReplayFast.packedGroup 6 0x99c00980150322229c6ed8e3f0806664200ac04500fe01c41018281105637c2009d17722e6435c44b916e8023001c01d80d3001601140f48233001218cc06087af245a48ac919837d04b2010c55680870566046c25984af08a2134491185b5244d002e00380d50075001e3ff800b000e009c0068225053203ca003c00b000e18f2005c03d0016075401f8059039200a400887d10481004601e800b00420722005c00b00aa01f404b800d012a009c01e87ff0012004405782bb017203b416780bd002601dc1a08317193d004600d809a80170034bc780952f865cd401380090c6600f43ff87af06be002c01b842d14ba01bc95e8f190036018413087db0d3a197c227807b1f2200e2005cecb14b9002631d86350012001c013400983aa5cd4be181a10e61001e2ea80168007007c052829100060bbc002808b058e1f0429e8009313a001c15880cb0295001e00f82ef000600941578007004e0294148862301160014163853d286a20bc4c587c106420aac40c879b0d920ad434c80e7058100260038027003e0294148841905b5001e0048003000a007c177800b06be0294148800705da000c16387c10c360044201801508f6260c133826f015a0ad200ac01f05de0b1c29e80a50522186c3e0800700065ee420e818b01420ac406880230b82037406b852124520abc13c904726261bb2008c01f05b5002e055801f000e0f7c1764007803e0bbc001808b003e000c0628291000a009416382af0f8214f430d9435105e262ccbf80e108f5000e00f8003001200f400a8007083a054415f847b07ea07543ff82ab06420b1c14882db0f82037c1978989130e26144c6892f277a231c005871700220ad496b8fb7056201a40a5862502da5f9c32086970d2a14b43468033021a0bbc2e182c102724e843d18461072210f2008c009007a0a4406f89871166005400382db083a054423d88d10eea052c5a180aa8017000c004803d05220054003841d08f60b1c157803305de177c47b82c0800f0054004803d0016007c148871f01be26244978011000e0ba4bf3874f14fa11ea008c003003e0b1c177853d001200f4148814d1be602ac06f89870f821fd400582b1097e2c8c12982b503160f141a88fb70099001e004803d003e0a440a687ff19ca11ec20380068017007c3468003001200f41638291029a1f0403380df1be6261c05588b30016506416c82db01060a942e28403236a55048db8011028e0ccc19793d6802b000c004803d004e007c1638291029a037c4c388b3002a37cc02340158006002401e801f0522037c4c388b3004e0b1c0238009007a10b40018009076e00f400f829100ce0dac0a683f31186009c163862901be262c43a84091242062c05f8b43029601a44c388b3131224bc3e08321002a00ac521822d087210dc50983a50d2a012a005c009299251940a84003803e0194148871f0baa0534004800b000618f4055837d05b60d4c1d58d708017037c4c293550baa00cc23d80090ffe0534027800b19ca285c08d404f804e102406f898526aa261c00487ff029a0bbc07282b100a20b04c04818b05b61f0c49080ab05b622cc027954080a3183c141404f85b60d4c1b5802730122a2c0eb804f06ea3e32005c2ef057e1ffc67282af00160b04c02818b001a5ee420e92d12f220364121404d9e76052a009c0c1172664dca3294c9014e66b40d788b1018a00fc0c48012808f02acaa882da80730d0400f8038806f01444d090a703f2452200ac037004e00543a1801f04fa011c3118318808f009c01b827d0812656c4c2935505b6009c1e883e5063e02c4674819f06120c6200ac01f006e009c13e801505b60a1c18c840932b60f440c784bf130a0c7c0069233200a094c9aa83bf062a0fc4388812c807706940064037803e031401e831f07a20b6a01ac093043d00360238027006a07bc03c800d009a020466582b3166e040411a803b144e18cc052805f006d01360138047006a07bc0f99075011a009c023803503de07cc83a8079008a015c01a400db09a013401a8047006e003431a404d808e00d40628005006f009c52680b9031e01fa01ac079006a05e4a8197c32e6a05c41b28079006a05e4be78011006e01340029574809b0cbc23d82c529ba047c1e44037801201e401a95032f8605e4b9a817106c900d601a8027008e45540f69232806b00d40f58026806b01e40408ccb166e0d9403c97350146011c03c80811996040411a803b011e01347658b371eba29542e180110fde44748aa8111243a0a5407a80350b8649ac88e84a52d86045401b854d059a01aa026c0792e6a5f0c040802724e2014c2ea804d0202016c3ec87df153e07aa02dc5150091011e8bd8079004e011c02d80452aea0e0a02dc047004e015c1c1403980720da4061405780f25cd404081792aea33c418285d5000a50843d7805d0c6a046c02d951100ad011e03c97350102332c08082b3166e3b2c11a8161030e018c0138099013e028c023409f804e44a404c9167072e10b418d916280c7018c6884047a2ee0044894902f22ce45d486b8599008e21f414a809e814b018c0044099933e45b2046d57500f1020696187ff0ffa009c0408fcf1eea10240c6408180f2009c04081f503e607bc7a682b31e49020603c80271ed207ec0fe8f4705663c7203cc8e100f203e40134079a9ce) (ReplayFast.packedGroup 4 0xc0038001018a0012000c00d0ffe002c003800904160efc1e08001018a10b4007801101361ebc52e9663022e05fc09d8b37016e03ac1bc8575018d004600580090416001c0628012801f003400580090416001c062842d00de024404d400980120424008800b001a1ffc00380bb01160094be797352f86630c0c38fb50192006400797e10236049a004c00100220034005800700920024067801506be37cc102838a802b001c06d8001001a010445a83c2800300b400380008023002c08b817f02760034c9b835f0ffe1c4400b800b02fe02540139607006d0016002800701e1001600380bb0016001408b9569000a540c01380070116288a002c00b000e003405d80250116001401392cd002238140f097b5002703842164011800e02ec3ff8ccb1c09003600580090349002e00680098176001e00480072a065a1c018942e8013007c1f280070012002c00885d50f721f444e0980d042900463ff8017029e009c006806d22aa0d5c079801b00de64da005c03b01a62a7401a400980ea543401e8088800f001c01d80d3001603a400880070076034c005804504660024319964f0b2603043d7837d04b200bc3e88043155a02541598155010a046c3468073095e13442db8547013a08fc264801d2f3e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35894 : (runProg 6 (evenMask 217) (s35894,get4 s35894 0) p35894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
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
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h64 h78 h91 h96 h104 h109 h111 h112 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u94 := (R u30 Z1500 30)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35894 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3158,(R (R Z6700 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z729,Z4124,(R (R Z7675 u104 104) u111 111),Z729⟩,⟨(R u32 Z1559 32),(R Z4858 u78 78),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2358,(R (R Z5473 u91 91) u109 109),Z2358,Z2358⟩⟩,⟨⟨(R u68 Z170 68),Z3475,Z6937,(R u68 Z170 68)⟩,⟨(R Z968 u91 91),(R Z4336 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1796,Z4978,Z1796,Z1796⟩,⟨Z2658,Z5671,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z365 68),Z3713,(R (R Z7127 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1146,Z4586,Z1146,Z1146⟩,⟨(R Z1974 u104 104),Z5136,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2761 53),Z5958,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3880,(R Z7420 u111 111),(R u68 Z586 68)⟩,⟨Z1329,(R Z4766 u78 78),Z1329,Z1329⟩,⟨Z2180,(R Z5291 u109 109),Z2180,Z2180⟩,⟨(R u121 Z2932 121),Z6322,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3260 u111 111) u128 128),Z6749,(R u65 Z25 65)⟩,⟨(R Z755 u111 111),Z4170,(R Z7773 u111 111),(R Z755 u111 111)⟩,⟨Z1595,(R (R Z4879 u78 78) u109 109),Z1595,Z1595⟩,⟨Z2416,(R Z5508 u91 91),Z2416,Z2416⟩⟩,⟨⟨(R u65 Z213 65),Z3539,(R (R Z6991 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u68 Z1006 68),Z4380,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),Z5023,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2697 124),Z5723,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u65 Z428 65),Z3739,Z7173,(R u65 Z428 65)⟩,⟨Z1178,Z4674,Z1178,Z1178⟩,⟨(R (R Z2025 u104 104) u111 111),Z5161,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u53 Z2809 53),Z6054,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z646 u78 78),(R Z3986 u78 78),(R (R (R Z7478 u64 64) u104 104) u128 128),(R Z646 u78 78)⟩,⟨Z1363,(R Z4785 u78 78),Z1363,Z1363⟩,⟨Z2208,Z5354,Z2208,Z2208⟩,⟨(R u57 Z2953 57),(R (R Z6400 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3372,Z6825,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z849 65),Z4230,(R Z7806 u104 104),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R Z4913 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5542,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z280 u78 78),Z3596,(R Z7031 u111 111),(R Z280 u78 78)⟩,⟨(R u117 Z1059 117),Z4477,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1888 53),Z5061,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2725 53),(R Z5764 u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z492 u78 78),Z3786,(R (R Z7237 u64 64) u128 128),(R Z492 u78 78)⟩,⟨Z1221,Z4717,Z1221,Z1221⟩,⟨(R u121 Z2112 121),Z5194,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u117 Z2847 117),(R (R Z6166 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z663,(R (R Z4017 u78 78) u109 109),Z7567,Z663⟩,⟨Z1487,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1487,Z1487⟩,⟨(R Z2241 u111 111),Z5384,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3011 57),(R (R Z6492 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3424,(R (R Z6900 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z913,Z4290,(R (R Z7832 u64 64) u128 128),Z913⟩,⟨Z1744,(R Z4956 u91 91),Z1744,Z1744⟩,⟨Z2601,(R Z5565 u109 109),Z2601,Z2601⟩⟩,⟨⟨Z329,Z3672,(R Z7079 u111 111),Z329⟩,⟨Z1108,Z4532,Z1108,Z1108⟩,⟨Z1942,(R Z5098 u91 91),Z1942,Z1942⟩,⟨(R u117 Z2744 117),Z5810,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z546,Z3833,(R (R Z7306 u64 64) u128 128),Z546⟩,⟨(R u121 Z1270 121),(R Z4746 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2154,Z5231,Z2154,Z2154⟩,⟨(R (R Z2909 u104 104) u128 128),Z6238,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z711,(R Z4047 u78 78),(R (R Z7629 u64 64) u128 128),Z711⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z4838 u78 78),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u112 Z2281 112),(R Z5425 u91 91),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u124 Z3093 124),Z6646,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3207 u94 94) u128 128),Z6713,(R u1 Z9 1)⟩,⟨Z733,Z4134,(R (R (R Z7686 u64 64) u111 111) u128 128),Z733⟩,⟨(R u32 Z1563 32),(R Z4863 u78 78),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2368,(R Z5479 u91 91),Z2368,Z2368⟩⟩,⟨⟨(R u68 Z174 68),Z3493,(R (R Z6945 u64 64) u128 128),(R u68 Z174 68)⟩,⟨(R u4 Z976 4),(R Z4346 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1808,Z5002,Z1808,Z1808⟩,⟨Z2663,(R Z5686 u109 109),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z377 68),Z3721,Z7148,(R u68 Z377 68)⟩,⟨Z1154,Z4614,Z1154,Z1154⟩,⟨Z1981,(R Z5140 u109 109),Z1981,Z1981⟩,⟨(R u117 Z2782 117),Z6002,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3884,(R (R Z7433 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R Z1337 u94 94),(R Z4770 u78 78),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2184,Z5306,Z2184,Z2184⟩,⟨(R u121 Z2936 121),(R Z6338 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3319,Z6770,(R u65 Z29 65)⟩,⟨(R u32 Z761 32),Z4182,(R (R Z7784 u104 104) u111 111),(R u32 Z761 32)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z4892 u78 78),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2420,(R Z5524 u109 109),Z2420,Z2420⟩⟩,⟨⟨Z225,Z3563,Z7009,Z225⟩,⟨(R u68 Z1013 68),(R Z4392 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1838 4),(R Z5032 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2701 124),(R Z5731 u109 109),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨Z440,Z3750,(R (R Z7187 u64 64) u128 128),Z440⟩,⟨Z1182,Z4688,Z1182,Z1182⟩,⟨(R Z2029 u111 111),(R Z5168 u109 109),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2819 53),Z6086,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z3994 u78 78),(R (R Z7500 u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨Z1394,(R Z4790 u78 78),Z1394,Z1394⟩,⟨Z2215,Z5362,Z2215,Z2215⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6426 u104 104),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3380,(R (R Z6855 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z877,Z4248,(R (R Z7814 u64 64) u128 128),Z877⟩,⟨(R u65 Z1694 65),Z4920,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5549,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z302,Z3620,Z7038,Z302⟩,⟨(R u117 Z1067 117),Z4490,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z5067,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),Z5781,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z512,Z3792,(R (R Z7264 u64 64) u128 128),Z512⟩,⟨Z1231,Z4732,Z1231,Z1231⟩,⟨(R u121 Z2125 121),(R Z5208 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2865,Z6174,Z2865,Z2865⟩⟩,⟨⟨Z667,(R Z4028 u78 78),Z7576,Z667⟩,⟨(R Z1498 u94 94),(R (R Z4811 u78 78) u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2266 u60 60),(R Z5393 u109 109),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3015 57),(R (R Z6532 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3430,Z6905,(R u4 Z158 4)⟩,⟨Z919,Z4298,(R (R (R Z7839 u64 64) u104 104) u128 128),Z919⟩,⟨Z1752,(R Z4962 u91 91),Z1752,Z1752⟩,⟨Z2607,Z5577,Z2607,Z2607⟩⟩,⟨⟨Z334,Z3682,Z7087,Z334⟩,⟨Z1121,Z4548,Z1121,Z1121⟩,⟨Z1948,Z5106,Z1948,Z1948⟩,⟨(R u117 Z2749 117),(R Z5826 u109 109),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3840,Z7366,(R u4 Z555 4)⟩,⟨(R Z1282 u91 91),(R Z4751 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2161,Z5256,Z2161,Z2161⟩,⟨(R u57 Z2915 57),Z6260,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z715,Z4080,Z7641,Z715⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z4843 u78 78),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨Z2299,(R Z5430 u91 91),Z2299,Z2299⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6658 u104 104),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3232 u64 64),(R (R Z6730 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z739,Z4149,Z7708,Z739⟩,⟨Z1567,(R (R Z4868 u78 78) u109 109),Z1567,Z1567⟩,⟨(R u112 Z2386 112),(R (R Z5487 u91 91) u109 109),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u1 Z181 1),Z3501,(R Z6968 u111 111),(R u1 Z181 1)⟩,⟨(R u4 Z984 4),(R Z4354 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1816,Z5008,Z1816,Z1816⟩,⟨Z2670,Z5707,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z392 1),Z3727,(R (R Z7160 u104 104) u111 111),(R u1 Z392 1)⟩,⟨Z1160,Z4620,Z1160,Z1160⟩,⟨Z1986,Z5147,Z1986,Z1986⟩,⟨(R u117 Z2786 117),(R Z6018 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z609,(R Z3976 u78 78),(R Z7458 u111 111),Z609⟩,⟨Z1344,(R Z4775 u78 78),Z1344,Z1344⟩,⟨Z2188,(R Z5317 u91 91),Z2188,Z2188⟩,⟨(R u121 Z2940 121),(R (R Z6348 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3339,Z6781,(R u65 Z33 65)⟩,⟨(R u112 Z791 112),(R Z4194 u91 91),(R (R Z7793 u64 64) u128 128),(R u112 Z791 112)⟩,⟨(R u32 Z1611 32),(R Z4899 u78 78),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2426 u48 48),Z5531,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨Z250,Z3574,Z7017,Z250⟩,⟨(R u53 Z1027 53),Z4404,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),Z5046,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2706 124),Z5748,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z462,Z3757,(R Z7196 u104 104),Z462⟩,⟨(R u32 Z1197 32),Z4701,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2053,Z5179,Z2053,Z2053⟩,⟨(R u117 Z2833 117),Z6106,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4004 u78 78),Z7514,(R u30 Z655 30)⟩,⟨(R u124 Z1435 124),(R Z4795 u78 78),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2225,Z5371,Z2225,Z2225⟩,⟨(R u121 Z2977 121),(R (R Z6448 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3386,(R (R (R Z6873 u64 64) u104 104) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z895,Z4258,(R (R Z7820 u104 104) u111 111),Z895⟩,⟨Z1706,Z4933,Z1706,Z1706⟩,⟨Z2576,Z5554,Z2576,Z2576⟩⟩,⟨⟨Z309,Z3637,(R (R Z7052 u64 64) u128 128),Z309⟩,⟨(R u30 Z1084 30),Z4506,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1924,Z5079,Z1924,Z1924⟩,⟨(R u53 Z2736 53),Z5788,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z518,Z3806,(R (R (R Z7282 u64 64) u104 104) u128 128),Z518⟩,⟨Z1235,(R (R Z4736 u78 78) u91 91),Z1235,Z1235⟩,⟨Z2141,(R Z5220 u91 91),Z2141,Z2141⟩,⟨(R Z2883 u64 64),(R Z6210 u104 104),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u30 Z671 30),(R Z4033 u78 78),(R Z7602 u111 111),(R u30 Z671 30)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z4816 u78 78),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R u124 Z2271 124),Z5407,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z6598 u64 64) u128 128),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3460,Z6913,(R u68 Z162 68)⟩,⟨Z938,Z4310,(R (R (R Z7847 u64 64) u111 111) u128 128),Z938⟩,⟨Z1762,Z4968,Z1762,Z1762⟩,⟨Z2611,Z5583,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z341 4),Z3689,(R (R Z7094 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R Z1126 u94 94),Z4565,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1959,Z5111,Z1959,Z1959⟩,⟨Z2753,(R Z5837 u109 109),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z563 4),Z3866,(R Z7380 u111 111),(R u4 Z563 4)⟩,⟨(R u30 Z1299 30),(R Z4756 u78 78),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2167,Z5275,Z2167,Z2167⟩,⟨(R u57 Z2920 57),Z6278,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z719,(R Z4092 u109 109),(R (R Z7659 u64 64) u128 128),Z719⟩,⟨(R u30 Z1520 30),(R Z4848 u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2320,(R (R Z5456 u91 91) u109 109),Z2320,Z2320⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R (R Z6672 u64 64) u104 104) u128 128),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3237,Z6736,(R u65 Z21 65)⟩,⟨Z748,(R Z4158 u109 109),(R Z7727 u111 111),Z748⟩,⟨Z1572,(R Z4874 u78 78),Z1572,Z1572⟩,⟨Z2412,(R Z5498 u91 91),Z2412,Z2412⟩⟩,⟨⟨(R u65 Z206 65),Z3522,(R Z6976 u104 104),(R u65 Z206 65)⟩,⟨(R u4 Z990 4),(R Z4362 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1825 4),(R Z5013 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2691 u60 60),Z5716,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z421 65),Z3733,(R Z7167 u111 111),(R u65 Z421 65)⟩,⟨Z1165,(R Z4641 u109 109),Z1165,Z1165⟩,⟨Z2001,Z5153,Z2001,Z2001⟩,⟨Z2805,Z6034,Z2805,Z2805⟩⟩,⟨⟨Z622,(R Z3980 u78 78),(R Z7468 u104 104),Z622⟩,⟨Z1352,(R Z4780 u78 78),Z1352,Z1352⟩,⟨Z2196,Z5335,Z2196,Z2196⟩,⟨(R u121 Z2945 121),(R Z6378 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3353,(R (R Z6792 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u1 Z817 1),Z4209,(R Z7800 u111 111),(R u1 Z817 1)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z4907,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z5537,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩⟩,⟨⟨Z270,Z3586,(R Z7023 u104 104),Z270⟩,⟨Z1044,Z4416,Z1044,Z1044⟩,⟨Z1871,Z5052,Z1871,Z1871⟩,⟨Z2715,Z5759,Z2715,Z2715⟩⟩,⟨⟨(R Z487 u78 78),Z3778,(R (R Z7226 u64 64) u128 128),(R Z487 u78 78)⟩,⟨Z1211,Z4708,Z1211,Z1211⟩,⟨(R u57 Z2086 57),Z5186,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2843 117),(R Z6146 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z659,(R Z4010 u78 78),(R Z7543 u111 111),Z659⟩,⟨(R u30 Z1450 30),(R (R Z4801 u78 78) u91 91),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2237 u111 111),Z5378,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2981 121),(R Z6481 u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3415,(R (R (R Z6882 u64 64) u111 111) u128 128),(R u4 Z148 4)⟩,⟨Z903,Z4274,(R (R Z7826 u64 64) u128 128),Z903⟩,⟨Z1735,(R Z4944 u109 109),Z1735,Z1735⟩,⟨Z2584,(R Z5560 u109 109),Z2584,Z2584⟩⟩,⟨⟨Z322,Z3645,Z7070,Z322⟩,⟨(R u30 Z1093 30),Z4516,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1935,Z5086,Z1935,Z1935⟩,⟨(R u117 Z2740 117),Z5805,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z541,Z3828,Z7295,Z541⟩,⟨(R u57 Z1248 57),(R Z4741 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2148,Z5225,Z2148,Z2148⟩,⟨Z2898,(R Z6224 u111 111),Z2898,Z2898⟩⟩,⟨⟨Z707,(R Z4043 u78 78),(R (R Z7617 u64 64) u128 128),Z707⟩,⟨(R u30 Z1508 30),(R Z4821 u78 78),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u124 Z2276 124),Z5417,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3086 124),(R Z6630 u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3469,Z6920,(R u68 Z166 68)⟩,⟨Z956,(R Z4322 u91 91),(R (R (R Z7852 u64 64) u111 111) u128 128),Z956⟩,⟨Z1782,Z4973,Z1782,Z1782⟩,⟨Z2635,Z5657,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z351 4),Z3696,Z7119,(R u4 Z351 4)⟩,⟨Z1130,Z4570,Z1130,Z1130⟩,⟨Z1970,Z5128,Z1970,Z1970⟩,⟨(R u53 Z2757 53),Z5862,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3875,(R (R Z7394 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1312,(R (R Z4760 u78 78) u109 109),Z1312,Z1312⟩,⟨Z2175,Z5284,Z2175,Z2175⟩,⟨(R u57 Z2928 57),(R (R Z6292 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z723,Z4116,(R Z7667 u104 104),Z723⟩,⟨(R u32 Z1555 32),(R Z4853 u78 78),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2354,(R Z5467 u91 91),Z2354,Z2354⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6688 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3179 u64 64),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u1 Z5 1)⟩,⟨Z730,Z4126,(R (R (R Z7677 u64 64) u104 104) u128 128),Z730⟩,⟨(R u32 Z1560 32),(R Z4859 u78 78),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2365,(R Z5475 u91 91),Z2365,Z2365⟩⟩,⟨⟨(R u68 Z171 68),Z3488,(R Z6940 u104 104),(R u68 Z171 68)⟩,⟨(R Z969 u91 91),(R (R Z4338 u91 91) u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1797,(R Z4994 u109 109),Z1797,Z1797⟩,⟨Z2659,Z5678,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z366 68),Z3716,(R Z7142 u111 111),(R u68 Z366 68)⟩,⟨Z1150,(R Z4590 u109 109),Z1150,Z1150⟩,⟨Z1975,Z5137,Z1975,Z1975⟩,⟨(R u53 Z2763 53),Z5966,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3881,Z7425,(R u68 Z587 68)⟩,⟨Z1330,(R Z4767 u78 78),Z1330,Z1330⟩,⟨Z2181,Z5301,Z2181,Z2181⟩,⟨(R u121 Z2933 121),(R Z6326 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3261 u111 111) u128 128),Z6752,(R u65 Z26 65)⟩,⟨(R Z756 u111 111),Z4173,(R (R Z7775 u64 64) u128 128),(R Z756 u111 111)⟩,⟨Z1599,(R (R Z4881 u78 78) u109 109),Z1599,Z1599⟩,⟨Z2417,Z5521,Z2417,Z2417⟩⟩,⟨⟨(R u65 Z214 65),Z3540,Z7005,(R u65 Z214 65)⟩,⟨(R u68 Z1008 68),Z4382,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),Z5025,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2698,Z5724,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z430 65),Z3741,Z7176,(R u65 Z430 65)⟩,⟨Z1179,Z4678,Z1179,Z1179⟩,⟨(R Z2026 u104 104),Z5163,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2810 53),Z6066,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z3988 u78 78),(R (R Z7485 u64 64) u128 128),(R (R Z647 u78 78) u109 109)⟩,⟨Z1364,(R Z4787 u78 78),Z1364,Z1364⟩,⟨Z2210,(R Z5355 u109 109),Z2210,Z2210⟩,⟨(R u57 Z2954 57),Z6406,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3373,(R (R Z6828 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z851 65),Z4238,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u65 Z851 65)⟩,⟨Z1680,Z4915,Z1680,Z1680⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5543 u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z281,Z3601,(R (R Z7033 u64 64) u128 128),Z281⟩,⟨(R u117 Z1062 117),Z4478,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1891 53),Z5063,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2726 53),(R Z5766 u109 109),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z493,Z3787,(R (R Z7247 u64 64) u128 128),Z493⟩,⟨Z1224,Z4718,Z1224,Z1224⟩,⟨(R u121 Z2117 121),Z5199,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2848 117),(R (R Z6168 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4018 u78 78) u109 109),(R Z7572 u104 104),(R u30 Z664 30)⟩,⟨(R Z1495 u94 94),(R (R Z4807 u78 78) u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2242,Z5386,Z2242,Z2242⟩,⟨(R u57 Z3012 57),Z6498,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3425,Z6901,(R u4 Z153 4)⟩,⟨Z914,Z4291,(R (R Z7834 u104 104) u111 111),Z914⟩,⟨Z1746,(R Z4957 u91 91),Z1746,Z1746⟩,⟨Z2602,Z5572,Z2602,Z2602⟩⟩,⟨⟨Z330,Z3674,(R (R Z7081 u64 64) u128 128),Z330⟩,⟨Z1114,Z4537,Z1114,Z1114⟩,⟨Z1945,(R Z5100 u91 91),Z1945,Z1945⟩,⟨(R u117 Z2745 117),Z5812,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3835,(R (R Z7331 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R u121 Z1271 121),(R Z4747 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2157,Z5233,Z2157,Z2157⟩,⟨(R (R Z2910 u104 104) u128 128),Z6242,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z712,(R Z4048 u78 78),(R (R (R Z7631 u64 64) u111 111) u128 128),Z712⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z4839 u78 78),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u124 Z2282 124),(R Z5426 u91 91),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3094 124),(R (R Z6650 u64 64) u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3208 u94 94) u128 128),Z6716,(R u1 Z11 1)⟩,⟨Z734,Z4141,(R (R Z7687 u64 64) u128 128),Z734⟩,⟨Z1564,(R Z4864 u78 78),Z1564,Z1564⟩,⟨(R Z2370 u48 48),(R (R Z5482 u91 91) u109 109),(R Z2370 u48 48),(R Z2370 u48 48)⟩⟩,⟨⟨Z175,Z3495,(R (R Z6958 u64 64) u128 128),Z175⟩,⟨(R u4 Z978 4),(R Z4350 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1813,Z5003,Z1813,Z1813⟩,⟨Z2665,Z5696,Z2665,Z2665⟩⟩,⟨⟨(R Z384 u104 104),Z3722,(R (R Z7151 u64 64) u128 128),(R Z384 u104 104)⟩,⟨Z1155,Z4616,Z1155,Z1155⟩,⟨Z1982,Z5142,Z1982,Z1982⟩,⟨(R u117 Z2783 117),(R Z6006 u104 104),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z599,Z3885,(R Z7438 u104 104),Z599⟩,⟨Z1338,(R Z4772 u78 78),Z1338,Z1338⟩,⟨Z2185,Z5308,Z2185,Z2185⟩,⟨(R u121 Z2937 121),Z6342,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3323,Z6775,(R u65 Z30 65)⟩,⟨(R u32 Z764 32),Z4185,(R (R (R Z7786 u64 64) u104 104) u128 128),(R u32 Z764 32)⟩,⟨(R Z1603 u96 96),(R Z4893 u78 78),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2421,Z5527,Z2421,Z2421⟩⟩,⟨⟨Z228,Z3566,(R Z7010 u104 104),Z228⟩,⟨(R u68 Z1015 68),Z4398,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),(R Z5034 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2703 124),Z5741,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z450,Z3753,Z7190,Z450⟩,⟨(R u32 Z1184 32),Z4689,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2033,(R Z5170 u109 109),Z2033,Z2033⟩,⟨(R u53 Z2820 53),(R Z6090 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z651 u109 109),(R Z3996 u78 78),Z7503,(R Z651 u109 109)⟩,⟨(R u32 Z1395 32),(R (R Z4791 u78 78) u109 109),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2219,Z5364,Z2219,Z2219⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6434,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3382,(R Z6860 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z882,Z4250,(R (R (R Z7816 u64 64) u111 111) u128 128),Z882⟩,⟨(R u65 Z1698 65),Z4923,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5550,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z303,Z3629,Z7041,Z303⟩,⟨(R u117 Z1069 117),Z4493,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z5071,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2731 53),Z5782,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z514,Z3799,(R Z7272 u104 104),Z514⟩,⟨(R Z1232 u96 96),(R Z4733 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2131 u109 109),(R (R Z5214 u91 91) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2878,Z6198,Z2878,Z2878⟩⟩,⟨⟨(R u30 Z668 30),(R Z4029 u78 78),(R (R Z7577 u64 64) u128 128),(R u30 Z668 30)⟩,⟨Z1499,(R (R Z4812 u78 78) u91 91),Z1499,Z1499⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z5395 u109 109),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R Z3024 u60 60),(R Z6578 u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3441,Z6908,(R u68 Z159 68)⟩,⟨Z924,Z4305,(R (R (R (R Z7841 u64 64) u104 104) u111 111) u128 128),Z924⟩,⟨Z1755,(R Z4964 u91 91),Z1755,Z1755⟩,⟨Z2608,Z5579,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z335 4),Z3683,Z7088,(R u4 Z335 4)⟩,⟨(R Z1123 u94 94),Z4549,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1949,(R Z5107 u109 109),Z1949,Z1949⟩,⟨(R u117 Z2750 117),(R Z5830 u109 109),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3854,(R Z7367 u111 111),(R u4 Z557 4)⟩,⟨Z1288,(R Z4752 u78 78),Z1288,Z1288⟩,⟨Z2162,(R Z5260 u109 109),Z2162,Z2162⟩,⟨(R u57 Z2916 57),Z6266,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z716,Z4086,(R (R Z7642 u64 64) u128 128),Z716⟩,⟨(R u30 Z1517 30),(R Z4844 u78 78),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2316,(R Z5448 u91 91),Z2316,Z2316⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z6662 u104 104) u111 111),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3233 u64 64),Z6732,(R u1 Z15 1)⟩,⟨Z742,Z4150,(R (R Z7711 u64 64) u128 128),Z742⟩,⟨Z1568,(R Z4870 u78 78),Z1568,Z1568⟩,⟨(R u112 Z2388 112),(R Z5494 u91 91),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3503,(R (R Z6970 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u4 Z986 4),(R Z4355 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1817,Z5010,Z1817,Z1817⟩,⟨Z2672,Z5708,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z398 1),Z3729,(R (R (R Z7162 u64 64) u104 104) u128 128),(R u1 Z398 1)⟩,⟨Z1161,(R Z4626 u109 109),Z1161,Z1161⟩,⟨Z1992,Z5148,Z1992,Z1992⟩,⟨(R u117 Z2787 117),Z6022,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z615,(R Z3977 u78 78),(R (R Z7460 u64 64) u128 128),Z615⟩,⟨Z1346,(R (R Z4776 u78 78) u109 109),Z1346,Z1346⟩,⟨Z2189,(R Z5323 u91 91),Z2189,Z2189⟩,⟨(R u121 Z2942 121),Z6350,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3341,(R Z6787 u104 104),(R u65 Z34 65)⟩,⟨(R u112 Z793 112),Z4198,(R (R (R Z7795 u64 64) u111 111) u128 128),(R u112 Z793 112)⟩,⟨(R u32 Z1612 32),(R Z4900 u78 78),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 Z2493 112),Z5532,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨Z251,Z3575,Z7018,Z251⟩,⟨(R u53 Z1030 53),Z4406,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1860 68),Z5047,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2707 124),Z5752,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z464,Z3763,Z7198,Z464⟩,⟨(R u32 Z1202 32),Z4702,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2055 u48 48),Z5181,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2834 117),Z6110,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z656,(R Z4005 u78 78),(R Z7516 u104 104),Z656⟩,⟨(R u124 Z1436 124),(R Z4797 u78 78),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2230,Z5372,Z2230,Z2230⟩,⟨(R u121 Z2978 121),Z6458,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3390,(R (R Z6877 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z897,Z4266,(R Z7821 u104 104),Z897⟩,⟨Z1712,Z4935,Z1712,Z1712⟩,⟨Z2581,Z5555,Z2581,Z2581⟩⟩,⟨⟨Z315,Z3641,Z7056,Z315⟩,⟨(R u30 Z1087 30),Z4509,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1926,(R Z5080 u109 109),Z1926,Z1926⟩,⟨(R u117 Z2737 117),(R Z5792 u109 109),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z526,Z3823,(R (R Z7289 u64 64) u128 128),Z526⟩,⟨(R u57 Z1239 57),(R Z4737 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2143,(R Z5221 u91 91),Z2143,Z2143⟩,⟨(R Z2884 u64 64),Z6214,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u30 Z672 30),(R Z4034 u78 78),(R (R Z7604 u64 64) u128 128),(R u30 Z672 30)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z4817 u78 78),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u112 Z2273 112),Z5410,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u121 Z3036 121),(R (R Z6600 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3462,(R Z6914 u111 111),(R u68 Z163 68)⟩,⟨Z940,Z4311,(R (R Z7848 u64 64) u128 128),Z940⟩,⟨Z1763,Z4969,Z1763,Z1763⟩,⟨Z2613,Z5586,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z345 4),Z3690,(R (R Z7106 u64 64) u128 128),(R u4 Z345 4)⟩,⟨(R Z1127 u94 94),Z4566,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1967,Z5113,Z1967,Z1967⟩,⟨(R u53 Z2754 53),Z5856,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3868,(R (R Z7382 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u30 Z1300 30),(R Z4757 u78 78),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2169,Z5276,Z2169,Z2169⟩,⟨(R u57 Z2921 57),(R Z6282 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z720,Z4104,(R Z7661 u104 104),Z720⟩,⟨(R u30 Z1525 30),(R Z4849 u78 78),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2321,(R Z5460 u91 91),Z2321,Z2321⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6674,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3255,Z6744,(R u65 Z22 65)⟩,⟨Z752,Z4165,(R (R Z7729 u64 64) u128 128),Z752⟩,⟨Z1573,(R Z4875 u78 78),Z1573,Z1573⟩,⟨Z2413,(R Z5499 u91 91),Z2413,Z2413⟩⟩,⟨⟨(R u65 Z207 65),Z3531,(R Z6979 u111 111),(R u65 Z207 65)⟩,⟨(R u68 Z999 68),(R Z4368 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),Z5017,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2693,(R Z5717 u109 109),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z422 65),Z3735,(R (R Z7169 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1172,(R Z4642 u109 109),Z1172,Z1172⟩,⟨Z2003,Z5156,Z2003,Z2003⟩,⟨Z2806,Z6038,Z2806,Z2806⟩⟩,⟨⟨Z623,(R Z3982 u78 78),(R Z7471 u111 111),Z623⟩,⟨Z1355,(R Z4782 u78 78),Z1355,Z1355⟩,⟨Z2198,Z5338,Z2198,Z2198⟩,⟨Z2946,(R Z6390 u111 111),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3355,(R (R Z6805 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u1 Z825 1),Z4214,Z7801,(R u1 Z825 1)⟩,⟨(R u32 Z1623 32),Z4909,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),Z5538,(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩⟩,⟨⟨(R Z275 u78 78),Z3589,(R (R (R Z7026 u64 64) u104 104) u128 128),(R Z275 u78 78)⟩,⟨(R u117 Z1053 117),Z4418,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1874 53),Z5053,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2721 53),Z5760,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z488 u78 78),Z3780,Z7229,(R Z488 u78 78)⟩,⟨Z1212,Z4713,Z1212,Z1212⟩,⟨(R u57 Z2089 57),Z5188,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2844 117),Z6150,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4012 u78 78),(R (R Z7545 u64 64) u128 128),(R u30 Z660 30)⟩,⟨(R u30 Z1453 30),(R (R Z4802 u78 78) u91 91),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R Z2238 u111 111),Z5380,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2982 121),(R (R Z6489 u64 64) u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3417,(R (R Z6883 u64 64) u128 128),(R u4 Z149 4)⟩,⟨Z905,Z4275,(R Z7827 u111 111),Z905⟩,⟨Z1736,Z4950,Z1736,Z1736⟩,⟨Z2585,(R Z5561 u109 109),Z2585,Z2585⟩⟩,⟨⟨Z323,Z3647,Z7071,Z323⟩,⟨Z1099,Z4520,Z1099,Z1099⟩,⟨Z1937,Z5087,Z1937,Z1937⟩,⟨(R u117 Z2741 117),Z5806,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z543 u91 91),Z3829,Z7298,(R Z543 u91 91)⟩,⟨(R u57 Z1250 57),(R Z4742 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2149,Z5226,Z2149,Z2149⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R Z6230 u64 64) u128 128),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z708,(R Z4044 u78 78),(R (R Z7620 u104 104) u111 111),Z708⟩,⟨(R u30 Z1509 30),(R Z4822 u78 78),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u124 Z2278 124),(R Z5420 u91 91),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3087 124),Z6634,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3470,Z6923,(R u68 Z167 68)⟩,⟨(R Z964 u91 91),(R Z4328 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1787,Z4974,Z1787,Z1787⟩,⟨Z2639,Z5661,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z352 4),Z3707,Z7120,(R u4 Z352 4)⟩,⟨Z1134,Z4574,Z1134,Z1134⟩,⟨(R Z1971 u104 104),Z5129,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2758 53),Z5864,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3876,(R (R (R Z7396 u64 64) u111 111) u128 128),(R u68 Z580 68)⟩,⟨Z1316,(R Z4762 u78 78),Z1316,Z1316⟩,⟨Z2176,(R Z5287 u109 109),Z2176,Z2176⟩,⟨(R u57 Z2929 57),Z6298,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z724,Z4118,(R Z7670 u111 111),Z724⟩,⟨(R u32 Z1556 32),(R Z4854 u78 78),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2355,(R Z5469 u91 91),Z2355,Z2355⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6690 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3205 u128 128),(R (R (R Z6708 u64 64) u111 111) u128 128),(R u1 Z6 1)⟩,⟨Z731,(R Z4129 u91 91),(R (R Z7681 u64 64) u128 128),Z731⟩,⟨(R u32 Z1561 32),(R (R Z4860 u78 78) u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2366,(R Z5476 u91 91),Z2366,Z2366⟩⟩,⟨⟨(R u68 Z172 68),Z3489,Z6942,(R u68 Z172 68)⟩,⟨Z970,(R (R Z4340 u91 91) u109 109),Z970,Z970⟩,⟨Z1802,Z5000,Z1802,Z1802⟩,⟨Z2660,(R Z5681 u109 109),Z2660,Z2660⟩⟩,⟨⟨(R u68 Z371 68),Z3718,(R (R Z7144 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1151,Z4606,Z1151,Z1151⟩,⟨(R Z1976 u104 104),Z5138,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2780 117),Z5970,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3882,(R Z7428 u104 104),(R u68 Z589 68)⟩,⟨(R Z1335 u94 94),(R Z4768 u78 78),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2182,Z5303,Z2182,Z2182⟩,⟨(R u121 Z2934 121),Z6330,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3263 u111 111),(R (R Z6763 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z757 u111 111),Z4174,(R Z7779 u111 111),(R Z757 u111 111)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z4882 u78 78) u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2418,Z5522,Z2418,Z2418⟩⟩,⟨⟨(R u65 Z218 65),Z3543,(R Z7006 u111 111),(R u65 Z218 65)⟩,⟨(R u68 Z1010 68),Z4386,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1836 4),Z5027,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2699,(R Z5728 u109 109),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z431 65),Z3743,Z7179,(R u65 Z431 65)⟩,⟨Z1180,Z4685,Z1180,Z1180⟩,⟨(R (R Z2027 u104 104) u111 111),Z5164,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u53 Z2817 53),Z6068,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z3990 u78 78) u91 91),(R (R (R Z7487 u64 64) u111 111) u128 128),(R (R Z648 u78 78) u109 109)⟩,⟨Z1366,(R Z4788 u78 78),Z1366,Z1366⟩,⟨Z2212,Z5359,Z2212,Z2212⟩,⟨(R u57 Z2955 57),Z6414,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3375,Z6852,(R u4 (R u1 Z89 1) 4)⟩,⟨Z859,Z4245,(R (R Z7811 u64 64) u128 128),Z859⟩,⟨(R u65 Z1689 65),Z4917,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5546,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z290,Z3613,(R (R (R Z7035 u64 64) u111 111) u128 128),Z290⟩,⟨(R u117 Z1064 117),(R Z4482 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),Z5064,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2727 53),(R Z5767 u109 109),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z500,Z3789,Z7261,Z500⟩,⟨(R Z1229 u96 96),Z4729,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2119 121),(R Z5200 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2857,Z6170,Z2857,Z2857⟩⟩,⟨⟨Z665,(R (R Z4020 u78 78) u109 109),Z7574,Z665⟩,⟨(R Z1496 u94 94),(R (R Z4808 u78 78) u91 91),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2246,Z5388,Z2246,Z2246⟩,⟨(R u57 Z3013 57),(R Z6510 u104 104),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3427,Z6902,(R u4 Z154 4)⟩,⟨Z916,Z4293,(R (R (R Z7836 u64 64) u104 104) u128 128),Z916⟩,⟨Z1749,(R (R Z4958 u91 91) u109 109),Z1749,Z1749⟩,⟨Z2605,Z5575,Z2605,Z2605⟩⟩,⟨⟨Z332,Z3675,Z7084,Z332⟩,⟨Z1115,Z4545,Z1115,Z1115⟩,⟨Z1946,Z5103,Z1946,Z1946⟩,⟨(R u117 Z2747 117),Z5813,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3837,(R (R Z7342 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u121 Z1279 121),(R Z4749 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2159,Z5234,Z2159,Z2159⟩,⟨(R (R Z2911 u104 104) u128 128),Z6246,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z713,Z4058,(R (R Z7632 u64 64) u128 128),Z713⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z4840 u78 78),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z5427 u91 91),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R u124 Z3098 124),(R (R Z6652 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3209 u94 94),(R Z6725 u104 104),(R u1 Z12 1)⟩,⟨Z736,Z4142,(R Z7702 u111 111),Z736⟩,⟨Z1565,(R Z4866 u78 78),Z1565,Z1565⟩,⟨(R Z2372 u48 48),(R (R Z5484 u91 91) u109 109),(R Z2372 u48 48),(R Z2372 u48 48)⟩⟩,⟨⟨(R u1 Z176 1),Z3496,Z6964,(R u1 Z176 1)⟩,⟨(R u4 Z980 4),(R Z4352 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,(R Z5004 u109 109),Z1814,Z1814⟩,⟨Z2666,Z5697,Z2666,Z2666⟩⟩,⟨⟨Z387,Z3725,(R Z7155 u111 111),Z387⟩,⟨Z1157,Z4617,Z1157,Z1157⟩,⟨Z1984,Z5144,Z1984,Z1984⟩,⟨(R u117 Z2784 117),Z6010,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z602,Z3886,(R (R Z7443 u64 64) u128 128),Z602⟩,⟨(R Z1339 u94 94),(R Z4773 u78 78),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2186,Z5309,Z2186,Z2186⟩,⟨(R u121 Z2938 121),(R (R Z6345 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3331,(R Z6776 u111 111),(R u65 Z31 65)⟩,⟨(R u32 Z766 32),Z4186,(R (R Z7790 u64 64) u128 128),(R u32 Z766 32)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z4896 u78 78),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2423 u48 48),Z5528,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨Z248,Z3568,(R Z7013 u111 111),Z248⟩,⟨(R u68 Z1016 68),Z4400,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1853 68),(R Z5035 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2704,Z5745,Z2704,Z2704⟩⟩,⟨⟨Z459,Z3754,Z7191,Z459⟩,⟨Z1186,Z4690,Z1186,Z1186⟩,⟨Z2040,(R Z5171 u109 109),Z2040,Z2040⟩,⟨(R u53 Z2821 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z653,(R Z4001 u78 78),(R (R Z7511 u64 64) u128 128),Z653⟩,⟨Z1396,(R Z4793 u78 78),Z1396,Z1396⟩,⟨Z2223,(R Z5365 u109 109),Z2223,Z2223⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6442,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3384,(R (R Z6862 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z885,Z4252,(R Z7818 u104 104),Z885⟩,⟨(R u65 Z1700 65),Z4926,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5551 u109 109),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z304,Z3633,Z7042,Z304⟩,⟨Z1076,Z4494,Z1076,Z1076⟩,⟨(R u117 Z1913 117),Z5072,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),Z5784,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z515,Z3801,(R Z7275 u111 111),Z515⟩,⟨(R Z1233 u96 96),(R Z4734 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2136,(R Z5217 u91 91),Z2136,Z2136⟩,⟨(R Z2880 u64 64),Z6200,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4031 u78 78),Z7586,(R u30 Z669 30)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z4814 u78 78),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨(R (R Z2268 u48 48) u60 60),(R Z5396 u109 109),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6586,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3443,Z6910,(R u68 Z160 68)⟩,⟨Z926,Z4306,(R (R (R Z7842 u64 64) u104 104) u128 128),Z926⟩,⟨Z1760,(R Z4965 u91 91),Z1760,Z1760⟩,⟨Z2609,Z5580,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z339 4),Z3684,(R Z7089 u104 104),(R u4 Z339 4)⟩,⟨(R Z1124 u94 94),Z4552,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1950,Z5109,Z1950,Z1950⟩,⟨(R u117 Z2751 117),(R Z5833 u109 109),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3856,(R (R Z7369 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R u30 Z1293 30),(R (R Z4753 u78 78) u91 91),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2164,Z5266,Z2164,Z2164⟩,⟨(R u57 Z2917 57),(R Z6270 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z717,Z4088,Z7652,Z717⟩,⟨(R u30 Z1518 30),(R Z4845 u78 78),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2318,(R Z5450 u91 91),Z2318,Z2318⟩,⟨(R u124 Z3102 124),(R Z6666 u104 104),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3234 u64 64),Z6733,(R u1 Z18 1)⟩,⟨Z743,Z4154,(R (R (R Z7722 u64 64) u104 104) u128 128),Z743⟩,⟨Z1569,(R Z4871 u78 78),Z1569,Z1569⟩,⟨Z2391,(R Z5495 u91 91),Z2391,Z2391⟩⟩,⟨⟨(R u1 Z188 1),Z3505,Z6973,(R u1 Z188 1)⟩,⟨(R u4 Z987 4),(R Z4356 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,Z5011,Z1818,Z1818⟩,⟨Z2678,(R Z5709 u109 109),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z415 65),Z3730,(R Z7164 u111 111),(R u65 Z415 65)⟩,⟨Z1163,(R Z4629 u109 109),Z1163,Z1163⟩,⟨Z1995,(R Z5149 u109 109),Z1995,Z1995⟩,⟨(R u117 Z2788 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z620,(R Z3978 u78 78),(R Z7462 u104 104),Z620⟩,⟨Z1347,(R Z4778 u78 78),Z1347,Z1347⟩,⟨Z2194,(R Z5325 u91 91),Z2194,Z2194⟩,⟨(R u121 Z2943 121),Z6368,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3351,Z6789,(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z805 u78 78) u96 96),Z4205,(R (R Z7796 u64 64) u128 128),(R (R Z805 u78 78) u96 96)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z4903 u78 78),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),Z5533,(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩⟩,⟨⟨Z254,Z3577,(R Z7019 u111 111),Z254⟩,⟨(R u53 Z1032 53),Z4413,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1864 68),Z5049,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u124 Z2709 124),(R Z5753 u109 109),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z476,Z3775,(R Z7199 u111 111),Z476⟩,⟨Z1205,Z4704,Z1205,Z1205⟩,⟨(R Z2056 u48 48),Z5182,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 Z2835 117),Z6126,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z657,(R Z4008 u78 78),(R (R Z7521 u64 64) u128 128),Z657⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z4798 u78 78),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2235,(R Z5374 u109 109),Z2235,Z2235⟩,⟨(R u121 Z2979 121),Z6466,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3412,(R Z6878 u111 111),(R u4 Z145 4)⟩,⟨Z899,Z4270,(R (R (R Z7822 u64 64) u104 104) u128 128),Z899⟩,⟨Z1729,Z4940,Z1729,Z1729⟩,⟨Z2582,Z5557,Z2582,Z2582⟩⟩,⟨⟨Z316,Z3642,(R Z7065 u111 111),Z316⟩,⟨Z1088,Z4510,Z1088,Z1088⟩,⟨Z1928,Z5082,Z1928,Z1928⟩,⟨(R u117 Z2738 117),(R Z5794 u109 109),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z532,Z3826,(R (R (R Z7291 u64 64) u111 111) u128 128),Z532⟩,⟨(R u57 Z1242 57),(R Z4739 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,Z5223,Z2145,Z2145⟩,⟨(R Z2885 u64 64),Z6218,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z705,(R Z4036 u78 78),(R (R Z7611 u64 64) u128 128),Z705⟩,⟨(R u30 Z1506 30),(R (R Z4818 u78 78) u109 109),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z5413,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R u121 Z3037 121),(R (R Z6626 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3465,(R (R Z6916 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z947,(R Z4314 u91 91),(R (R (R Z7850 u64 64) u111 111) u128 128),Z947⟩,⟨Z1764,Z4970,Z1764,Z1764⟩,⟨Z2623,Z5653,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z346 4),Z3691,Z7114,(R u4 Z346 4)⟩,⟨(R Z1128 u94 94),Z4567,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1968,Z5114,Z1968,Z1968⟩,⟨(R u53 Z2755 53),Z5858,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3873,(R (R (R Z7387 u64 64) u104 104) u128 128),(R u4 Z566 4)⟩,⟨Z1302,(R Z4758 u78 78),Z1302,Z1302⟩,⟨Z2171,Z5281,Z2171,Z2171⟩,⟨(R u57 Z2922 57),(R Z6284 u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z721,Z4108,Z7663,Z721⟩,⟨Z1553,(R Z4850 u78 78),Z1553,Z1553⟩,⟨Z2348,(R Z5462 u91 91),Z2348,Z2348⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6678 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3258 u111 111) u128 128),(R Z6745 u111 111),(R u65 Z23 65)⟩,⟨(R Z753 u111 111),Z4166,(R (R (R Z7731 u64 64) u111 111) u128 128),(R Z753 u111 111)⟩,⟨Z1593,(R (R Z4877 u78 78) u109 109),Z1593,Z1593⟩,⟨Z2414,(R Z5504 u91 91),Z2414,Z2414⟩⟩,⟨⟨(R u65 Z208 65),Z3536,(R (R Z6981 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u68 Z1002 68),Z4374,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),Z5019,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2694 124),Z5720,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z424 65),Z3737,(R (R (R Z7171 u64 64) u111 111) u128 128),(R u65 Z424 65)⟩,⟨Z1176,(R Z4644 u109 109),Z1176,Z1176⟩,⟨Z2016,(R Z5157 u109 109),Z2016,Z2016⟩,⟨(R u53 Z2807 53),Z6040,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z637,(R Z3984 u78 78),(R (R Z7476 u104 104) u111 111),Z637⟩,⟨Z1358,(R Z4783 u78 78),Z1358,Z1358⟩,⟨Z2202,Z5339,Z2202,Z2202⟩,⟨(R u57 Z2951 57),Z6394,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3357,Z6821,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z840 65),Z4218,(R (R Z7802 u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R (R u32 Z1631 32) u64 64),Z4911,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),Z5540,(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128)⟩⟩,⟨⟨(R Z276 u78 78),Z3591,(R Z7028 u111 111),(R Z276 u78 78)⟩,⟨(R u117 Z1056 117),Z4473,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1879 53),Z5056,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2722 53),(R Z5762 u109 109),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z490,Z3782,Z7230,Z490⟩,⟨Z1215,Z4714,Z1215,Z1215⟩,⟨(R u57 Z2095 57),Z5189,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2845 117),Z6154,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z661,(R Z4013 u78 78),(R (R Z7563 u64 64) u128 128),Z661⟩,⟨Z1473,(R (R Z4803 u78 78) u91 91),Z1473,Z1473⟩,⟨Z2239,Z5381,Z2239,Z2239⟩,⟨Z2999,(R (R Z6490 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3420,Z6886,(R u4 Z150 4)⟩,⟨Z908,Z4278,(R (R Z7829 u64 64) u128 128),Z908⟩,⟨Z1740,Z4951,Z1740,Z1740⟩,⟨Z2598,(R Z5562 u109 109),Z2598,Z2598⟩⟩,⟨⟨Z327,Z3651,(R Z7076 u104 104),Z327⟩,⟨Z1103,(R Z4524 u109 109),Z1103,Z1103⟩,⟨Z1939,(R Z5088 u91 91),Z1939,Z1939⟩,⟨(R u117 Z2742 117),Z5807,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z544 u91 91),Z3830,Z7303,(R Z544 u91 91)⟩,⟨(R u57 Z1251 57),(R (R Z4743 u78 78) u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2151,(R Z5227 u109 109),Z2151,Z2151⟩,⟨(R Z2907 u128 128),(R (R Z6232 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z709,(R Z4045 u78 78),(R (R (R Z7622 u64 64) u104 104) u128 128),Z709⟩,⟨(R u30 Z1510 30),(R Z4824 u78 78),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u112 Z2279 112),(R Z5422 u91 91),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u124 Z3088 124),Z6638,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3471,(R (R Z6931 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z966,(R Z4330 u91 91),Z966,Z966⟩,⟨Z1788,Z4975,Z1788,Z1788⟩,⟨Z2648,(R Z5664 u109 109),Z2648,Z2648⟩⟩,⟨⟨(R u4 Z353 4),Z3710,(R Z7122 u104 104),(R u4 Z353 4)⟩,⟨Z1135,Z4581,Z1135,Z1135⟩,⟨(R Z1972 u104 104),(R Z5130 u109 109),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2759 53),Z5868,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3877,(R (R Z7397 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1317,(R Z4763 u78 78),Z1317,Z1317⟩,⟨Z2177,(R Z5288 u109 109),Z2177,Z2177⟩,⟨(R u121 Z2930 121),Z6306,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z725,Z4120,(R (R Z7672 u64 64) u128 128),Z725⟩,⟨(R u32 Z1557 32),(R Z4855 u78 78),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2356,(R Z5471 u91 91),Z2356,Z2356⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6694,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3206 u94 94) u128 128),(R (R Z6710 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z732,(R Z4130 u91 91),(R (R Z7684 u64 64) u128 128),Z732⟩,⟨(R u32 Z1562 32),(R Z4862 u78 78),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2367,(R Z5477 u91 91),Z2367,Z2367⟩⟩,⟨⟨(R u68 Z173 68),Z3491,(R Z6943 u111 111),(R u68 Z173 68)⟩,⟨(R u4 Z973 4),(R Z4345 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1803,Z5001,Z1803,Z1803⟩,⟨Z2661,(R Z5685 u109 109),Z2661,Z2661⟩⟩,⟨⟨(R u68 Z372 68),Z3719,Z7145,(R u68 Z372 68)⟩,⟨Z1153,Z4613,Z1153,Z1153⟩,⟨Z1977,Z5139,Z1977,Z1977⟩,⟨(R u117 Z2781 117),Z5986,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3883,(R Z7431 u111 111),(R u68 Z590 68)⟩,⟨(R Z1336 u94 94),(R (R Z4769 u78 78) u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2183,Z5305,Z2183,Z2183⟩,⟨(R u121 Z2935 121),Z6334,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3317,Z6767,(R u65 Z28 65)⟩,⟨Z758,Z4181,(R (R Z7781 u64 64) u128 128),Z758⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z4890 u78 78),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2419,Z5523,Z2419,Z2419⟩⟩,⟨⟨(R u65 Z219 65),Z3550,(R (R Z7008 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u68 Z1012 68),Z4388,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1837 4),Z5028,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2700 124),(R Z5730 u109 109),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z436,Z3749,(R Z7185 u111 111),Z436⟩,⟨Z1181,Z4686,Z1181,Z1181⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5166 u109 109),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u53 Z2818 53),(R Z6078 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z3993 u78 78),(R (R Z7488 u64 64) u128 128),(R (R Z649 u78 78) u109 109)⟩,⟨Z1367,(R Z4789 u78 78),Z1367,Z1367⟩,⟨Z2213,Z5361,Z2213,Z2213⟩,⟨(R u57 Z2956 57),Z6422,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3376,(R Z6853 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨Z864,Z4246,(R Z7812 u111 111),Z864⟩,⟨(R u65 Z1692 65),Z4919,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5547,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z301,Z3619,(R (R Z7036 u64 64) u128 128),Z301⟩,⟨(R u117 Z1065 117),Z4489,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),(R Z5065 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),Z5778,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z503,Z3791,(R Z7262 u111 111),Z503⟩,⟨(R Z1230 u96 96),Z4730,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2123 121),Z5206,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2859,Z6172,Z2859,Z2859⟩⟩,⟨⟨(R u30 Z666 30),(R Z4025 u78 78),(R Z7575 u111 111),(R u30 Z666 30)⟩,⟨(R Z1497 u94 94),(R (R Z4809 u78 78) u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2264 u48 48),Z5389,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u57 Z3014 57),(R (R Z6530 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3428,Z6904,(R u4 Z156 4)⟩,⟨Z917,Z4294,(R (R Z7837 u104 104) u111 111),Z917⟩,⟨Z1750,(R Z4960 u91 91),Z1750,Z1750⟩,⟨Z2606,Z5576,Z2606,Z2606⟩⟩,⟨⟨Z333,Z3677,Z7086,Z333⟩,⟨Z1118,Z4546,Z1118,Z1118⟩,⟨Z1947,Z5105,Z1947,Z1947⟩,⟨(R u117 Z2748 117),Z5816,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3839,(R (R Z7352 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u121 Z1280 121),(R Z4750 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2160,Z5254,Z2160,Z2160⟩,⟨(R u57 Z2914 57),Z6250,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z714,Z4076,Z7639,Z714⟩,⟨(R u32 (R u30 Z1515 30) 32),(R (R Z4841 u78 78) u109 109),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z5429 u91 91),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z6654 u104 104),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3211,(R Z6728 u111 111),(R u1 Z13 1)⟩,⟨Z737,Z4145,(R (R Z7704 u64 64) u128 128),Z737⟩,⟨Z1566,(R Z4867 u78 78),Z1566,Z1566⟩,⟨(R u112 Z2385 112),(R (R Z5486 u91 91) u109 109),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3498,(R Z6965 u104 104),(R u1 Z180 1)⟩,⟨(R u4 Z982 4),(R Z4353 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,Z5007,Z1815,Z1815⟩,⟨Z2667,Z5703,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z389 1),Z3726,(R (R Z7157 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1158,Z4618,Z1158,Z1158⟩,⟨Z1985,Z5146,Z1985,Z1985⟩,⟨(R u117 Z2785 117),Z6014,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z603,Z3966,Z7457,Z603⟩,⟨(R Z1340 u94 94),(R Z4774 u78 78),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2187,Z5312,Z2187,Z2187⟩,⟨(R u121 Z2939 121),(R (R Z6346 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3337,(R (R Z6778 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z780 u48 48),Z4190,(R Z7791 u111 111),(R Z780 u48 48)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z4897 u78 78),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R Z2425 u48 48),Z5530,(R Z2425 u48 48),(R Z2425 u48 48)⟩⟩,⟨⟨Z249,Z3572,(R (R Z7015 u64 64) u128 128),Z249⟩,⟨Z1023,Z4402,Z1023,Z1023⟩,⟨(R u68 Z1854 68),Z5045,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2705,Z5746,Z2705,Z2705⟩⟩,⟨⟨Z461,Z3756,Z7193,Z461⟩,⟨(R u32 Z1191 32),Z4692,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2052 u48 48),Z5178,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2822 53),(R (R Z6100 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z654,(R Z4002 u78 78),Z7513,Z654⟩,⟨(R Z1418 u60 60),(R Z4794 u78 78),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2224,Z5369,Z2224,Z2224⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z6446 u64 64) u128 128),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3385,(R (R Z6871 u104 104) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨Z887,(R Z4254 u91 91),(R Z7819 u104 104),Z887⟩,⟨(R u65 Z1703 65),(R Z4929 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z5553,Z2560,Z2560⟩⟩,⟨⟨Z306,Z3635,(R Z7050 u111 111),Z306⟩,⟨Z1082,Z4505,Z1082,Z1082⟩,⟨(R Z1919 u109 109),Z5074,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2735 53),Z5785,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z517,Z3803,(R (R Z7280 u104 104) u111 111),Z517⟩,⟨(R Z1234 u96 96),(R Z4735 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2140,(R Z5218 u91 91),Z2140,Z2140⟩,⟨(R Z2881 u64 64),Z6206,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z670,(R Z4032 u78 78),(R (R Z7587 u64 64) u128 128),Z670⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z4815 u78 78),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨(R u112 Z2269 112),Z5406,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6592 u111 111),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3446,(R Z6911 u104 104),(R u68 Z161 68)⟩,⟨Z935,Z4309,(R (R Z7845 u64 64) u128 128),Z935⟩,⟨Z1761,Z4967,Z1761,Z1761⟩,⟨Z2610,Z5582,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z340 4),Z3686,Z7091,(R u4 Z340 4)⟩,⟨Z1125,Z4554,Z1125,Z1125⟩,⟨Z1957,Z5110,Z1957,Z1957⟩,⟨(R u117 Z2752 117),(R Z5834 u109 109),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3861,(R (R Z7376 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u30 Z1294 30),(R Z4754 u78 78),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2166,(R Z5269 u109 109),Z2166,Z2166⟩,⟨(R u57 Z2918 57),Z6274,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z718,(R Z4090 u109 109),(R Z7657 u111 111),Z718⟩,⟨(R u30 Z1519 30),(R Z4847 u78 78),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2319,(R Z5452 u91 91),Z2319,Z2319⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R (R Z6670 u64 64) u104 104) u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3235 u64 64),Z6734,(R u65 Z20 65)⟩,⟨Z745,(R Z4157 u109 109),(R Z7724 u111 111),Z745⟩,⟨Z1571,(R Z4872 u78 78),Z1571,Z1571⟩,⟨(R (R Z2399 u78 78) u109 109),(R Z5497 u91 91),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩⟩,⟨⟨(R u65 Z202 65),Z3506,Z6975,(R u65 Z202 65)⟩,⟨(R u4 Z989 4),(R Z4361 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),Z5012,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2679,Z5715,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z418 65),Z3732,(R (R Z7166 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1164,(R Z4634 u109 109),Z1164,Z1164⟩,⟨Z1998,Z5151,Z1998,Z1998⟩,⟨(R u117 Z2789 117),(R (R Z6028 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z621,(R Z3979 u78 78),(R (R Z7467 u64 64) u128 128),Z621⟩,⟨Z1349,(R Z4779 u78 78),Z1349,Z1349⟩,⟨Z2195,Z5334,Z2195,Z2195⟩,⟨(R u121 Z2944 121),Z6376,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3352,(R Z6790 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u1 Z814 1),Z4206,(R Z7797 u104 104),(R u1 Z814 1)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z4904,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z5534 u109 109),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩⟩,⟨⟨Z264,Z3579,(R (R Z7021 u64 64) u128 128),Z264⟩,⟨(R u53 Z1038 53),Z4414,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1865 u104 104),Z5050,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u124 Z2710 124),Z5757,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z482,Z3776,(R (R Z7201 u64 64) u128 128),Z482⟩,⟨Z1209,Z4706,Z1209,Z1209⟩,⟨Z2083,Z5185,Z2083,Z2083⟩,⟨(R u117 Z2836 117),Z6142,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4009 u78 78),(R (R Z7538 u64 64) u128 128),(R u30 Z658 30)⟩,⟨Z1447,(R (R Z4799 u78 78) u91 91),Z1447,Z1447⟩,⟨(R Z2236 u111 111),Z5376,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2980 121),(R Z6470 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3413,(R (R Z6880 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z901,Z4273,(R Z7824 u111 111),Z901⟩,⟨Z1734,Z4943,Z1734,Z1734⟩,⟨Z2583,Z5558,Z2583,Z2583⟩⟩,⟨⟨Z317,Z3644,(R (R Z7067 u64 64) u128 128),Z317⟩,⟨(R u30 Z1090 30),Z4514,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1929,Z5084,Z1929,Z1929⟩,⟨(R u117 Z2739 117),(R Z5795 u109 109),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z540 u91 91),Z3827,(R (R Z7292 u64 64) u128 128),(R Z540 u91 91)⟩,⟨(R u57 Z1244 57),(R Z4740 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2147,Z5224,Z2147,Z2147⟩,⟨Z2892,(R Z6222 u111 111),Z2892,Z2892⟩⟩,⟨⟨Z706,(R Z4041 u78 78),(R Z7615 u111 111),Z706⟩,⟨(R u30 Z1507 30),(R Z4820 u78 78),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u112 Z2275 112),Z5414,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u121 Z3039 121),(R (R Z6628 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3467,Z6917,(R u68 Z165 68)⟩,⟨Z950,(R Z4321 u91 91),(R (R Z7851 u64 64) u128 128),Z950⟩,⟨Z1765,(R Z4971 u109 109),Z1765,Z1765⟩,⟨Z2634,(R Z5655 u109 109),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z347 4),Z3692,(R (R Z7117 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1129,Z4569,Z1129,Z1129⟩,⟨Z1969,Z5127,Z1969,Z1969⟩,⟨(R u53 Z2756 53),Z5859,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3874,(R (R Z7391 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u30 Z1305 30),(R Z4759 u78 78),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2173,Z5283,Z2173,Z2173⟩,⟨(R u57 Z2926 57),(R (R Z6290 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z722,Z4113,(R (R Z7666 u64 64) u128 128),Z722⟩,⟨(R u32 Z1554 32),(R (R Z4851 u78 78) u109 109),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2353,(R (R Z5465 u91 91) u109 109),Z2353,Z2353⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6686 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3259 u128 128),(R (R Z6747 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z754 u111 111),Z4169,(R (R Z7732 u64 64) u128 128),(R Z754 u111 111)⟩,⟨Z1594,(R (R Z4878 u78 78) u109 109),Z1594,Z1594⟩,⟨Z2415,(R Z5505 u91 91),Z2415,Z2415⟩⟩,⟨⟨(R u65 Z212 65),Z3538,(R Z6986 u104 104),(R u65 Z212 65)⟩,⟨(R u68 Z1004 68),Z4377,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),(R Z5021 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2696,Z5721,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z427 65),Z3738,(R (R Z7172 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1177,Z4673,Z1177,Z1177⟩,⟨(R (R Z2024 u104 104) u111 111),Z5159,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u53 Z2808 53),Z6042,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z639,(R Z3985 u78 78),(R Z7477 u104 104),Z639⟩,⟨Z1362,(R (R Z4784 u78 78) u91 91),Z1362,Z1362⟩,⟨Z2207,Z5352,Z2207,Z2207⟩,⟨(R u57 Z2952 57),(R (R Z6398 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3359,(R Z6823 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u65 Z845 65),(R Z4222 u109 109),(R (R Z7805 u104 104) u111 111),(R u65 Z845 65)⟩,⟨Z1659,Z4912,Z1659,Z1659⟩,⟨(R (R u112 (R Z2506 u104 104) 112) u128 128),Z5541,(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R u112 (R Z2506 u104 104) 112) u128 128)⟩⟩,⟨⟨(R Z279 u78 78),Z3593,(R (R Z7030 u64 64) u128 128),(R Z279 u78 78)⟩,⟨(R u117 Z1058 117),Z4474,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1885 53),Z5059,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2724 53),(R Z5763 u109 109),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z491 u78 78),Z3784,Z7234,(R Z491 u78 78)⟩,⟨Z1218,Z4716,Z1218,Z1218⟩,⟨(R u57 Z2100 57),Z5192,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2846 117),(R Z6158 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u30 Z662 30),(R Z4016 u78 78),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u30 Z662 30)⟩,⟨Z1485,(R (R Z4804 u78 78) u91 91),Z1485,Z1485⟩,⟨(R Z2240 u111 111),(R Z5382 u109 109),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3010 57),(R (R Z6491 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3422,(R Z6898 u111 111),(R u4 Z151 4)⟩,⟨Z911,(R Z4282 u109 109),(R (R (R Z7831 u64 64) u111 111) u128 128),Z911⟩,⟨Z1743,(R Z4952 u91 91),Z1743,Z1743⟩,⟨Z2599,(R Z5564 u109 109),Z2599,Z2599⟩⟩,⟨⟨Z328,Z3671,Z7078,Z328⟩,⟨Z1105,Z4530,Z1105,Z1105⟩,⟨Z1940,(R Z5096 u91 91),Z1940,Z1940⟩,⟨(R u117 Z2743 117),Z5809,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z545 u91 91),Z3831,(R Z7304 u111 111),(R Z545 u91 91)⟩,⟨(R u121 Z1268 121),(R Z4745 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2152,Z5230,Z2152,Z2152⟩,⟨(R Z2908 u104 104),Z6234,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z710,(R Z4046 u78 78),(R (R Z7626 u64 64) u128 128),Z710⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z4825 u78 78),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u124 (R u112 Z2280 112) 124),(R (R Z5423 u91 91) u109 109),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨(R u124 Z3092 124),(R Z6642 u111 111),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3472,Z6934,(R u68 Z169 68)⟩,⟨(R Z967 u91 91),(R Z4334 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1790,Z4977,Z1790,Z1790⟩,⟨Z2649,Z5670,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z361 68),Z3712,(R Z7125 u111 111),(R u68 Z361 68)⟩,⟨Z1137,Z4582,Z1137,Z1137⟩,⟨(R Z1973 u104 104),Z5132,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2760 53),Z5871,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3878,(R Z7405 u104 104),(R u68 Z583 68)⟩,⟨Z1328,(R Z4764 u78 78),Z1328,Z1328⟩,⟨Z2178,(R Z5290 u109 109),Z2178,Z2178⟩,⟨(R u121 Z2931 121),Z6314,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z728,Z4122,(R Z7674 u104 104),Z728⟩,⟨(R u32 Z1558 32),(R Z4857 u78 78),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2357,(R Z5472 u91 91),Z2357,Z2357⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6698 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35894 ok35894)
