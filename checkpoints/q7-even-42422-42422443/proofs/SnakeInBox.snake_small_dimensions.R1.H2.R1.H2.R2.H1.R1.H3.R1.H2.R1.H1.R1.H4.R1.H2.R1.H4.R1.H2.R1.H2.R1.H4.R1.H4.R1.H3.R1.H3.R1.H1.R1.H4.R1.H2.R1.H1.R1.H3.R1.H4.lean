import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s16759 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043618184630142189620) (lf 90117) (lf 90117)) (node (lf 15503532199) (lf 122055723253780) (lf 15503532199) (lf 15503532199)) (lf 14698569923) (lf 3473761)) (node (node (lf 13624254603) (lf 1022425976594284558) (lf 13624254603) (lf 13624254603)) (node (lf 792729753094504590) (lf 990899681167441956) (lf 792729753094504590) (lf 792729753094504590)) (lf 107598678076773038304280644) (lf 918828887084204039)) (node (node (lf 14161240211) (lf 124809469280294) (lf 14161240211) (lf 14161240211)) (lf 69823216705583) (lf 8523735119) (lf 837764092583575580)) (node (node (lf 18143888236557) (lf 6124985643284297842702) (lf 18143888236557) (lf 18143888236557)) (lf 13893214411) (lf 3244303) (lf 1035945568885194780))) (node (node (node (lf 1597579) (lf 1035926877187604532) (lf 1597579) (lf 1597579)) (node (lf 7046897705) (lf 990879889018322966) (lf 7046897705) (lf 7046897705)) (lf 53332287348761) (lf 3252619)) (node (node (lf 918828891447050372) (lf 1044959918052671508) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 120960775290936) (lf 1466419) (lf 1466419)) (lf 1071983720075411622) (lf 95666437783598)) (node (node (lf 118207768879251) (lf 1022425980218163268) (lf 118207768879251) (lf 118207768879251)) (lf 97926681115941660810297348) (lf 2007251) (lf 95663954444316)) (node (node (lf 17044242358287) (lf 693632412101591054) (lf 17044242358287) (lf 17044242358287)) (lf 130306155323533) (lf 3359007) (lf 774706003769131038))) (node (node (node (lf 319495) (lf 981886979791339578) (lf 319495) (lf 319495)) (node (lf 12550758539) (lf 122060555862038) (lf 12550758539) (lf 12550758539)) (lf 122610245066907) (lf 98964972404743)) (node (node (lf 1187857) (lf 124804904976410) (lf 1187857) (lf 1187857)) (lf 134152566751396) (lf 2056429) (lf 102263507648570)) (node (node (lf 5972959257) (lf 124809469689944) (lf 5972959257) (lf 5972959257)) (lf 127008023109831) (lf 2007221) (lf 927843783054671900)) (node (node (lf 999887088878043286) (lf 122055320649742) (lf 999887088878043286) (lf 999887088878043286)) (lf 131406606508239) (lf 3260721) (lf 810742497369554988))) (node (node (node (lf 1384581) (lf 1022405085738827788) (lf 1384581) (lf 1384581)) (node (lf 8707655931444491223180) (lf 990906277566218266) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 122610177982670) (lf 117653515763719)) (node (node (lf 11879456909) (lf 124809335013408) (lf 11879456909) (lf 11879456909)) (lf 3959840795) (lf 7584194637) (lf 126452293746695)) (node (node (lf 85232590957989897477251090) (lf 999881590043754508) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (lf 13490512069) (lf 1720444884563640382) (lf 963883575726948380)) (node (node (lf 11476967587) (lf 999883789603913748) (lf 11476967587) (lf 11476967587)) (lf 62128917192781) (lf 3342663) (lf 810743596075876398)))) (node (node (node (node (lf 286727) (lf 837768495193604148) (lf 286727) (lf 286727)) (node (lf 15503581351) (lf 990906277163565076) (lf 15503581351) (lf 15503581351)) (lf 48934106488855) (lf 3424613)) (node (node (lf 11476885643) (lf 124809469083662) (lf 11476885643) (lf 11476885643)) (node (lf 1071953480082833550) (lf 792724797640802342) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 128108474179749) (lf 1026915281966759980)) (node (node (lf 83418980732527781374738436) (lf 1022431476434206768) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1450145) (lf 16040714415) (lf 981879282806915100)) (node (node (lf 1946378253) (lf 5682272792713718054926) (lf 1946378253) (lf 1946378253)) (lf 14698537163) (lf 3227925) (lf 1026940568519524380))) (node (node (node (lf 7158066364012550996100) (lf 1035926878798266420) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 792716001950433302) (lf 11879653541) (lf 11879653541)) (lf 12691792317210304249880) (lf 3375485)) (node (node (lf 81604190059559036492267526) (lf 1022424877619511318) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 122059749982270) (lf 12148170899) (lf 12148170899)) (lf 62129454227529) (lf 837768495663366196)) (node (node (lf 10671546515) (lf 124809469526084) (lf 10671546515) (lf 10671546515)) (lf 8412634141899923931268) (lf 2056371) (lf 837768490630152220)) (node (node (lf 10551681742394114621454) (lf 8559982882616152113166) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 8117504253868195217548) (lf 3277089) (lf 837756398552432670))) (node (node (node (lf 1368199) (lf 8486529196882861523002) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 990879889286758426) (lf 26941055082509) (lf 26941055082509)) (lf 9224371956933029609626) (lf 95666571690012)) (node (node (lf 5435957263) (lf 124809334964250) (lf 5435957263) (lf 5435957263)) (lf 134152566636692) (lf 2056431) (lf 112159112200268)) (node (node (lf 14563877015) (lf 127558584352872) (lf 14563877015) (lf 14563877015)) (lf 8486466157489772093574) (lf 2007273) (lf 102261024309276)) (node (node (lf 1318945) (lf 990906276760911886) (lf 1318945) (lf 1318945)) (lf 122609439662223) (lf 3227961) (lf 7527109346167288709164))) (node (node (node (lf 1646737) (lf 124803965452300) (lf 1646737) (lf 1646737)) (node (lf 1433647) (lf 738678303577374752) (lf 1433647) (lf 1433647)) (lf 193520556769360) (lf 8455946245)) (node (node (lf 1204243) (lf 1022413883442593828) (lf 1204243) (lf 1204243)) (lf 137451504222362) (lf 7315693613) (lf 810734797835190300)) (node (node (lf 120407194820755) (lf 7674566187574735667212) (lf 120407194820755) (lf 120407194820755)) (lf 14027399365) (lf 3383707) (lf 113257214492700)) (node (node (lf 55528894341157) (lf 7674566191972782178324) (lf 55528894341157) (lf 55528894341157)) (lf 114912858316945) (lf 3359055) (lf 7896044228741662457902)))) (node (node (node (node (lf 286739) (lf 927840486801653812) (lf 286739) (lf 286739)) (node (lf 3288670247) (lf 5903651740395191353366) (lf 3288670247) (lf 3288670247)) (lf 122609976631447) (lf 3457387)) (node (node (lf 42334217805837) (lf 1022413882368851988) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215841098488869093392) (lf 122056931262502) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 9003074083391570215076) (lf 94565516541959)) (node (node (lf 83572884127876) (lf 124808529051704) (lf 83572884127876) (lf 83572884127876)) (lf 14161584323) (lf 13577312605488510992432) (lf 94565516541980)) (node (node (lf 1946329101) (lf 7305586271203111387150) (lf 1946329101) (lf 1946329101)) (lf 1679437) (lf 3211543) (lf 8456503324))) (node (node (node (lf 565253) (lf 7896125300132025040954) (lf 565253) (lf 565253)) (node (lf 11745468587) (lf 936831191234363414) (lf 11745468587) (lf 11745468587)) (lf 1794139) (lf 3473789)) (node (node (lf 96217938911371) (lf 124809334931478) (lf 96217938911371) (lf 96217938911371)) (node (lf 12550824099) (lf 122060556238916) (lf 12550824099) (lf 12550824099)) (lf 15638241481) (lf 963869285229969460)) (node (node (lf 1677910037) (lf 1022435876628267088) (lf 1677910037) (lf 1677910037)) (lf 56630687948871) (lf 1126034062429536434) (lf 963869282075574300)) (node (node (lf 88521357582479) (lf 999887087736193038) (lf 88521357582479) (lf 88521357582479)) (lf 8707854109071898083468) (lf 3260709) (lf 6862972516317008347180))) (node (node (node (lf 335879) (lf 102263038017594) (lf 335879) (lf 335879)) (node (lf 97318390292621) (lf 792718200973688858) (lf 97318390292621) (lf 97318390292621)) (lf 1810650) (lf 102263507337244)) (node (node (lf 3288604689) (lf 1022407286104293408) (lf 3288604689) (lf 3288604689)) (lf 1360022) (lf 1859755) (lf 117656670355540)) (node (node (lf 972865490711134356) (lf 999877191997177868) (lf 972865490711134356) (lf 972865490711134356)) (lf 5436416071) (lf 16376463576) (lf 102263037575196)) (node (node (lf 53328528777233) (lf 1044956069359321102) (lf 53328528777233) (lf 53328528777233)) (lf 8781587041621250719886) (lf 3277119) (lf 837764097147093036))) (node (node (node (lf 7379454317793767374980) (lf 1022431474018287628) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637770711055) (lf 990906277968871456) (lf 34637770711055) (lf 34637770711055)) (lf 827491) (lf 810734803271188510)) (node (node (lf 10134659219) (lf 1022435873675477028) (lf 10134659219) (lf 10134659219)) (lf 483381) (lf 15906676909) (lf 963857187447488540)) (node (node (lf 120409073868947) (lf 120955674755084) (lf 120409073868947) (lf 120409073868947)) (lf 15638077641) (lf 3293449) (lf 6443139100)) (node (node (lf 125906229502117) (lf 738671706910261268) (lf 125906229502117) (lf 125906229502117)) (lf 114912791167120) (lf 3490127) (lf 8486340039101441851438)))) (node (node (node (node (lf 1138823) (lf 98964502904884) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 990876590483390486) (lf 3825541157) (lf 3825541157)) (lf 999917878962077846) (lf 3457393)) (node (node (lf 112711552835723) (lf 1022435872601735188) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702673) (lf 122060556075056) (lf 11879702673) (lf 11879702673)) (lf 128108608413863) (lf 837765192095219717)) (node (node (lf 1237015) (lf 124807723647038) (lf 1237015) (lf 1237015)) (lf 55531042054213) (lf 974931) (lf 918829986595848220)) (node (node (lf 34636831121435) (lf 8559964868217642598414) (lf 34636831121435) (lf 34636831121435)) (lf 12249124497688531386380) (lf 3162395) (lf 126452293746716))) (node (node (node (lf 1613957) (lf 8486430117691059191866) (lf 1613957) (lf 1613957)) (node (lf 11745452195) (lf 999906879482658838) (lf 11745452195) (lf 11745452195)) (lf 122610379350227) (lf 3408255)) (node (node (lf 6420178585566483398790) (lf 1044959918186889238) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3825639445) (lf 909387) (lf 98964972896308)) (node (node (lf 2214797333) (lf 124809469624400) (lf 2214797333) (lf 2214797333)) (lf 127008023060679) (lf 958517) (lf 1035926877187244060)) (node (node (lf 122606218076311) (lf 999895883829346318) (lf 122606218076311) (lf 122606218076311)) (lf 12322920481182758551566) (lf 3260711) (lf 6862999537914772619308))) (node (node (node (lf 79791760605869320014184452) (lf 126452293746784) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577741) (lf 936833390257618970) (lf 130304007577741) (lf 130304007577741)) (lf 122610245099727) (lf 5637373957)) (node (node (lf 10805715087) (lf 1022424878290599968) (lf 10805715087) (lf 10805715087)) (lf 1405154423310975000) (lf 9224444023323630321834) (lf 125351842578439)) (node (node (lf 50031738724379) (lf 7231790286609372577804) (lf 50031738724379) (lf 50031738724379)) (lf 7047028805) (lf 210015244697710) (lf 112156629106716)) (node (node (lf 10805829777) (lf 5903651739295679725588) (lf 10805829777) (lf 10805829777)) (lf 53331750412365) (lf 3260741) (lf 963864884700430380))) (node (node (node (lf 1812062219) (lf 1044959917515800588) (lf 1812062219) (lf 1812062219)) (node (lf 97318524477583) (lf 8560081973902582349860) (lf 97318524477583) (lf 97318524477583)) (lf 1859779) (lf 783720902088310828)) (node (node (lf 10403111059) (lf 1022424878693253158) (lf 10403111059) (lf 10403111059)) (lf 434221) (lf 7584211023) (lf 86868935032860)) (node (node (lf 981886983952621714) (lf 990906276626694156) (lf 981886983952621714) (lf 981886983952621714)) (lf 5302231115) (lf 3260685) (lf 8456405020)) (node (node (lf 8412526040113556504708) (lf 990888684977258516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6107619411) (lf 3391835) (lf 7527109350565335220276))))) (node (node (node (node (node (lf 155653) (lf 837768493180338228) (lf 155653) (lf 155653)) (node (lf 11745419427) (lf 120956211675156) (lf 11745419427) (lf 11745419427)) (lf 14698569875) (lf 3490145)) (node (node (lf 10403045515) (lf 1022431474152505358) (lf 10403045515) (lf 10403045515)) (node (lf 1071953480082866342) (lf 990906278237306916) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 107598678076773038304280612) (lf 963864887183458348)) (node (node (lf 1220629) (lf 1044959919260631078) (lf 1220629) (lf 1220629)) (lf 69823216705567) (lf 8523735087) (lf 927836086473162780)) (node (node (lf 2214830107) (lf 666610814337318926) (lf 2214830107) (lf 2214830107)) (lf 13758980291) (lf 3260687) (lf 117655261069340))) (node (node (node (lf 1335443) (lf 98963563479092) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 999887088273063958) (lf 11342766245) (lf 11342766245)) (lf 53332287332377) (lf 3449251)) (node (node (lf 918828891648401540) (lf 1022401787874983958) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482931) (lf 14899970104) (lf 1482931) (lf 1482931)) (lf 1908841) (lf 963865986695086126)) (node (node (lf 10671562903) (lf 1022431477776384068) (lf 10671562903) (lf 10671562903)) (lf 125907840311491) (lf 2007219) (lf 1035923578652311580)) (node (node (lf 34636696870935) (lf 7674539167076483022862) (lf 34636696870935) (lf 34636696870935)) (lf 121509793800333) (lf 3178785) (lf 6862972508620426952734))) (node (node (node (lf 581639) (lf 8486484160886587736122) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 1044957169407819798) (lf 1417261) (lf 1417261)) (lf 122610245001371) (lf 8926511111)) (node (node (lf 1140973581) (lf 1022424877887946778) (lf 1140973581) (lf 1140973581)) (lf 134152566751380) (lf 1941707) (lf 102263507779642)) (node (node (lf 5973155865) (lf 15235530972) (lf 5973155865) (lf 5973155865)) (lf 7896134315035445444742) (lf 16443547829) (lf 102260219002908)) (node (node (lf 999887088878043278) (lf 1044913185855356942) (lf 999887088878043278) (lf 999887088878043278)) (lf 122609573945487) (lf 3309873) (lf 8412526040109193527340))) (node (node (node (lf 1646725) (lf 1022407284762116108) (lf 1646725) (lf 1646725)) (node (lf 1062946280693907596) (lf 990910675612794906) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 122610177982622) (lf 125353251864604)) (node (node (lf 14026940557) (lf 138003474546720) (lf 14026940557) (lf 14026940557)) (lf 11584834533905444192282) (lf 7584194605) (lf 8456634375)) (node (node (lf 85232590957989897477251082) (lf 5903651734897633214476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 14027399367) (lf 3195139) (lf 981897974504865820)) (node (node (lf 12013838499) (lf 6051252713483388846100) (lf 12013838499) (lf 12013838499)) (lf 62128917192777) (lf 3391821) (lf 7896017207143898185774)))) (node (node (node (node (lf 548871) (lf 7600977391653600460852) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 999913476418306068) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 122610110881991) (lf 3457381)) (node (node (lf 13624369291) (lf 1022401787740766228) (lf 13624369291) (lf 13624369291)) (node (lf 1071952929991475342) (lf 999895885439959078) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 9003074085041039229124) (lf 1026915279751708679)) (node (node (lf 83418980840614172431630340) (lf 1022435874480783408) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1441952) (lf 131407076245678) (lf 94564442800156)) (node (node (lf 18143888187405) (lf 5903633721598635327502) (lf 18143888187405) (lf 18143888187405)) (lf 13893197963) (lf 3277077) (lf 125351037239324))) (node (node (node (lf 106501) (lf 98964503134260) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 999895884366217238) (lf 15637749925) (lf 15637749925)) (lf 14564384969) (lf 3391869)) (node (node (lf 81605370651179753903570950) (lf 1022425977131155478) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1532083) (lf 120960775290942) (lf 1532083) (lf 1532083)) (lf 62129454227497) (lf 918833288956182580)) (node (node (lf 14429642899) (lf 1044959921273897028) (lf 14429642899) (lf 14429642899)) (lf 1026930679425286276) (lf 1859795) (lf 918833285130780700)) (node (node (lf 88521357615255) (lf 720654009865863182) (lf 88521357615255) (lf 88521357615255)) (lf 8707800064226900869260) (lf 3293473) (lf 8486340030305348829214))) (node (node (node (lf 1630343) (lf 1026922978078392378) (lf 1630343) (lf 1630343)) (node (lf 3288702989) (lf 999887088541499418) (lf 3288702989) (lf 3288702989)) (lf 9224362949183415074970) (lf 98964972404764)) (node (node (lf 2214731789) (lf 138003474497562) (lf 2214731789) (lf 2214731789)) (lf 1458342) (lf 1958091) (lf 963882479369502796)) (node (node (lf 10805780629) (lf 5903597691702104670220) (lf 10805780629) (lf 10805780629)) (lf 8486466157489704943750) (lf 2007257) (lf 1026922976333217820)) (node (node (lf 53328528793629) (lf 990910674807488526) (lf 53328528793629) (lf 53328528793629)) (lf 131405532684431) (lf 3277113) (lf 7896044227642150830124))) (node (node (node (lf 1384601) (lf 124803965501452) (lf 1384601) (lf 1384601)) (node (lf 34637904994343) (lf 120957016932384) (lf 34637904994343) (lf 34637904994343)) (lf 193520556769312) (lf 8455946247)) (node (node (lf 1543675923) (lf 124805576065060) (lf 1543675923) (lf 1543675923)) (lf 1126002723126591642) (lf 893005) (lf 837756396002066460)) (node (node (lf 102815008776331) (lf 990879888347234316) (lf 102815008776331) (lf 102815008776331)) (lf 14564270277) (lf 3211529) (lf 113258154016796)) (node (node (lf 88253503491431971867082756) (lf 990879888884105236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 114912791199944) (lf 3408207) (lf 8043618181331607306286)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927840487741177908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 6493947550754970746902) (lf 3825541159) (lf 3825541159)) (lf 999917878962176198) (lf 3285391)) (node (node (lf 80999653353768227677749252) (lf 124804502323220) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494582086001678942224) (lf 1044931877552980016) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 57731273252903) (lf 94566926499884)) (node (node (lf 810731505810817156) (lf 124809065988152) (lf 810731505810817156) (lf 810731505810817156)) (lf 13624729795) (lf 13577312605488510795824) (lf 94566456066076)) (node (node (lf 1302559) (lf 7674521152677973508110) (lf 1302559) (lf 1302559)) (lf 44535388872717) (lf 3227927) (lf 1035953265466703900))) (node (node (node (lf 1155205) (lf 8043699252721969889338) (lf 1155205) (lf 1155205)) (node (lf 11611234467) (lf 120956345892886) (lf 11611234467) (lf 11611234467)) (lf 190221619183690) (lf 3506557)) (node (node (lf 113810124955787) (lf 138003474464790) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550824083) (lf 990910679236673616) (lf 12550824083) (lf 12550824083)) (lf 1049465172316979368) (lf 981883683739484212)) (node (node (lf 2214797335) (lf 120960238510160) (lf 2214797335) (lf 2214797335)) (lf 98530627489893313900199942) (lf 2007157) (lf 981883680853491740)) (node (node (lf 122606352326807) (lf 999889286759481358) (lf 122606352326807) (lf 122606352326807)) (lf 1695823) (lf 3309861) (lf 783720898799976492))) (node (node (node (lf 204817) (lf 963883576398102606) (lf 204817) (lf 204817)) (node (lf 95119232770189) (lf 990888685379911706) (lf 95119232770189) (lf 95119232770189)) (lf 14832845004) (lf 112155286536199)) (node (node (lf 5436088337) (lf 1022413883174158368) (lf 5436088337) (lf 5436088337)) (lf 11946737814) (lf 2056395) (lf 125353251864660)) (node (node (lf 1269787) (lf 5682263784414951669772) (lf 1269787) (lf 1269787)) (lf 7047028807) (lf 2056411) (lf 927853678659469340)) (node (node (lf 10625473221738958618640) (lf 7969669061156398088212) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 8781650092566125297806) (lf 3350935) (lf 7896125292435443646508))) (node (node (node (lf 1138699) (lf 1022435872064864268) (lf 1138699) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 990910676015448096) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 843875) (lf 918821194328277022)) (node (node (lf 10403094675) (lf 124809335046180) (lf 10403094675) (lf 10403094675)) (lf 483373) (lf 15906480301) (lf 86867861291036)) (node (node (lf 120409073868939) (lf 120955674804236) (lf 120409073868939) (lf 120409073868939)) (lf 15638143177) (lf 3326217) (lf 125351037141020)) (node (node (lf 6641602578041397330052) (lf 990882087907393556) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 114912656949392) (lf 3178841) (lf 837765195719196718)))) (node (node (node (node (lf 1204359) (lf 963869284760207412) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 999883789738131478) (lf 7046766629) (lf 7046766629)) (lf 999917328870719638) (lf 3482023)) (node (node (lf 112711552868493) (lf 124809334915092) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686313) (lf 14898675768) (lf 11879686313) (lf 11879686313)) (lf 131407143297191) (lf 837765192095219719)) (node (node (lf 10256524826167014998022) (lf 124808529051710) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 55531042086981) (lf 13651122103079349665842) (lf 95663149137948)) (node (node (lf 18144022421519) (lf 5903651735997144842254) (lf 18144022421519) (lf 18144022421519)) (lf 130306155323589) (lf 3195163) (lf 8456634396))) (node (node (node (lf 1105927) (lf 102261024522298) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 999907978994302998) (lf 12550791339) (lf 12550791339)) (lf 122610379350219) (lf 3441023)) (node (node (lf 7600770206283894702214) (lf 1022405086678351898) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 31339638464533) (lf 13355938164704931299370) (lf 98964973010996)) (node (node (lf 3825410069) (lf 1044959922079203408) (lf 3825410069) (lf 3825410069)) (lf 118211393151171) (lf 7852564565) (lf 98963563118620)) (node (node (lf 122606218076303) (lf 122055320600590) (lf 122606218076303) (lf 122606218076303)) (lf 12322920480632667160590) (lf 3457327) (lf 7600869300864496861228))) (node (node (node (lf 1253511) (lf 1022395190134030348) (lf 1253511) (lf 1253511)) (node (lf 130303739076749) (lf 120956614328346) (lf 130303739076749) (lf 130303739076749)) (lf 122610245099679) (lf 8926167068)) (node (node (lf 11879456911) (lf 1022425977802244128) (lf 11879456911) (lf 11879456911)) (lf 171527639466008) (lf 1941613) (lf 126451354222599)) (node (node (lf 50031738740763) (lf 990873291277369356) (lf 50031738740763) (lf 50031738740763)) (lf 5973352521) (lf 1720444884563640382) (lf 112157702848540)) (node (node (lf 88521290481808) (lf 693635710636474388) (lf 88521290481808) (lf 88521290481808)) (lf 62127843434573) (lf 3342661) (lf 981879283209945132))) (node (node (node (lf 9597722763) (lf 1022405085873045518) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221927) (lf 90164114685988) (lf 131403519221927) (lf 131403519221927)) (lf 1859747) (lf 810742499852582956)) (node (node (lf 12013723795) (lf 1022425978204897318) (lf 12013723795) (lf 12013723795)) (lf 434205) (lf 7584210991) (lf 86869874556956)) (node (node (lf 981886983952621706) (lf 990910674673270796) (lf 981886983952621706) (lf 981886983952621706)) (lf 6107537483) (lf 3326221) (lf 981902372551442460)) (node (node (lf 10846892702916925472774) (lf 81368021663764) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 14698602707) (lf 3318163) (lf 7600896326860307644468))))) (node (node (node (node (node (lf 90119) (lf 8486340042399976734772) (lf 90119) (lf 90119)) (node (lf 127005338427555) (lf 122055723302932) (lf 127005338427555) (lf 127005338427555)) (lf 48933972254741) (lf 3514795)) (node (node (lf 11476787339) (lf 1022435872199081998) (lf 11476787339) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 999913477492047908) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 130307766132933) (lf 94566926254124)) (node (node (lf 46732801187861) (lf 124806381371440) (lf 46732801187861) (lf 46732801187861)) (lf 69823216607263) (lf 16040911055) (lf 94563637493788)) (node (node (lf 15944730714125) (lf 990873291411587086) (lf 15944730714125) (lf 15944730714125)) (lf 14698520779) (lf 3178773) (lf 117656200593436))) (node (node (node (lf 1597587) (lf 98964503003188) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 999889287296352278) (lf 11879653543) (lf 11879653543)) (lf 12691760790363645214744) (lf 3187075)) (node (node (lf 1171471) (lf 1022407285433204758) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 127558113624120) (lf 12550840499) (lf 12550840499)) (lf 62129454243941) (lf 1035923580733145134)) (node (node (lf 118208171548823) (lf 1022435875822960708) (lf 118208171548823) (lf 118208171548823)) (lf 125907840344261) (lf 2056419) (lf 95665028186140)) (node (node (lf 34636696870927) (lf 990876589946519566) (lf 34636696870927) (lf 34636696870927)) (lf 130306960629901) (lf 3211553) (lf 6862999530218191224862))) (node (node (node (lf 1171591) (lf 1035930175722487866) (lf 1171591) (lf 1171591)) (node (lf 26941055131661) (lf 720660606935629850) (lf 26941055131661) (lf 26941055131661)) (lf 9224371956933029675210) (lf 94566925828124)) (node (node (lf 2214731791) (lf 1022431474957811738) (lf 2214731791) (lf 2214731791)) (lf 1098977826827436180) (lf 1941675) (lf 102262098051079)) (node (node (lf 10268893333) (lf 16846143708) (lf 10268893333) (lf 10268893333)) (lf 8486430125394151096454) (lf 8523800679) (lf 963872580610506780)) (node (node (lf 999887088878010510) (lf 999906878945787918) (lf 999887088878010510) (lf 999887088878010510)) (lf 113813078204559) (lf 3178809) (lf 810742498443296812))) (node (node (node (lf 1253521) (lf 1022408384273760268) (lf 1253521) (lf 1253521)) (node (lf 1062944631225090188) (lf 122060555894810) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 122609909481630) (lf 8926396444)) (node (node (lf 14027071633) (lf 124809469231136) (lf 14027071633) (lf 14027071633)) (lf 137451504287914) (lf 893029) (lf 774706000279355420)) (node (node (lf 85232590957989897410068490) (lf 990876589812301836) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 14564270279) (lf 3416479) (lf 113256140750876)) (node (node (lf 11476983971) (lf 720657307998093332) (lf 11476983971) (lf 11476983971)) (lf 62128917192721) (lf 3457357) (lf 7600896323561772761134)))) (node (node (node (node (lf 155659) (lf 918833285667848244) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 122060555845652) (lf 1384489) (lf 1384489)) (lf 122610110881943) (lf 3506533)) (node (node (lf 7453250302387237781643) (lf 1022405086275698708) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 8560081975002093977638) (lf 1450033) (lf 1450033)) (lf 9003074085041039229092) (lf 1035922479140667399)) (node (node (lf 83418980840616371656237060) (lf 124809335144496) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 4765294659) (lf 62129454063665) (lf 1026915279751708700)) (node (node (lf 2214830101) (lf 6493929531958414721038) (lf 2214830101) (lf 2214830101)) (lf 14698504387) (lf 3293461) (lf 126450683084828))) (node (node (node (lf 172037) (lf 7600977394952135344186) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 120956345843734) (lf 15637815465) (lf 15637815465)) (lf 14564384921) (lf 3416479)) (node (node (lf 113809185431691) (lf 1022431474689376278) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466531) (lf 14899970110) (lf 1466531) (lf 1466531)) (lf 15638257893) (lf 98964972666932)) (node (node (lf 14429708439) (lf 124809335324742) (lf 14429708439) (lf 14429708439)) (lf 1630279) (lf 1859763) (lf 927840484519739420)) (node (node (lf 88521357615247) (lf 7674566188674247294990) (lf 88521357615247) (lf 88521357615247)) (lf 8707854109071898132620) (lf 3195173) (lf 981871586628550686))) (node (node (node (lf 139271) (lf 1035930176393625658) (lf 139271) (lf 139271)) (node (lf 3020201997) (lf 999889287564787738) (lf 3020201997) (lf 3020201997)) (lf 9224371956382669815962) (lf 98959536390151)) (node (node (lf 3288473613) (lf 124809469181978) (lf 3288473613) (lf 3288473613)) (lf 1458326) (lf 1958059) (lf 112157702848519)) (node (node (lf 14563877013) (lf 7674485122781442850828) (lf 14563877013) (lf 14563877013)) (lf 1646665) (lf 16443580633) (lf 1035930175722176540)) (node (node (lf 53328528793617) (lf 999917874062229518) (lf 53328528793617) (lf 53328528793617)) (lf 131406606491791) (lf 3309881) (lf 837764095133827116))) (node (node (node (lf 1646745) (lf 1022424876948422668) (lf 1646745) (lf 1646745)) (node (lf 26941189316623) (lf 120957016981536) (lf 26941189316623) (lf 26941189316623)) (lf 193520556703776) (lf 774706006252159006)) (node (node (lf 1812111379) (lf 1022424878559035428) (lf 1812111379) (lf 1812111379)) (lf 1126002723126591642) (lf 892973) (lf 927828389891653660)) (node (node (lf 120407194820747) (lf 999887087601975308) (lf 120407194820747) (lf 120407194820747)) (lf 15638012101) (lf 3227913) (lf 117653516222492)) (node (node (lf 99517413499043) (lf 999887088138846228) (lf 99517413499043) (lf 99517413499043)) (lf 941365585509941392) (lf 3440975) (lf 837765194645454894)))) (node (node (node (node (lf 1138821) (lf 98962489638964) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 693636810148102166) (lf 7046766631) (lf 7046766631)) (lf 999917878962176150) (lf 3375473)) (node (node (lf 81000833945388945089052676) (lf 1022424877485293588) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 122057602351152) (lf 11879702701) (lf 11879702701)) (lf 108203214782563297027211302) (lf 94566456066055)) (node (node (lf 98966046916740) (lf 15235514424) (lf 98966046916740) (lf 98966046916740)) (lf 8338874188302428700867) (lf 974965) (lf 810743593928343580)) (node (node (lf 18144022454295) (lf 990874390923231246) (lf 18144022454295) (lf 18144022454295)) (lf 12249124497688531386436) (lf 3277079) (lf 125351842578460))) (node (node (node (lf 1220741) (lf 918836586081779770) (lf 1220741) (lf 1220741)) (node (lf 12550774955) (lf 122055857520662) (lf 12550774955) (lf 12550774955)) (lf 190221619183642) (lf 3359103)) (node (node (lf 113811198697611) (lf 124809469149206) (lf 113811198697611) (lf 113811198697611)) (node (lf 1482805) (lf 122060556337232) (lf 1482805) (lf 1482805)) (lf 909421) (lf 98962489376775)) (node (node (lf 3825410071) (lf 124809335406672) (lf 3825410071) (lf 3825410071)) (lf 98531217785703672605851654) (lf 958565) (lf 98962489376796)) (node (node (lf 122606352326799) (lf 999890386271125518) (lf 122606352326799) (lf 122606352326799)) (lf 44535523106831) (lf 3162407) (lf 7895990184446622285868))) (node (node (node (lf 335889) (lf 113257214640206) (lf 335889) (lf 335889)) (node (lf 97318390243469) (lf 120956614279194) (lf 97318390243469) (lf 97318390243469)) (lf 14832845004) (lf 113254932381701)) (node (node (lf 5436219409) (lf 124805307629600) (lf 5436219409) (lf 5436219409)) (lf 1405154423310975000) (lf 2056363) (lf 117655261069319)) (node (node (lf 32437673631771) (lf 5903624713299868942348) (lf 32437673631771) (lf 32437673631771)) (lf 5436416069) (lf 2056379) (lf 112155823800348)) (node (node (lf 10625756950164750401552) (lf 990874391325884436) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 8781650092016033906830) (lf 3195205) (lf 918828889500385324))) (node (node (node (lf 1006739467) (lf 124809334849548) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510375) (lf 122060555943968) (lf 97318524510375) (lf 97318524510375)) (lf 1876195) (lf 86870344761374)) (node (node (lf 12013707411) (lf 124809469263908) (lf 12013707411) (lf 12013707411)) (lf 483357) (lf 7584211047) (lf 1026907583170199580)) (node (node (lf 837756402512576650) (lf 122055186432012) (lf 837756402512576650) (lf 837756402512576650)) (lf 8560262142083443769540) (lf 3195149) (lf 126450682986524)) (node (node (lf 8412490009117514285188) (lf 747678906165018644) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1728595) (lf 3277145) (lf 837765196658720814)))) (node (node (node (node (lf 1204363) (lf 981883682330198068) (lf 1204363) (lf 1204363)) (node (lf 3825606697) (lf 8559982887014198624278) (lf 3825606697) (lf 3825606697)) (lf 1777753) (lf 3506545)) (node (node (lf 774698310208405636) (lf 138003474448404) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879686289) (lf 120960238354488) (lf 11879686289) (lf 11879686289)) (lf 1071984270166999238) (lf 918829990421299246)) (node (node (lf 84023517438318590189256710) (lf 124809065988158) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97926090784102505085681668) (lf 2056437) (lf 963865983540641820)) (node (node (lf 34636831121431) (lf 6125012664882062114830) (lf 34636831121431) (lf 34636831121431)) (lf 114912724033677) (lf 3244315) (lf 6641602572536254922782))) (node (node (node (lf 122887) (lf 1035930175722389562) (lf 122887) (lf 122887)) (node (lf 11745452171) (lf 990906277297782806) (lf 11745452171) (lf 11745452171)) (lf 122610379350171) (lf 3473791)) (node (node (lf 7600842263877932630150) (lf 1022407285701640218) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3557072917) (lf 1958125) (lf 918836587491065914)) (node (node (lf 5972893717) (lf 124809335472216) (lf 5972893717) (lf 5972893717)) (lf 127007486173379) (lf 7852564533) (lf 98964502642716)) (node (node (lf 122606218043535) (lf 936826793187852302) (lf 122606218043535) (lf 122606218043535)) (lf 122609573945543) (lf 3211569) (lf 7896017206044386557996))) (node (node (node (lf 1187973) (lf 1022398488668962828) (lf 1187973) (lf 1187973)) (node (lf 792728653582860428) (lf 122056125956122) (lf 792728653582860428) (lf 792728653582860428)) (lf 122610245034143) (lf 5637373959)) (node (node (lf 14026940559) (lf 1022431475360464928) (lf 14026940559) (lf 14026940559)) (lf 1405154423310975000) (lf 7584194661) (lf 126452293746693)) (node (node (lf 50031738707979) (lf 999880490532110348) (lf 50031738707979) (lf 50031738707979)) (lf 7047094345) (lf 210015244697662) (lf 112158642372636)) (node (node (lf 2617548835) (lf 7674539170375017906196) (lf 2617548835) (lf 2617548835)) (lf 62127843434569) (lf 3211591) (lf 94566456492076))) (node (node (node (lf 10403029131) (lf 1022413881966198798) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 120957285367844) (lf 96218744414351) (lf 96218744414351)) (lf 1876069) (lf 810742499986800684)) (node (node (lf 14161207443) (lf 1022431475763118118) (lf 14161207443) (lf 14161207443)) (lf 368669) (lf 8523735143) (lf 783720896249823260)) (node (node (lf 981886983751221386) (lf 122060555780108) (lf 981886983751221386) (lf 981886983751221386)) (lf 6107553867) (lf 3162383) (lf 117654187327516)) (node (node (lf 88859811084653856798556166) (lf 972858889278521364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14430134467) (lf 3375457) (lf 837768492375031860))))) (node (node (node (node (node (lf 155655) (lf 837768494254080052) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 990899680093700116) (lf 15503515811) (lf 15503515811)) (lf 1761367) (lf 3391845)) (node (node (lf 13624270987) (lf 124809334865934) (lf 13624270987) (lf 13624270987)) (node (lf 1071953480082866318) (lf 1044956070835716132) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 130307766132901) (lf 94564442800135)) (node (node (lf 83417800140907063963435012) (lf 1022424879364341808) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1432213954964602910) (lf 16040911023) (lf 963864884028997660)) (node (node (lf 1946378261) (lf 999880490666328078) (lf 1946378261) (lf 1946378261)) (lf 13893198019) (lf 3195157) (lf 119853210615836))) (node (node (node (lf 1597603) (lf 1026919679543509044) (lf 1597603) (lf 1597603)) (node (lf 15637749927) (lf 999890386807996438) (lf 15637749927) (lf 15637749927)) (lf 12691792317210438467608) (lf 3219847)) (node (node (lf 43433863667727) (lf 1022408384944848918) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148170915) (lf 120960238354494) (lf 12148170915) (lf 12148170915)) (lf 57731273498697) (lf 95665028186119)) (node (node (lf 14429659287) (lf 124809335308356) (lf 14429659287) (lf 14429659287)) (lf 918844288368394372) (lf 2056403) (lf 95665967710236)) (node (node (lf 34636696838159) (lf 999883789201260558) (lf 34636696838159) (lf 34636696838159)) (lf 8707854109071898132676) (lf 3244321) (lf 7527109338470707314718))) (node (node (node (lf 1237127) (lf 102263037886522) (lf 1237127) (lf 1237127)) (node (lf 3288703013) (lf 7674566195271317061658) (lf 3288703013) (lf 3288703013)) (lf 9224371956933029675162) (lf 95666437472284)) (node (node (lf 3288473615) (lf 1022435873004388378) (lf 3288473615) (lf 3288473615)) (lf 1098977826827436180) (lf 1958115) (lf 102263507894330)) (node (node (lf 10805780631) (lf 127558584336488) (lf 10805780631) (lf 10805780631)) (lf 8486466154191170060422) (lf 8523800663) (lf 981886979388424220)) (node (node (lf 999886538786652302) (lf 990900779202691086) (lf 999886538786652302) (lf 999886538786652302)) (lf 122609439694991) (lf 3211577) (lf 810742499382820908))) (node (node (node (lf 1384593) (lf 1022413881831981068) (lf 1384593) (lf 1384593)) (node (lf 1062946280693858444) (lf 1044956070164627482) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 53332287299617) (lf 7516422151)) (node (node (lf 14027202705) (lf 1044959918857977888) (lf 14027202705) (lf 14027202705)) (lf 137451504287898) (lf 7315693645) (lf 783713199668314140)) (node (node (lf 102815008776339) (lf 999883789067042828) (lf 102815008776339) (lf 102815008776339)) (lf 15638012103) (lf 3514795) (lf 1035941170838618140)) (node (node (lf 1351717) (lf 720657308400746516) (lf 1351717) (lf 1351717)) (lf 114912858317001) (lf 3490125) (lf 837765193840148526)))) (node (node (node (node (lf 548875) (lf 8043708256622689763380) (lf 548875) (lf 548875)) (node (lf 2751782949) (lf 1044956069761974292) (lf 2751782949) (lf 2751782949)) (lf 119311441649815) (lf 3424615)) (node (node (lf 1155085) (lf 1022407285298987028) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 1044926379994841126) (lf 62125695688749) (lf 62125695688749)) (lf 9003056068993060733092) (lf 94566926385196)) (node (node (lf 810731505810817156) (lf 124807723647032) (lf 810731505810817156) (lf 810731505810817156)) (lf 13356277955) (lf 13577312605488510992464) (lf 1035922479140667420)) (node (node (lf 2214830093) (lf 675618013592076302) (lf 2214830093) (lf 2214830093)) (lf 14698504331) (lf 3162391) (lf 7516979228))) (node (node (node (lf 303109) (lf 918836584202731578) (lf 303109) (lf 303109)) (node (lf 3959808043) (lf 122055857471510) (lf 3959808043) (lf 3959808043)) (lf 119311374549144) (lf 3441021)) (node (node (lf 113811198713999) (lf 1022435872735952918) (lf 113811198713999) (lf 113811198713999)) (node (lf 1466515) (lf 990906280384790596) (lf 1466515) (lf 1466515)) (lf 15638257865) (lf 98961684070407)) (node (node (lf 7895918115861830975622) (lf 124809469542470) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 47834058006599) (lf 1728691) (lf 98961684070428)) (node (node (lf 122606352326811) (lf 990879888481452046) (lf 122606352326811) (lf 122606352326811)) (lf 8707854107422429315212) (lf 3227941) (lf 1035914784170360862))) (node (node (node (lf 204807) (lf 1035930177333149754) (lf 204807) (lf 204807)) (node (lf 97318390292645) (lf 747682204699901978) (lf 97318390292645) (lf 97318390292645)) (lf 14832845004) (lf 98965106622492)) (node (node (lf 5435957261) (lf 1044959918455324698) (lf 5435957261) (lf 5435957261)) (lf 11946737814) (lf 1859787) (lf 113257214492679)) (node (node (lf 14563942553) (lf 990869992742436876) (lf 14563942553) (lf 14563942553)) (lf 4899528773) (lf 1908953) (lf 102262098051100)) (node (node (lf 53328528777241) (lf 122060555796494) (lf 53328528777241) (lf 53328528777241)) (lf 8781650092566125297862) (lf 3391803) (lf 8412553061706957799468))) (node (node (node (lf 1646761) (lf 1022425976460066828) (lf 1646761) (lf 1646761)) (node (lf 34637904994319) (lf 122056528609312) (lf 34637904994319) (lf 34637904994319)) (lf 1585320401054597152) (lf 783713205506916382)) (node (node (lf 1812127763) (lf 1022431475628900388) (lf 1812127763) (lf 1812127763)) (lf 3959857197) (lf 15906676941) (lf 86867055984668)) (node (node (lf 120409073901723) (lf 891789696731381772) (lf 120409073901723) (lf 120409073901723)) (lf 14564335817) (lf 3260681) (lf 119852807913500)) (node (node (lf 125905692565667) (lf 6493992585651732906004) (lf 125905692565667) (lf 125905692565667)) (lf 114912791199888) (lf 3457359) (lf 8412553062806469427246)))) (node (node (node (node (lf 1335429) (lf 1026919677798547508) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 7674539171474529533974) (lf 3288670245) (lf 3288670245)) (lf 972895731106496662) (lf 3408241)) (node (node (lf 81000834017453136398098436) (lf 1022431474555158548) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879702697) (lf 990906279042613296) (lf 11879702697) (lf 11879702697)) (lf 131407277777063) (lf 810743599364210734)) (node (node (lf 98966248267908) (lf 16846127160) (lf 98966248267908) (lf 98966248267908)) (lf 1613893) (lf 958547) (lf 837765192095219740)) (node (node (lf 18144022454287) (lf 999881590177972238) (lf 18144022454287) (lf 18144022454287)) (lf 100344827885064449117683724) (lf 3293463) (lf 125352782102556))) (node (node (node (lf 1351813) (lf 918836587021303866) (lf 1351813) (lf 1351813)) (node (lf 11611234443) (lf 1044917583901868054) (lf 11611234443) (lf 11611234443)) (lf 190221619118106) (lf 3383707)) (node (node (lf 113811198828687) (lf 138003608682518) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639461) (lf 122060556402776) (lf 3825639461) (lf 3825639461)) (lf 893003) (lf 1026919680013271092)) (node (node (lf 5972893719) (lf 138003474939984) (lf 5972893719) (lf 5972893719)) (lf 127007486189767) (lf 958549) (lf 1026919677798285340)) (node (node (lf 87421577519247) (lf 792711603903922190) (lf 87421577519247) (lf 87421577519247)) (lf 12322920481182758551622) (lf 3211559) (lf 783720899605282860))) (node (node (node (lf 598057) (lf 8486529214475047567450) (lf 598057) (lf 598057)) (node (lf 130304007577765) (lf 122056125906970) (lf 130304007577765) (lf 130304007577765)) (lf 1810636) (lf 113254932381703)) (node (node (lf 9731956877) (lf 124805307678752) (lf 9731956877) (lf 9731956877)) (lf 171527639564312) (lf 1663147) (lf 1035953267547095140)) (node (node (lf 50029859676187) (lf 6051198665889813790732) (lf 50029859676187) (lf 50029859676187)) (lf 5973286981) (lf 25502318700) (lf 963882476215304220)) (node (node (lf 10805829785) (lf 999881590580625428) (lf 10805829785) (lf 10805829785)) (lf 1712209) (lf 3227973) (lf 94564443127852))) (node (node (node (lf 1812045835) (lf 124809469067276) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510351) (lf 792723698129174564) (lf 97318524510351) (lf 97318524510351)) (lf 1892579) (lf 86869874556935)) (node (node (lf 14161191059) (lf 1044959919126413348) (lf 14161191059) (lf 14161191059)) (lf 3557138461) (lf 8523751535) (lf 1035914782559158300)) (node (node (lf 981871590588432522) (lf 990899679556829196) (lf 981871590588432522) (lf 981871590588432522)) (lf 1663051) (lf 3244301) (lf 7516880924)) (node (node (lf 8412526037914533249156) (lf 792714902036152340) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6107603027) (lf 3359067) (lf 1026916379263664174)))) (node (node (node (node (lf 1335435) (lf 1026919677798645812) (lf 1335435) (lf 1335435)) (node (lf 7046832169) (lf 720658407912374294) (lf 7046832169) (lf 7046832169)) (lf 53332287348821) (lf 3424627)) (node (node (lf 918813498284261508) (lf 124809469132820) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 797232803100295312) (lf 122059749982264) (lf 797232803100295312) (lf 797232803100295312)) (lf 1071984270166999206) (lf 927837189676056622)) (node (node (lf 10256777031044749778950) (lf 16846127166) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 97926681079912863791333380) (lf 2007267) (lf 981880382318559260)) (node (node (lf 34636831121423) (lf 6493947546356924235790) (lf 34636831121423) (lf 34636831121423)) (lf 121510062301325) (lf 3277083) (lf 6862963501421172195358))) (node (node (node (lf 188423) (lf 8486466146488078221370) (lf 188423) (lf 188423)) (node (lf 12550758563) (lf 999913476552523798) (lf 12550758563) (lf 12550758563)) (lf 122610245066955) (lf 3506559)) (node (node (lf 7600842271574514024582) (lf 1022413882771505178) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 99517749035156) (lf 1941731) (lf 102263507550266)) (node (node (lf 3825475609) (lf 138003475005528) (lf 3825475609) (lf 3825475609)) (lf 127008023044291) (lf 2007269) (lf 918836583665713180)) (node (node (lf 720663361889681550) (lf 120955809021966) (lf 720663361889681550) (lf 720663361889681550)) (lf 114912858267791) (lf 3244337) (lf 8043591158634331406380))) (node (node (node (lf 1253509) (lf 1022401787203895308) (lf 1253509) (lf 1253509)) (node (lf 1062946280693907620) (lf 1044919782925123610) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 122609976598687) (lf 117653515763717)) (node (node (lf 10805715085) (lf 1022435873407041568) (lf 10805715085) (lf 10805715085)) (lf 4228341787) (lf 925805) (lf 126452763705446)) (node (node (lf 85232590831888008332066826) (lf 990874390789013516) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 7047159881) (lf 210015244632126) (lf 113255335444508)) (node (node (lf 11208532131) (lf 990876590349172756) (lf 11208532131) (lf 11208532131)) (lf 62128917192783) (lf 3260743) (lf 6862999539014284247086))) (node (node (node (lf 11476770955) (lf 1022424877082640398) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 1044925280483213348) (lf 131403384938639) (lf 131403384938639)) (lf 57731139018789) (lf 837764097616855084)) (node (node (lf 12013756563) (lf 124809335062566) (lf 12013756563) (lf 12013756563)) (lf 34638576082975) (lf 7449927759) (lf 810742494416699420)) (node (node (lf 18143888236565) (lf 1044956069225103372) (lf 18143888236565) (lf 18143888236565)) (lf 6107521091) (lf 3211535) (lf 1026938369496236060)) (node (node (lf 11745435815) (lf 120956211626004) (lf 11745435815) (lf 11745435815)) (lf 14430134419) (lf 3408225) (lf 7896044232040197341236))))))
set_option maxRecDepth 524288 in
private def p16759 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc7a18ec03106390c860188320812700ac04940958056025204bc02b012d047601f811c823f00fc08f411b807e046a085c02d021502a601e80a8815700f405541fd808207f20fdc04103f50436016810c821300b4084433580860cd2199c0430665178e31685e28bc318b430345a18c6e16822ecc6130bb116e630985b88b63184c2d845798c2615e22e0c6130b81160e30985828bbf184c2ef45d78c42175a2c9c6210b25162631085888bb718142f344bb8c3612ea2eac61b0c31174e2e985da8b87174c2f045b58bf6170a2d9c5fb0b65004e31380128b37189c2ea45738c4e166a2b8c6250b6901662b980588ad715c402c45638ad60162009c5630025120e23884829717012c5c54abf808a2afa13dc22504f52d4e23a8b52892f012c24b4b3b8aa62cea0b1c55302c52c4e2aa8b129613088c5844aff806a2bfa105c04904150d1e02583468697012c1a5434580960d121a1c04b06850d2602583489573012c55c41f5806e07d2224c5530891111e2a98446889b154c22644458aa61112225c5530895028601980a0813f00cc04f431588f20c5208ac0350229044601a8110817b011405e40bf808a02fa250c47709412bbe01a8aee825f011c09740b9808a02e205dc0450175028e01980a2822700d40894b99806a045a246c4750919123e23a848e893f11dc24f449d88ee12720f9c03703e507de01b81f683f300dc0fc432980720ca2193c039064d0cae01c832a85cb155417242e78aaa0b9a248c4750921145e2a9851696a301245a84ac580722b125cbc0b9010a2e5604384d8972710f40bc4b9189a2090411f8531171f0ff41ff8028971b1344267808d16812e2e189834497130de41ec83b8970f049c5c3461f80420e2c30f4b87885a10625b4ca49144206844d7462b96d218aa5c0c37d158d18be0c288ba8bdf186c2f746238a8200d401b82a305890bb613b82ec8c1f01645c080968bdb183c31185ec8c17186c305456d8c4215b402c46098c12188c31745f38be6163e312858e8b0f189c2c34b8585e21f325c1c7c705e21f42214c35708512e065bd856a96ff169c0ea4b1981d604722bacb190ae9187e1a383d48a37188c30f851a96fb168c2bec6250af92dee313857496f3011c02482ce96ef0bcc178867a8b5f18842d7417b81ba01c20bcc17b003a05e25bacac70a6e12dc2ab4b738a2e112c26c8403080208dc119802896e3072c23645f18c0a17c25b7c0e700e12db6288828d05052dae1fc843496d318b42ff45e98c6e17a25a4c5350aad2b062a284fd0ab12afe06d80ba8a2f133c295844a886f145c21b42eb8aaa2afc1758ac105620acc5a445998c4a16625b3c5a90adf15bc02c4abf8aaa135c11f8241157d2d962d385c98c4217225b1c16f159117362fd85cc96c313dc2b4461189ee156225dc61109752d1e2aa852f05620acc5a3844c8acb15943154ad185562cb2174c55504760ba22fbc0b707a515a628b84370bee15642b4851515a12d0e31b85f6886f10dc21a84b9168518d6034806d03b5180e1a08aba8bf314042af45178c6a18e42b485650c5217e428b45678ace180a58fc059163e0b7228bc437086a12dc28b855696bf14dc2ab4ac98aaa2b225aec55505d92d6e2aa816f16752d6609682d296af0e2c1c38028892b11cc24a4b5588ee14141a084a096a7089c111848c96a311dc23d820a969f13ac56ecb4f0aae18a42b485f70c6a2b725a7c37d0a02145428b8559169b0fbc2194b4b8c5a17e25a4c38f168f0e340144b45846a2b4a1f7c3ef0bf12cae595863a968714642ac4b4188f211ec0144b3f8aaa0aac1764b3d8aaa05bc1744b3b87f6116c2264b398a8e156259bc6310bcb186c2f24b358a222cce315862d0c2d2cc65618614965f0aac567c555159d2cb609682cc8ac3158431a4b2b8c46183a594c4df0aad2c9e1fd845b025a106a592c559164718d42b48ad18c52155a264c4cd09922b422ddc5f70ac318dc3144273845e0c0413985610b76186c31e4b2185b6016458fc5cb0adf184c2b74b1d855e14c407e82cc892f0c3c1a2427b8092125c13d820a859300dc11181df03ed0afe15f852305912c6e2c38b198c4e16920b1c3fb088d05860b1800d02c12c5e06581d2962b03dc07a853096270a941724b1185460b32087c03505460abc0874b0f806a150408b4b0d88ee126c26c4b0b83be07d40f9854305852c260ef81f4960f0124118823304152c16112822304bd2c0e27784b29603155411a84d895ff03cc0874afd843a0b5257dc23109e60e1426c4af986c60ef41f84af780960d9c0384af5813a027c279825e813b00cc04e45ad8c4e16b2579c37100e12bc60b78ae495df03c408a4aed82d205b40144aeb8ab22b5c23443ef8aca18e21f5c3eb00d20fba574c3d906f20e6255ecabd08992b9e1ec846c95cb155411a82e8858f0a941634ae3883e11a2245c47509152b862c986210b012b7e2a9838508952b76280837d0ab214642194adb8a8e14042ac4ad9855614c256bcac30bf92b562a983fb08b20e242264ad38aaa2b4615582e48b9f18e431685ce959f08ec1724acd8bee17e42b485650c5218e425ac557096a1562565c1cb08d52b2615582e6958f0fdc2194ac5861e0d8429f832a958718dc31a4ac1889614bc1754abf88962af6200840300512aee23b85070412128255cc3130695) (q (ReplayFast.packedGroup 6 0x3ac08d435d86ba24ac1aa893a97d70af45f54c9b828204e444c4c998ade162c08440b981ae01ec05c4c97806e00cc1324c95803a0442649c0cb192301dc0494bf188ea11ec5f84c8d991a0b0a647c52d191b0b34645c14501e20442447c2b9056e223a644c39f013d0d761ae83591245321e0c681831115321606580d310e1300e2c38c02881706342054c8380f602f2205c18f10b90a4e286829286cb0d94205494191ca24e4233894099032264233889698ff23640bf88c298fb24d4286890c98f706ac1664c7982962e6263bc0f3022931d6488890f072621a2639c133023931c64708c6f926a119c49e4c578a5a315a636c47508f608ac0fb4c6b91b2101446f4c6988ea11e4195440b88ee11e42058346852709b4149464f8c96193c0384c67828e0b325bcc52d16f1313601a8c4c98cb14b41664c6386d20caa630c47508ee1cec39c84a50e6d314e629872e98bf21d40c5889a98bb312c2a84c5b844e2fca3c6c78d094a1e3a60ac0e318292e765ce829098b30b241414c5782560b3a62ac16d02d22d02629c8d511a20aec4464c51925e250420488b4989f08941054c4d81e601f45a04c4b88ea11dc624c06d00d612ca623c371188b039c1f847d58a861f52621c4bd098a0a1a620c2c9187230fe278848a987b0c3c1954c3b87120f4a61cc1df03e530de070809c986b0aac1664c2f856208fc1724bc7892208ac2454bb189e609925d3c173176d2dfe0a68afe968f2f1c2984b2381ca2ec23f0c0d9173d1c7e0238045038d10d621a87248c2705bc38f816f0c262d7238fc52f0e3d184e26b823f0482184a2edc31b0bb510ce2a383f908651c8e0a3812e886b10d4393471f889a0e3c5a3471d985e18a237ec341082519262b68b7e8c8f2d6c0b784d716b9146626f8b22886b30d428c85450a8e1c8c38e847705561f843148b43174e1bf421a854105f21c5221ac2ab0c8e19242aa8ad917220fec5ae871f02a610d261ac4f70ab218e42b287e0986705bc1734c31840e00a2617cac3158118361c28b3a8b7b0334148809316f616f22edc481072a176c3064c2d86da0ca2615c4ad0aa130a627b84e107c2143a38dc5370e352e5e251828d0a211ece26f87b30aae0bd429b87e68f67137c2ab82fd0a6e2d143d947f783e213c412f45e18bc2185a3f0c7e109be2d7c3f382f50e351f8626f8b5f0aae14cc29a85390fee1f84152871b05fa2e5c3d94b31966215623eac4f10fa92fbe1518b2c8243008c00e812117dd309e062819703a5309615d81ea81f703f407d8530984701ec06b809d013e2fd405c8bbf870214245df4c218a0e0a0a60fc4a109650ec61d884c30751307608382d5183717342c64c19829604420fec49303f928ee1b883f28ba703b40bf81088ad7010c01f8a3a852715ac2da82928af7174c2bd4c1781ce0fca60ac39f07e5304e07183f0982312f426583ac977f13cc5df4c0f80de019c1f84b3589be2cd21a9c3530ad9303615182ca9817141c104849e8b13130c26b825e8b0302ac2c48580981303fc2984c0781d60422602c2a30a61078e0f181f69807041c0068092980303cc0884bff89120caa5fec07d013d05de04481768b6716cc2c64bfb80ea02ac04a8b7b0afd2fe6157802897ef03bc0af811d0b2616725fac07b01ae02ea5f9c52d059d2fc611481f6966b2cd42ab4bdb96ae2f6a5f7cb8f08292fb6297841497d707740f54be984aa07d25f3c8a117cb0af447b4ad78abe2b5c2364ad98aaa2b625f1c14d17312f860a7842f00d2076a5ddc53717752f7e2828bdd840e12822c8c5870b212f6e28284d897b3035c051455b8a06156a4d5c1a113552f5e38882f90e7510962b785f508490b4e10482d297ab03e40974bd380ca04425e8c5050682127229ec1e90a7a120a5e7c3050ab92f3618285030abd2f2e1518b729793179c155855509920b94567830b09a208fc112853104162f1e2a4849c978b0ab41054bc385460b025e0c231050d2efe11884d889db13ac27643f782ae0fdc21a45bf8b7e172416e4bbd8a862e5a5ddc5570ac215725dcc2f50f3512e628284b88fab07c424644ed89da1f525dbc241167d2ed611d8b1296cf2d9c0e94bb389ae098a5d8c0df07552ebe17d880785ea201a5d6c4ef03e92eae033806b03b51f1617d82fd0f892e2603283f2969314042fc83d916922e225d4c5870ac518860f884f1092116ee29b8b190b7618825d3c23505c92d260cf846c964b13945a44acd846a2c4a2ffc3f70bfd12e61a083ce896b14dc2a3841f096a11aa25bc311064d10ce5668433096e12e459245ff8a6e2dd456684330c722e9a25ac5ff0bfa159456184b4974f12e42ac4ba589460cb424e4abd96320f6455e8632974714dc58c4ba1863a174c02c432589de0c942454b9f810602e25cec5b50ad52e6e25e848a85c7139c1714b9783e20b025bacb4b0aca2dd25b9c54105850a6604180ba852f0a6414b8070963313ac2ab4b0b8b76155a57ac0e503b52af62b384688c6f0874590462d845a12ca313c29d053601c2312c3fb08890b8e18d8480845f08bc171462186f62b1a307c02b0c1d187e2a98b728c3701145cb46198032187a309c5531579181e01b8b0a8c0b00cc57a42738a0609ca176c55505d917ee01f8b188bcf0aac16541178066045a240c4710901041e016810683d700bc0f5431f8062) (ReplayFast.packedGroup 6 0x2ea65d4810a9b0b0d0420d4d8387be11a26c0c50110211eb6127825709b105660ac87ac9aff30842504d7d80ca0a7a6bdc33b0629215627b850110a91fde14a87f69af3008c0ba4ba586f2143c5d283b696d7158456d416387f611345b58162840b08e41024b6b870a115a3fbc2310fed2ce663b811505660b9a1f7cb6b07de2ce26bbc4f716710b3e15482ce9aeb0fec56c4d73811205d22fbc0b70a1217dc26b82869ad313341314d679ace35a2101c203059535962978bf9071a1132401cd65100535c63798b450f430bf43d04d6f8de60bd43d4449589fa12523eecb4505fa1f726b6cb2f185e082a6b5c70b05f21cd2303cb4505562c441658c8b0c0d35a640182fb0e91359e17a82f10e69359617987c0973708c414a8b9a994f08946534d63844a0a7a6b0c3fb025a116c20a4bf9855a2fe264bc4d7071a0e3c64b80289abb0e246ae4d5f8eb20c6c3c54d5d88ba1122692c1451a49350e28b8d430895356e0b9817116812c2e5858b809a8710042018d4309b135664df8a33033629b269bc0891a6d258e0c889629aaf25ec5fd89ca9aab036430d4d53899e14c2141c2a70a61081610282829aa315042a84d4f8a4215426a6c5230aa1352e1bc84ba9a9306844e745b98092012c25041fb83f616e42ca4d4780de082a6a2c1df04152c5658a81149a8708f411c80289a830f6c1ca4d3f981205d25e1c541178511ce23984ff0975181e30382be86470fec29841f3804e0c8c0f94d3589f234d269ec07d02f934ee10482ca9a730e4c5044d37981205f269ac3db0a1d34ce2f0850e9a63130c26b826487530ec41b083a89a5f00dc019825c9a5b008401281749a570c446954497892e1f54695c36d064d34a666182cc9a4f17542894cd380fe027a27dc4fb0a213086025833f00512f1e0718d00973708246104b9799a61112045c08b00fa0eb25a9cb53041507ce2488bc703e52d365cd849c8bef14242fb43f996720fe45a6449f80fa0282141c50705062e5c24f4d2581e204ba690c1e71a3f139429a848299ef111c2248403071e00a2676c401071a1112669c52b09b12db62838c0b0412128c5b64ccf9576302c1b38342999704cc6694bdb88ee2f6a16cc13505b12d1e23b8b46983b04ec60e4b918aaa2e42664c35f1a3d33065a88cec995f12fc657412180be0482613c13f184d181e1118606996b04ec66043a1873e0e825f5c0c9199d0d661ac8cca823b04dc08e420f841e2faa653c0db19692fee0618bfa83fb08540fe4c2584323092649c22b1a41320e25f8ca698d306046494be984522fa2276c4df09d917ee09885fa822f052c08b4717886a1c5a61ec07b19912e560a58c0096130d8461e462181ae320a2a1c36b18d1125e2a1862088230d8424b42a9806e2c22153c2a9054d02b61518bbc802b14141a084a104022f7c5e882ab0aaa11dc5a384af059a0ffc2088b8f024e2d5c1ea80ad002915ee11481f2891b0c9c67b832a863f038c05142778a7e123204bc0db017a09dc5ca405780ae015404b857b063d30c60248c30853303741e181bb0531348e28483d09a4312240fb4d1f8442050c2b645d78062175c2b6800b063934760708d008007036c5cf40018002000c0af4cf996f633e268dc0e3073e2ff268cc4bd099a097a579c22d15e50226045808909b1345e073822d053d345607283f2854f0a9c014439586f20e52689cb330a2534461b18344851315f42c780ab001a046a140c289099a0a02687c53f0aa134361528b728743154c1d0807d0a2e01fa67fccff074d342e20184449a130bcc3a443a987520eb42778c3c9a0f052c0888c0101ee112a682c5230599340e06f8d0180fa027267fc4f3013a0ec267ec44b035e1112312c45b0c4904260758108980f04c460342d985b233ee64e811a981304046044cf980ea030c04a4cf789de123267ac1dd03f533ce01883550add333e03c8cce99e306cc0ed444f887a113a644c0e3191133be0c98c22996f0aec16e4267857632da12ec25d098a099a676c2af0a6133ae0d68c2299d310f42284ce786da0caa672c367068d2c6e0838b1b03a5338e06f809c99c30c3c1b0832699bf01dc04a4cdd82360b6c64ec5cd0b2d042609881091939336e0d58bd499b301d406180aa99af01ec06b809e8c0b01f4302435381e6164200cc04306a5005600a801900e1174e2e9811099ab2c540884c0396f6300a086cc1b0219334e01f819516cd174e5878b14810304e42e9407f80fe020426c4cd186de0524206842e97ff0db45ff4c39844630e2667c3b5015532660168c98999b1d2c178873699970c3424983349993035c04e4cc78066037c0384cc586de0fca1e2c3c507961362661c1b917a90476204811c998303b415d8106997f009c19e820a997b084c16a4cbb86ce12645c54cb98b9a0b5207ec41101fa04ba65bc21905a916460a68110821316440844277810a09dc05e4af381ce2bca65ac2790416007c05e4cb380f202a24a9c18d0306254a373c6fb0dd60c043734cb1831e060c42f4caf89a211d423d8ca7013e019c07081f704bd21c6438846710e5246e48e8467123532b60418b408f1b1e343c548c7918e119c4624ca789a2329a655c91108ce244a447c88f11d60af44494ca9818a220a653c26517e2098a652c88d027a237a651c393019e025a650c2b90276041a64fc131193b))) (q (q (ReplayFast.packedGroup 6 0x248c0e7890f027615bc02088f9000e243c23a82c3059223b415d864c839f0d341ad8351039e2492161c2b51839006600c88c301da243c09d80cd020e16342e685a905a9033615c890e8033243c15c81030a5a147c434886d003223b41628c83049a1bfa00cc01911b221a443680cd121e16a409d802d08ea11dc23d82c318da07e4164892b048623e460180410ac61ce42538736858714b4081851f058503360668309120d006600c80c510f916a623a8477041a0884495837109650066487813b1116243c2d385a90b8222444768019056a172200cc90f020621cc483821d027600b423a847708f611e463681f9059207dc495824311f201bc00c8291124209b41a283bf10fd17264878103112223b44398907043a169c2e4813b05a922462d385c904cf04ec133488b83a624640cf887d92520a6443f48699a36249a107c92308ea11ec06a80c9019e241c43f886d17d221a44768243041d073e0e7892090e714b428f82c317e121a603d8c3690b30314068887c90a313d459a484b9236235a414c03508f611e404180f30051209e2d181d2904b1f4440482f50e791f4617d82f10ea11ebe45388b9092622aa317c62f0e251b8623b8479068e11641a246df90da21cc202885c8dbb31ac446467782ce05ac5a046379122242a317c2f305fa1d42143c2870c2f062c0c0888a8ba32e0c17c82f31011103e45e88bf0492217a183c8d1056e2352143c62f1119074610c821d11d1073e23b8479081e0d1a0e6c28703b502c641386dd18ca02c42a78c8b122614b428f82c3113231b441282bb11e102c636e854f10a2212c36e8c651b5e312c2518b79104e137c23b89130162076c46f813f039e1e6433586690df613d40e681d10a1e14441f1863683a3185c2b2884f0ef1073e0ed88df0a6a137c23b81cb164a1ebc31884f50c16175459a8481043a073a058c52d08ea11dc0c982cb025224741138b51096609a40318371060e2d0449885d100e602c41f28583015222120e7c47703b6237c0e781cb03a20b6c33b87af0b9613d4679850e8dbb323c29682cd10a21f44473882910a21f444738b79104e11dc25284a909561b7437088590dbe2c94319856715961ebc0948b4108d6073c0e88b21112605fc0c588c100fa21a2473c47508ee1e6425287968fa3147c29684750fa2319464582c30e7a36d45f347d196f214b43e888e7059a2c1464588a0960b11ec23c817f0316233c43c807d01f200cc01447d189a214b41848ad3059a0b2c17e82f5160a1f426dcc51f19ce15426dbc52d1b67147c6d948278a5a147c4138db3991e0b0a425c4750f2e20a6268847505ea2b4c425482788ea20a441382fb0f2d20a66db8c6515de223c20e8db30a3e15446328aef1b5e312c29a885109be14b423b88251052206427a8b5f083e18c440d860b0baa2cb4240850f03b61014233888c9b6f14b423a8db585920b2a6d9c51f1b63128c2a84891912210144834daf88ea11dc6d6c06900ce12ca571c47708f22b8a6d5c535166936a6296827905950a1e26384d118ca06c41434c7d98fa251a6d3c8f308fe249a627cc4f059532b607c8cac9b4b03641434b0589a211d425f847b04be2c140fb8bb999162f2a428c4d115a62ee44284da3819604e40c581d282f70dbc0bd4b2b89be2b7224acac116561252013c027040e0d126d0c2f905fa193a13bc4f1095a09da6cfcbf90a61363e2728ac1094a363c31e4cf799da2bb467b42a5854a30ca5e7cd251795191e1558646908b0c6c42245cf855a14c2117c303179e173c117497388be070219ac9730322280a02cc33500b136662978d9a9b2b065c4e04d5386c60d1a141c5410aa6133c1c7828296cb154c6a9844c8563038c51d41d596ca07520fac22b03e908fe158823f16b9323615582c098770e3418a45ed80fa00a2191c55306450eee24a85ed07750b062a082c097bf0a8c59bc54119192c6e00481ea96170bd43b84ae386ce0d12304c4e516150b8e30482e292ef322c58846098c122e8a2cbccb90b2d0fe61c28aed16750dee1bd83f8909f13945af484d8682361425c8bdf02562d5a422c09112ed210e31e8bcc900b137418d8805174520fe2a385fe907b0c042af483989ee157a315c3df16be18ac5714805966e35023f8c13916351eae1c4844c8e9b137c5af45a1870a113225ac3ab08ad0fde2918d3a86770cec20d437d89be155c3148ac30c2106a61be8d94814b20f44228d9f1b3218cc2b3846d1b3e20f442288050f56213c6cc86330ace11ac20e862915862f343f885a11686213425a883f07ae0f7c41c85090e9a0fdc42183fb08b22b5461d841502a6029408c81a89b3f211440287ab03961d326cac50107f120164278805107e151c42684df0c2218e42b28d949b3b0f7c26f84690c56155a6cdc123059936665af84df10992dd62af8b750c71365e2b08ba2900b04b4588880505f61d326cacb5f1079364e00f802302f92bfe0a58afe975304f40768ba89a3f128c613cd1f0c122c920f9c4ef03e5048602d81208a7b060c61344958a8a1252171c53b05c513a6274853c9b130a546c44d918c6217941ec83949b1f17546c6c4f907be143a194c30f06512bee27b850e8b87154c23b850715f50cd62e1833483bf077c6494d4b89d6352a6c5c4cb075d1bf622f86fc9b1308c412f4d87816e0a545e0c5091781) (ReplayFast.packedGroup 6 0x1d1406087410a4203c405286fd0c061bac5e6871682bb1d443a78d770c72159429f8743109e1d2a060c0c10e8a1d4429f87430e962dac42740c18e9214cc0608d9d0e9d030606080a501e31d4429f87430e962b042b0884e818310743a885330a7e1d0c3a58609109e1d1c3148ac31ac21bac5e683f70e2d01ee27385da80a7115c2d0845080273194065801306ca32142a18879018a216c16a8865018221bc2498053008a32b403d4053800e11d423b803700a61b5a03dc01301960d94062885b05aa2194642854310f20304437849309a214b423b885f16ba029416f886a80a711fc431401386ca034c029847508f600cc5f4801305b223bc022807b05aa2d0447e80e903f603c40ae88970b1a0af42e68cbd122107ee0098365041e0b620aec033001a03c46438897057a041a009c15d18ca03140098cd1111105761b28543050903061df85708027004c68d82991285004e022803300f62d041b282d50a8611ec23a8be9009a030429681fb06b22afc05e826905da05742b8812901d2001c267852b08ee228c45288a711561ebc64481dd061a07f4052844b002616da2b8c47708f234420aec36500f603041ac80bd04d207ec0228033168203a416a854308f611d45f4805300aa22e448188cf11ee03c4450817f02ba041c2c2857119e90d66022803300f62d0407483650a8611ec23a8be907660f0c1df835882bb228423d847517d22f92009c007006211d423b81dd08fe004c0ae885686b314b428f852b16ca0d9416a804d000e00c4268847508ee240447a88cd125e25240ee830d08fe124c1ac88570bba004c5ae815d1091150e1b881cc83f70d9403d804500662d0423d847517d203a4644836505aa014c02a80c111e623fc46481dd032a150c05e826903f6046a2a1c3c312850d9606880d310b20d94484807b19122432253c56316f6060466f442782fe03b464c43b588ea11dc25943318eda1dd4198875e86eb23240bf889a81e3011c0784373830623221b2c0d10196219a1adc043008223ea1a5c13f12250b660698ca88587087460e420f85aa2fca0e6c47508ee18b20b2c8bb03122182003c00708ea11e42a18db882bf14d4219411d8366319203bc939076a24ba039c14719b5003602380f90019006606f81da802333e42d240079252001c44a847708f2083c2188165124e10f4461801111b2052c00c8073032611740da81b3069621fc454892100f203bc0af859d0b3e164c2c1811d17d62494491836f085d01ce00c8007112a004446c814b1252083c493843d1186059426384cf03b618d469280e501b21b84454892307a221fc03989208033001c44a801111b2052c494820f124e10f4461816508b611640ed863501be039406c86e10032248c43f8921115201ce1da81a10dd90046003889500220b0c49281411252083c493843d1186059421881cd06b60b64370892108121df45fb846700e601dc4918c8910d90d6e218840706b62fdc03c887e85b30b0c16c837105090b661a681cd05862494494820f124e10f4461816508ee11e449184670de6109c22e834b06e90b0e494820f124e10f44618165000e22540a68c8b115204cc0e682c310fe0d6c16c842e86b710c4203845b08b22fdc5fa807710d90b660038895191622a40e68be3056a164407483731256243c11082d88587001c44a89270b2203a464588a912520d94490814d041e10f44618165086201e40af8bf70b3e101c2c1842f17d60dbc4914165924e083c4948007112a10f4461816518320d6a0b2c929041e10f44618165003a32240c4886c82cb083c2188929000e225423b847912460b0c46c814b094e10f446185ad01be076c678819308ba06d422d88a9069621fc48c80ef124201e45f5857f0ae60b7c0b245ad894e16a626784bf0969129e00388950586236410784cf1a0d0b0e49389290586083a213c141039a03bc25384270be631ca253c47708f2101c2048ce512410b0e21e82c286b7060c46c4351873e115a161c183118507360038895032a066c46181cd10fd03c60788b408527325404e42858a3e1542107c451124d073e0358c00839b011441440cd88ee11e46a94019829600d402380f1171a06c406c81da8023322c454400792520044003801918fe33a44934019803214b406681039756040c16540cd9232033400c8907121e04ec296819305960b3457e81cd03621714461887f0afa031c1378cb2839b14b40818c7b1755040e26384d116a236942968c67039900661848011000e063446c4011921e040c10e8219120e21cc476400798ca243c09d820f0b96001c65b88ec801b11ec23c80330bd9001e00c8923058600b40e7890f0276001c43f803d0ac62dec107858b008e040c26384d108ea11ec23c803710e6241c00882b5020e03a400680ed0052230c03e886d0126090c0fa82a9125623e4142850d04da1c92008c10310e6241c01e890f027600b423a847b059231b40fc88f91256090c1494007841e162c023890f0276001c4768037195a230c07682b9020d001e107858b06a2241c00c89230586073c023890f027600b415d8cb5020e230c0038011195a158c01985ad10da09240f54351921e040c43988ed196a230c0db8da900050b0e06a80d3120e0c2446c420f8032248c2d882c301aa0324107890710fe23e416ac22504f22d42161c02d0032)) (q (ReplayFast.packedGroup 6 0x9c00b8037008200cc33c803505f21a5a019c037006a017c17c826909be13dc02f828f002e017401b8b290c62175428983d70a3200cc01c80610d660e141d584c5179a2cf433840618d5a09a400b805d0a3200dc41f86b115a22f34338405f84d2005c02e851904d2005c01b804100be35dc341405f802e00dc0208ad1179a19b201bc0d70c4600dc5bb867e806f005c02e826909ee13cc26f8033006e00e412e8d31051a0eac1eb8d131651017629985370a6a083c3694041806600dc11a8bb0802f005c01a8040802f010402f805d00c2018c00b8b451b42191200bc04100be01740308063002e2d146d0867a802f0bdc0208017168a1a12020c6230082013617882f50c950106360801784d213dc0208017009a1af417881ea809b188c13484df09ee0f840208017009a2e8c31885d50a260a3402e806307e6024435484570ca204140f24091806600dc12e8b768083137c01b80390c7a18e42ea85650e9a1b241f08b1903f6143c2998040802f09a426f84f7004e35dc00b869d0d421a8c1f08ba30c6218cc2f785d50ace143c251809115a219ba048c02716922b0434f8bd10d49005e1348d7709be13dc00b86d10d962e8c1f086310baa144c5a2828f0d05005e5e68ad10c4619d43398b45002e115c0484017804e005c01b803900c2179c105853f095a123a134c27304d21a3a139c03705e60be43618c8d0d7109a65a286c305ea199201ac035006e15041634257825a0b42127c63d0baa2bea107c037007213bc24841fd89ee14420fdc5351631009e0138b2f01af188c06b402783f62ed4013867b05f619120fdc0270cfe188c5bb41eb8c461aaa048c05f00ba00cc01c806100c6024433d86b7108a193a048c035006e00e4048831b1502281c0f481050c89024601a80330d12198c048810512b5079601a80330072256c69c8a0681af0be417986a8817f0aac69d405180a20eba057c1a11445025e15e8a68812729144d58a1e810f137c315405187020fc2027c13f13f9013635f82f50cb50106251848f0da500ee2a082a30645009e14a8d2e8013010401e856b144e265c013804d00762584028804f09de0aa40428a251486021c51582490d221a2c004847f147e0e6c51c408781b6358a027c03d132e15ac0278a3f01ba07f2027c04f14860024043404f809e014401d8961009a009c01e89970082289c1138485090e28e451283930d02092451580db053d021e028803b12c21a4436680910ccd013e028803b12c20104513856b055202145128a4300121b64366847f009e0ca451c4051807625840138041144e15ac27984f1010a290c0288363009e28fc00486cc80a3009c27884f3007a265c2b583291472014451f80dd012501462b58041144e009c2788085148613cc01d896100120e4c366403b809a009c01e89970082289c2b58621077e28fc02884f304b613c451280851486002401d86d8810b089c1b384990965014601e8c3d132d013e1b18361147e0e4c51c404d8082289c0ff8209007a265c13c8a2b04d200140288d6d009e0134511808512c216f40c8818913ae286c0798083035a05d2042c041144e00f44cb82791456013c66b8041144e0824013804309e61a5424a868c809b0104513803d132e09e4515804f010a0132027c027007a265c0208a270486091c1258a2512c20aa42778bd8809b00f44cb8041144e09e45158269000a01340278051116e22d414885b50b5616f40e98cef12c10216013803d132e063c4b08a41074a335a01dc47f14720d841944027807a265c0208a270ad622dc45a803b00d2009c13e827f015e07ac26c4027810a28d401e89970076037451f806700d20104513856b116e22d41e28027041612645868a43010e0c4c00486a7017e0d0c371830115a21b12042c03d132e00ec06d8a2b146a037451f80d712c2019c0208a270ad622d426684d703ca082c24c8a4300121a9c371830116221b14580869118720924512403b807a265c0208a270ad622dc04b81fb077e28fc12784990682290c004803b0d4e1b542a38273186a1b1201dc56b007a265c45b8041144e025c0fd824f116a0f2c30d83c503ca095c19e820f010a00ec321807117f2366a004c0090a1a28aa12bc041144e0804127c56b0082289c04b88b7007a265c0fd88b5078a07941df8a3f0086082c11282271456290c28686db092a1b8a107c06f066e082a0fdc0bd0042007c0428087161a351c1a24097807a265c0208a270ad622dc45a827d04f209fc1e28a2b09b232ec52180970ad60c4c1bb86cf03d607ec6678ab883f700f4020804306721b6c37184ff077507ae65d8c0b1715025e01e89970ad6143451f8363077e0fc2004c03d132e0104513856b116e22d406d822504f20a7c00481fb160e01045138225007a265c06d8279053e22d445b856b001207ec04281eb144a00ec24d8097162232fc51782cd056e19045fc40098082289c01e899704f2089406d829f001228ba0fec36301270efc1f6400984b2258401e8997048600140268051001216bc2bb8093031e0c2451141eb849e095c0fd40098082289c2b58009116e22d412181fd03f6093c0f541fd8486095c0f5ca25056e07aa0fdc279078a329c24d809682bb30942d98cb481e32f8c2a08cd4818305743a280c10e8203c40528bd10a9a1d4429f874b0e86213c3148ac302ba) (ReplayFast.packedGroup 6 0x176e59885128bb3137427182e6821f043c16645cf8b9e28222ebc07d02f2342c0ba41ef83de124202cc3df07c601622e7ca9d021a2a0a294c52913ee0adc4f745c589e6098a2e0c4bd1b150aee15d8a171346069c52c42bb8576173c4c942bb834a068451842358b8a170208cc2bb023208d45b445cf834626f22e6ca21034e26ba2e2c1830b89172e25f84cf074d172625f84cf075d161661781670b0916760c38a488b130a9c5b943d38b120f4a294c2bd057229da01fc03f0a510aee08c8a1884370aec2ce8a7704362a4a2c1c6eb05e21ba22bfc5830afe258c4ec4287850e218430b885d02fe217a2e2c18f12c917064b58189149116fe39a82f10e9116f638c83e10e41026e5108a6d0346292204cc099013633fa2dcc13f163d099625f84d104c9078e11481e31b6916de128825909b116d667f809e8b67130c5d945af897a35a22d6c5af0b5a27aa2d7c18f031a256a2d6c19112d50f6e1ed83d907be1d4a1d6c4f30759025e04b89e3056e27922bbc333061500ae016803100562562294c0430a510aee2ce82ba805f00b4017802b12ad0fce2bb821904422a1a049c3f3012515ce03c80aa8127024c2b9899b034e28422d5c9930a1a26622cec21f042e08741088a7e85770aec108c20d1882084215dc219044229e2123c24705cd043610c82bb021915de53e821b1549025e15c809689ff13fc52881a7142513fe0d281a11451036e2ce8416809f13fc0274045808a036a1f9c5730aee067c0ce898881870fcc06180cf0192252a061c969018626b21f9c0cb01a603144a6405180a20fca148c21d02760a422d0c21d02190b7628385b8821b04ec08682dc852316fc148436180960d840384529807a2642055c0ab0afa209a213c1330282274a18ec26b04de260208dc0ef02350206278853f0915002e09c8081084e162c00585d90639085629482cc8427154c22889448423084c10a821f04222a3a10ac2131512085454942138426088410e8a8c8b3f0ae415e8a7a8153074c5be80a88b3b06e420945978ffe206c18087e28b2704c42cb8c9e8b0b2edc014439b85560e6a2c1c18f12a515fe0c3818912a915de50a8a45033626822b9c573034a06640d1898a8ae7024c0cb8195131d02be2b880af032a265a2b8ca4b015e26c2002c35500090496092815a86d30da41f9456b82fa30ec014454d8462146623a84f109b113fe09e81410286279227dc4cf098e0f42273c3a317f9135e1b883f081f703ec39140af832e02ba266c06b1af9046608c8b69032a066c4d244c5950a0aec54f44b994ae278415d8a4c816f06fc0e080b708c1056e0eb815081b7036c038415982aa1bcc0ac87a882ab05543a48157108105560aa815b0f0d129e27b8d808937105c22f8ae280930e0428283d0808f011c02482d0893301241138070892b06440c789ec87b30f841ec876887b71e3c3ac83db0ec90756110813f03aa0b72249c53b090501be034806f053d00460088da288b3286c0cd89a687db1e7c18287b0871b1f7c18287a485cf0b9c3e782f50e190b9e38685e70552323417d87c285070e3414142b38a8201ac66a8b7282cf0acc0b382e687ab1e443cd83e10eb90e2e693863c867b01b45c44129841204a2191c3bd08c10a2e1248c68802f0fec22c8016847311d429f853082531414250833d016e0a2c11e8239077e00a409482d2840f088c6a2414995c2336206ec5050b722d541a08bd1040e089c00b8337071612e41ea837101ba2e1c038401797a22d541138207068214142dc83ed0826361409581490646005c1ea432583b2075c038428f851e13ea051c0e7188e0c941f840a18142028c00e8bd283e707cc014448f80fa05d21cbc02b00620de427083db072d05ee070829e8237068c09a811b193a2bf200bc01702f5121e00b86768507005c141447f802e367a1fcc01719ed0fde00b83f887db005c42643cb802e35fa1e2c0170c250efe00b8bf88777005c57643b5802e35921d2c0171a850e6e00b8b9086cb005c6104015802e00521acc01718610a9e00b82a6869f005c5794343802e315219cc01717b50cde00b8b8e852f005c14b4333802e189a194c0170c3d0bae00b82ea8647005c5ab4321802e2bda014c017005101c600b8070863f15542a981788627005c1b78b6e823704d408d43118a4e035a048c3db01210bde1b883b485db051c67842db88f6173a0f5c0ed03d501361c5804c85b30ff46bd4009807e0022163c1ad0fc102562618c96806b154c5cb400f89c23502002c3930bae15dc04a8005001e00d2162c31119cd0a6612a8d1c84ff0be439e427d95b234fa13cc0171ab6145a139c519158109a628c8d76846b065c4ca420f8096011c1fd841a84171d340eec5611aed05760ee815c83d7061c65041e58a820b120f0c5f10c3904de01584a6823f160c2ef80ab001e0cca082c30d069e0c8203fc31f013e096403f40f185a22f1416640d7829a03c205ac4f90baa17bc1ed8ba481230de427c83b6811b020c30c406385b6327408f4061804200940be405f826e04d4550405d89e608dc04c8260806f060401b404d847a02d4046404184ba098c0f081f68073318c1d740378056032c665403580620e4c1aa8ba0802f188c00b4033897a133413240278a722ca200bc017004e01343634027968a005c01380170d75009e17c8692802f)))) (q (q (q (ReplayFast.packedGroup 6 0xdc422584010806345c11683a5009a2c0c5ee802881130e8404e402382ea112422583eb067a35741e180fd02320222000c08300021674045855300460e1456f84f3074e14842008d4f162a2ffc1414023810600042ce8235004605a414140238aa604545cc80250046007407b80f500da01ac032844b0d220c9c04f8d31010207da045c55302ea112c224852119aa01b4032833d07e213cc1e083288003022c04180a31aba00041c28adf09e60e9c19484011a9e339c5ff82771a320a5428540018106028c6ae81930116090c000828302c2298454e8a71027e05a4054897882d30954185416187b60612000c083014635740c9808b04860bac34783db0002298454e8a7112f204fc054cb170aea31a2000c2eb0cf6064c2188cd709be298454e8a711566272409f803d018a01e429e80a90b46169c2cc816100020c04664824e8147022c332808305d6154c22384650a5e10fc2018d4f094605a41d680a305062dcc5de8111189214143d6830a81471a3c33d84f701460c2c14682950b060c1438d8b3482d3353c201852f05d6154c0b8867b02d22efc340416989461484695816882e3154c1418b730cb62ef4129825b02220ce462441698d1e19ec27b830b051a096412a84910d0a2cd2051c55f0c7a1754614873f05e21caa045c08302ea112c0458d5d07d613cc1948d4f06e2311c60985ae811705d422584030a5e1124232869507860ca4279833d01fa044408c8b7301131ba437886f90df614e4134408594ea063450640838112199422080850a7e2b64042808b0616022433986650a7e110422185530d16154458e822d096212b4041816d08ba06e41a482d101e215ac13d8275090a1362041c6890ba21194696827d07da0d1c0418d22810b0224185866508820214337817302e230bc23280291792179c5978225197d0216045830b011219cc332828d0882154c34485d10d1e1764051816d02d206e416682d1055a3534251808503fa15ac30a836d158618b46bb8abb0b2d028e33a85d08113022c18580e703c602240b684d719da0fe41df82028113022c18581e3165e039c3498553053a14fc05184ef0a12022214ec30b0116078c59780e70d260b1426d82cf03c62cbc1eb828d0ba21a3c33a84f7071620e20f1c0e71a2e0a7c6a68225059505d61c2838907d5022e0ba808a82b7333426e85110bc21112045c665088219cc185829505360a742a98b450d121a3c0ad84f10a7e154460484b1095a0ccc0788aef024617cc5cf827d0dce022c1ea8a71033e27220adcb450aa61994220868906160a5414d81e305fe06e416680f11a9a12bc1998c7702b51116666853509010bfe2a9866508821a2434784430ce634b417f85491812123c1d68c2d18ee17cc37385cf07ab16f418283d485ff35342a882cd18ee03e42f980c10dce0bfc181872682eb0c2c222853f09e20a5414d829d0aa62d1405686930aa230241a784ad01e2048c6b9848f02ea1704019801f19251116222830a8baf1f4417a8808888b0a745a28693070a13cc16284d7088a353c6cc834e89af11740dc84d70cc50b161c2855301121a542eb8445075e0b146a7469587821192044cd2d011235cc07c81388d270fac19e8a3b0712353c6a68d2908891a462a485308d1f2ebc39d82f10e9d1a363428b28849f093c41c40e381c62ff233ac6750d0a1a3417c82690ffd1a3613487ca8d170ab411c46898a8230122e7cab3155e173c2028a088d0b14dc29a8539102d01be0378c168d072cbc21a46818ce619fe3738303060a1c5a33dc7d10e790a0e160852f0506112a33cc2fd0f7119de17982f90e510fb633a838d05f20fb233ac2f105e60c0c3ce467395562a9c2338a6c8ce332bc03e8c828cdf05bc175466d89ee0fba30bcdad14750b3e5e782a3059e2f0a223c44b088e0e24232405f8c2e017c51046658cca29d2333cb1118ed08ce11980288ccb2ad42338ab68cc73534166465b83da0b02243c14108ce29842b989c887b31344296848716b906161ec875a830306044f6896d030a292a328c65104d609bc4ce4651934209b4527431d863a27d41368982830319444f0818112b919460c5817f12cd06565208d4914c9026e0ca809a8c9f27ac0848a208c97192c0ce819b137d192e519819f13290656325819d032a296a325ca19033228ca322c12d03fe0b42321c74305e61c1213fc27f0e25189e00f8d788ae3137c5b044ff93a22fec4bf445989fe189a226c20105a10ed6226838f076902be05784590ae116560b1845089c730f468081c6823f17ec08f859482730efc1664005819e0012027c139009d02be0a980ae851f138c147464189be3632213c14b00310e1e09c842685b30e1c16c462b805a2ea209bc0cb026d0e962a983a48c4f26dc4c681a3133d188e021803d138d134e26084d3075d12de25b8ce1083510361b7821b81ca0fc20e1c1bf081a070a0a4c9af13d628844b581490bf50846108821a838b04b40e2461f935e2fec4b544839a66120a30ecab512fa0e4c55846098c12298230dc9f90a1a283a30cca65030629d22cec59d13d6060c4ef459d831a167230bc13f026628b22cbc5d10b2e185c18082ef0f69185e17c87ca8c27060c465460994a6143453345f3891e16b22f8c047066517b668e85ac8bbf27fc15b89f282bf1cf4398873702be1cca2eec0e51989) (ReplayFast.packedGroup 6 0xbd43ee8846812f239444f818b10ed022e295808a811b12544b6818d12b9022e296834316c902261378271151502165ef8d668107154c26184cb070a334a03fca0905722a7203ac54d04623162017c0ed005d01365328a4103462ab201fc2ad059900d616882cd09323532017c2b90585008e01181991b29008e52e819f134d0006000852d004600d401783d9166e359a01ac001004624f44708141002600bc6378193128611841e183b3110e00d446483730ae500d60008023127a23844a1846118de0f0c44383b3019a24b40178193000e0d5c0098317009a22c4204811f113631342e4803e805f118c4a14023800211ec23c851704f20eec0178023006a00aa011c007062e17240118d66806b14b46d98670805f000426884cf097e131c01a847908f6145c1dd8465000e0c5c01780750b962f1c2e440758a3e11d423b88e118de185c2a8402f8a2e001c18b802f0b9617241f3800d189a0282017c5170a5a147c3388b7318ba3002000c02f0002181c5a2805580ea35aa019c9c1146a066c537402f800200bc02a86190e92299416f8aac805f00bc02a8001006601be3c8877d0f0e00e641f8770806729d4042818f01e634f44be402f800200ac019805507f200bc0374033800200ac02a8ced000201bc15a802300721f545de81f1092e12b425882a71a62097401983ad011a311201ccced00fe0e142798039075901fe53a897d1546063c06581d50ee21e2c171875880df00046b3406990aa156202ac00100aa01a4564802a80d301540008ae500d201bc23181bd00fd01be02a8ae500d2000403781bd00020154572807f9622359a037c553088e1194611843f079a08d419487910efa1d24379877109b6151c1818bba80d300040348bb91acd01a60348055037d01a602a800108c6111c29780691a4a16745b985be80d304646b740558002015403481bb00562cbc001830a80d301540008069037230d4015406980aa0004034806f19862cbc03cc4cd061501be000805500dd01d617d82fd0f8101be02f87a10de500ae01582fd05ea1f32034c46308820c7c344801080ab000402a405f8c9617346ac405582a62d1402a81b901f2349402785f30f221df43a486f30e42151c11785bf05422dca02acb11168a359a027c2950615012627881ee805f07b45e1402b9a121c2a011c07d091e34b407985888023200c17c8b848003004401780010cca0c2c011819300560514587806e805716745328a751546283402780ed057207ac3f8858d00aa32e2011caad0c32299453a82df03320122000c02f002200042318461037a064c1d980231916017c2ce802b149229c453589eb00f203242c081ea80570314034848700f2298a011c02f0002118c230830b00460f9c09185f10139008e185802f0002118c0de832308c20f0431180e70022305c1b48a3b19160d346a680230b3a2dcc03f802b0046353c6a68193059608e4164815f07e6025c027808a80df048c0374069818a02ac243813f1541017e05189ca805f00440178aad0382186404d8a6505be012656486ea805f0c2c008800108c611840df83c3079a0f1c017805f046a012202fc5b7187900be471802f126d012618580010022118c0df80b7159211841e383c908c602cc14682d11622089416680f102721a3c33d852f1a9a12b418a84f709460c5c0ad402f88ce24fa008c001005e0134332805f0092064c0db80690722004457781450a820c2c037c34f0aa100462d6897d14ea283400889ce80d301240db8193009a25f40348c8b0b5901a63328a75156e273c0a080cb00ea02ac1d983ea809303e4024405f81f201f45e38b4502f901360dc8462809305e40bb8ad2805f199c017403f867a3002017c02f007e16b44be8a4114ea2adc5068133155a067458b85a30b4a163c2c385fb083e301a01fc02f0cca038c1ce8085013e2ab2017c00108c611840c981bb076601341c880490b5a187c6ab8467005e028c5fd8978805f118c0c985ad072211841d9861f01060e1c0e985a71aae0c8c1f483e7061600fc0a8834f00e213fc106822906be00bc2b6404980021184026838108c606ec02f830b1a3a03846c38099053605441b0804901e1017e5e383e70141013600084610766118c0dd819300d216b4026805f029229cc20f864e809b000403485ad01520c2c073806f147635345b98acf04fe022402640a988c6118419183c11b0e0c2c0738a3b0536353c0118d4d168e03c2034c49f17fa01a405040a39392119c4d740a186160544199409f941a2ac453a8ab7148210140ce8108813b0f9c185829703c5017e02f80c303a6168c2be809d08ce28f414489c8813b25ec66c89ca81172d9c041c0cb018a253a011c51d0aa1007e15c84050b41000600080830aa6008c045859d046a02841c28adf0a4214bc2008b1519aa154415982c100ca2ffc67f83a7003e2eb2045c00101060bac026862f17be0226321853704d21d1438382ef0e6101363a782f30e21008e00080830aa605d422584490a42008c2ce8cd500da019419e83f10782022411a4023810600040118175089614bc2a982c105661004290844916e633540368065067a2be41f883c1011215445ff83af160613bc15484a08047020c0008175089614842a8837100463114185402382ea112c2908551004611241e083e901120c2c22483c1077a)) (q (ReplayFast.packedGroup 6 0x1c64088c702e2002c2028913196a306c133402b84ca00aa0b9c5cb02cb31c40b2417191e2119c477416f800e324465188c482d721c44304165800e11d46af877082bf21ec44184671109035600988dd01aa234a04bc097001a001c018856f0c9217d446f80770851050e0b981d1042e23aa081c1430696237a01ec043007a2202070c00706aa0d5c49840979936329203bc007062e1b72006cdb7001a0c2429680610205003603b800d02be003404b807706a20d4c07041058ac6166c082415f86a60592070c37311c1025e6478096801b05ac0068170812f057c04b80e1001b003463240e181c2057e00383170a5a057c0b88b7319d2172c338816e82bf001c18b84cf097e057c14383ab089d0616295849a82ff073c17b417d8036313203bcc8f00ed05de5778c6480fb0e7c158407780ee14b4142807d16e6018203ec47508ee18d45d584b280ef01f44a1807702d5042e00383170b5101de085807d0a5611dc23c851f06a200344a08415007201dc672855080ef14ac00684151282131c26783cf18a22fd403b8852821701f4070c52b0a5a147c5b280e080fb01f4142409b880a042a03ec17702be026c006807d18b60bda03ec17702be026c003831700fa133c2da851f1b5e15420bbcce902e1050e0a1814111a905ce0e8890480ef01dc4444171990e22ec0c3888c82cb32c40b2405b81f2123a00dc01b00b604420b7c007062e127c5e385ca82d7102c43081911119057e62f88e082b70bec17e879c829715fc21e85ac8227175c0898132828b0e7c1f5411785f60bd43d2411386020bec1c640e188a2026a014c58502d600a2066c3df00dd0216506819112f9020e52a818912e1012e025830f077501860308085010618941c784cf08b633b41fd8553041e35842a5847e81070184042808308b6058a041c0cd061203340ec81ab00c205bc041808508b60fec107841502920b4411180e080c704d403140cd861601840b7808508b6083c066842b085a0ccc091408380c2021408980df022e2cec2678082822f044c030808508b6037c08b83fb032605bc68d81ad0356340c2738309041e10542a5854f02920844168822302a2359c5d7806f07be2a7c50584c50b2628fa089c08500c2116c1fd820f0226335c61e860d036e1054215842d0aed044e042806108b60712066c0611ac20212030c061019a052c08980f5165a0212030c08515a204b406681d703b20c2459682d1008e00fc291852f055e05140a4822300c2117c07180b3038e34f4070c25d02450186042812d019a075c0ec8b2d0a4614bc0a2845106122b4403080e0828b154401a812986ce105a070c54f081a0382030c04715a204b40d78061028a106c2158149089a0d12071c029066e0cea070cbaf0c12061c30d8a0881b727fc0c38a54819b1144042830b019a08d42ce8aef037e25cc09440cd8616114404280cd16fe17b4216842b0be1033622880e3061602140708d1d04a20a6c63b80cd01b6049419081539a9a2cb2066c52f07fe03320a8cd1907a50526216842b00e105160968bed165904a661e82950c41048632881870639047e2cf89f1056e27ea084cb9917c6317458a40fd81fa060c0c689dc81fb291c0c389e8819b01f4172817c81872e6408a8be3024102de6178d92808313cc02040ab86c63452042c2fb010a04240428b450185021617d80ab016e03f408f80cd100e2b6c31c85650109033656d86390aca06a40668b2515e205bc11f82fd02ce30cc5d382e70cfa148c0f9411f81560bec01c814501fb204c4088d770c720bf40378b4b0f762b945788153086e203a05bc0ab05f600e405b814915b618f42f286390aca18fc2b381290baa06a408f80fd05ea1fe2094c4eb025103f657884ed0aae14cc07e87c4823f20741ef811e829302dc01c81459056021c40c411f88c2047a05bc813016e203c17e806f15e21eea094cae9031e2b9a08fc3eb08a62ad207ec50107be137c6c1850f019310746d840ab8156030c5a281488157051407e81510f8a032417d80ab0cda054c174811e81931f140948451015619b40a98189030e2ce459f859d0192256a0a8c0fd1b0e2d140944145828a030c0a28af102930bec0844145828a11740548122828b03f45788d87025304a4099c2fb05ea1f7a094c5470a06156431c856505f62ebc042c74d0109048e17d811f85ea19e2084c2f50ffd03f60628b450bad03de29f84b101020dac2a840f382fe2612078c4dd0905038e63b85ac819b2d1405540c585f60312065cb450f8903261208ce2818b0bf43e340c385f60bf43de40b7886614e440584a706f502d6283849c81570bf417d87be81470b7409440998c7215943d9408585ea1ff2037c2fb05ea1fea034c2fb05ea200201cc08500de01a4152803880d300ac042806f010a1d2401c87910efa151c05587211b0e01a431e860b01460262055c0850f1e1e443be85470602156c31c8565010a1d343b840a389e608c43fb82950b86097c3c5878d1a4102663c787911aee18e42b2875917461dc201cc0391592359a01cc0850efa359c0b7878700721e42042c099016a028c0428bb5159a2b240a982fd0fb21edc28180aa816b021415280a381460152055c2fd07de1f6a054c16f0e3e0f12051cb45010901ee29d807a8143138405a409f8412303204ec53f1855026e1ba88e08133) (ReplayFast.packedGroup 6 0xbe43744047808e04aa09cc0470271040e023810282ff011c1da4029808e00a20a4c0470291038e02380e282fb011c1924001808e00020bbc04707f105ce02383f6812b011c04a4015808e00520b8c047198d05be023834e82d7011c19b4071808e01c20b2c0cf16e5057e27b85da82bb0c0c2fc415b89d636445af40918c820784048407b894a01ea086c501014e04320abc26f1309053651b81a11385050e6b88d6e82572db41048abb0a0e081411e833f07960efc09582d2827f00e4379412380c2042203ac25d0b5e16cc03a4037824600da09cc54107362c4a09bcce1096e10ac20c411d8ee22c2c41d8b4505fa1f5a086c3b90bde210a085c757021a1f4c17a810a821b0bf43ab410b968a20c2084c71705e22f7c38a4107826a33ec16b4103846e08ca002c0051aa903ee002869081db001434440e5800a34da070c00501f5035e0028cea81ab0014188403b800a00ea067c00501ad02ee0028bbe8163001466a40af800a174a04bc0051845022e0028b1c80fb0014298407789be2bea035c0bf0869019e303806080b32fbc030405782ae15c2028c5591582151c3c0403d80c2056a01bc6770e020bc437f4029985e00a2018cc8b1732045463b8065003a100c3d580bb015d00ae19f8358804f15840134023966634d200fc01f0046292c0d289b0803f008c537401b800a35d2009c047027100461f28058801b0ae4148400b8bda1672003c97718f100165bc8005000e053c00880e506de01c4296800b000a001c184854f0026006a003c013097e001400880e5001a001c18b84d1127a245414282f70a860dc4115806b00a2243412f8293003e226a009c005006e053c00880e506de01c4268852d08ea11ec18485dd182a1714009822303f200c45b940138022001401b836f182a0c2426885dd0b8a02c40a78af507b210741eb81c9001a14b423a82c100562f8c237888f0c021a3c63085d50bb22bea008c005061200f4009854f0021004e01e801317be2f8a009c03d0a9e004c002814f097e133c00383171646076c296851f08a2022c17682cc802714b45b9800d08ea004c6da888e807b00dc1428005099e14ac6d78c4b03b6250c67e803c806f0a1401b8450807b11dc23c81b3036a061467284fb08c100de6d780051896076c28f811d0115004600383170b960042002cb79061614b402b82c1000a00dc0a68229062611d423d8be9007a153c0068c01000e0c5c1ae84cf097e0ebc4708947122a24d443a88c9027e08841c98653026d015e0bb8036807b001401b830b029a14b423a847b17c60b045f482290626042a01bc30b10e6223c29681e5051a0034058847508ee1cdc39c8c610e7613f46d5403186de05342178c570b21006e26884bf04be001c18b8475121a251c4798da7048d0046006801080271cac39d873518c20f8449d401198fa001c23a87770f2a0c6c3ad400b84460b2a002c00b000a0a140068007062e133c25f80111802006c0358c4d05ee0eac0b2401180160a14002817f001600140038317099e12fc0be84b4801700141428007062e134429684bf00162dcc636801118e20bdc1b8854300ce18140284011850a14b45b98c6d111e128c00684d1097e00441eb854300fa097c003831708ea11dc39b87390e5e1cec37f853b0c6e1b7c2ec84f50492120a008c005001633a44a0400b850a00342968b7318da223c39a4005801a0a14002800b05ee089c1158011000e0c5c25f806706e201440358293050a002c17b822b000a0034003893d122a23cc44d84050219004612189151192319447988ff1916057444d400b800a0034003831702e50016002800b0a5a0a1417b822b0582089c5778bf2801713442968b5d000a0a14251800d000e0c5c2678475097e11ec18581cd06ce004401883ab02d6004c0fa82c11096002c46e88bb060e0e4c16f87f88017001c18b84cf097e0eac463817100160b7c126821918ea1f22009c03702d6001c0708103048609940f3801311ba236c0678393061a183c61380568027090c0b5801302de2dec2d288c70206074c0cc884a806f00f416a835a80630c2c0188004802313442968b5d050a11d423d803703ea0b040084037800a0c2c01882850946003423a826503ce309c3c540318a3e14b4292847508f62fa4160810880170384463803715de22b423388ae800b040c142800d000e0c5c268852d08ea12fc23b8b7318da223c00282f70a8601f4106861704be0e440c586ff0e6e1cbc326840f063204dc36f4005850a14b45b98c6d0062002c0024031850a14b45b98c6d111e13445ae800d0062066c4258097117601dc16f87fc812f004c64088c701da06643f84031850a0a342968b7318da223c2518103001a090c04b818b01c2001c01880131902231c0b880ed020e162c2c385b101aa086465540d59636158a04bc47508ee207c4108815104614ec428400b81c20a142968b7318da223c26884bf01aa097c0a1815f00161ad404b415f91be223445d8077031d002e06a800d00163204463839101da1fc45ec819702bd066e268852d16ba00420c7c6af0c55001629681e50206003400384d1097e03541308143031e05ac0cd88dd00ee00120cdc00d000e0c5c0058c81118e05c463a8393196a24242c585790515063e06a80e1012e1a1c17c86b4831714b40f2807718a5002e0a180e1001a))) (q (q (ReplayFast.packedGroup 6 0x34408f82c9044603dc0be40d1817e2bbc61c811e814306c40d98309050202840844089811226d413589b8818b06ac0a38018817f018400740b5856a041a031c21d00c502ae1188263098201d2054c2b9057a29f2025cd4f0156104a009c55307f603b422d816302da02a41fd8061001e14e42a98087018204b4593801305b61d3c02582d9016a1d02043c06100d70bc4007401b96220182007c00f0e66006c396873d16561cea00dc73b0e7a006c28a85450a8e2ca403587390e6218a404f860315862f34084401b80361cf2035c00f0e661cf4219837d0e62151422f80dd0e71006e00787330bfe1cba007c72f0e76137c007873d16be082c31487311586005c5608738801f1cec007872b070a137c396873d004602fc00d87371b1e1ce43978b5f010e18a43988ac316b620e404f830500d5006e39780870e6214fc00d40bf8e761cf4007872b09be1ca401b80c50212170c39c80bf1581031626f873d031e02fe31c856516be1cba05acd61004610746ce40a195222a5413689c0813704f404d402f830e00ba048c52f02fd020661c80f7059101ee502819112e9015608b809e800f001c61e807b0392184c04b805500c101ee003807b1196292404b81b514c901ee0038c3d15ca01ec0408061056a2f0c12a830b036a2a8c5568a9902362902040c097123e22cc58881a3022d01ee003807b012e061c645889c80f730f403081b100ab05a45e1400780aa001c11a40778312257a02ac055030e06244ad405593be06444b2404381be0bb2019c033012e25d201cc18b030606344ed402380461e3c3c884f709be00e42b487868073010c01d80391796349458840238f22010c011803b00ee151c3be40238086008c0aa805502b101de3c787910086008c3a4855300761df46bb82f30e160b8431d8043015a1e2c23885350a360fd4076405597de04fa021cd670047008c0c98b4502560152011c14315a204fa007c0f10246003c3bc837909f213845d18805004618c43cb84a30bca175429f83950732144c18b848b187e12f4389824508e602843cc400f801e0e4422a804301e20de427c812309c22d3c40280231746128c31885e50baa0e541cc8513062e05041228d4b07d624ca007c0770086003c078812309c22e8c56d86310146116c1bc85e50732023c1ca831707220fac22b861c80ef365c021c00f01e2048c1c88b4f0ede01dc03d876d0086047203dc65d0cb2020203bcadb0eda116c0968457007e05da007c0f106f2048c04f8077001e01ec32c865d021a04240408ac102ba1dd405f87428103101c56180c5023901ee03d80f1001e020429b880504e61e4a040c39108ae0fac007809f01e20de427c812309c211f45d18023126618c43148633094617942f785d509762b0c2b383950732144c1228b49062e065a03dc00f013e03c40918379021a042428380a10c622e8a007c0f102461de403d8799001e20143cb400f8ef214fc256879102b6003c18b832d169901ee3bc8537024603c41bc807b0f2e14fc3c8802301922af203bc0f100ee1de43c280870f2101de04f80f106f2048c086810900ee35dc068877c80ef03c41bc84f9024618f431c85ef0baa15941db807717460cb425180b50661003e1bc84f909c20edc04885eb0bd2128c2f185650c2a003c1cc81fb0a260c5c3cb824b01021c4a021c4e10a8e057c56d863d0baa01dc10f837909f217bc1dc80c7076e0cbc02185e5072e18e42b28aeb03f6003c2108104804713840118ba2832f1e2c040870a82831e24040870881e30e4422b80f107220fac0918ab481e305040cb80f10ed5065e32b86550ec2116c3b2876b013e0314561883915822f341818767021202fc3a041418ec616ec3af40f183ba03c2091c39107b503c65d1875e81471e0c05187848053059c01440a38efa014602886390aca137c09140519072014408483010e8a2d14383860705f21cc2028c14109ee014430880a318162aec10485150ec2128c256832d181a137c1ef8add01221dfc398877b021603c42e181e90e0d050604f876d09be13dc29b874d06fa18c431485450baa2b0c3c08839179a0c0c0848b6d04761d12091cb5f0ed9034604f84f70cbe19840628ac300a220e45e68303021202fc3a240c587c2138427b85fd0c2a18a4234846d0a26143c5d1835f0282034410f84248173031413f4099838e070406c80bc802302e404c87e917de004205cc1230021026608487f50fe602646bb40118fce1fcc26f87ed0f462d7c319856700221f941ef8b71021100463fa87a30fda14dc3f9837d0a8a029427b84df16be18a4561855f04d21fa43198567168618c42ea860b0d361a6400b834117a214143f584a3095a15c45638b3515f61fbc0cc837706fe0f5c1f183e5092611ac1e88217084602e40088b21173a09244b7418b948a061c4f3418584460b4209cc1850c0e04e20c2c80d05f61d5209cc82f05ea1d52095c1391796349461a409f813e065c37282f30dd6155406781851a1a1ba204fc19b0dee1be40cb86e5031618c42ea860b0256128c256828f0dea0424274809f0dd104ae0cb86e51aa204aa0cdc6fb0e3a062a0cbc18b0c522b0c37d8ac10dee2d14375818f173604220c7c5031079062e0c586e9030b0bc417c81850dd5062e0c580ad0dca0bcc30386ea83171bd42728b5f0ddd06165a286e48257) (ReplayFast.packedGroup 6 0xdc14a8003009631dc18f803d0116023407c808f00650016059830b002e00040bc843d000a052c005848f05360a5402640078b5e097428c81f6800b31dc000c045016600140008069002e00f402b8824800b00442a980170c6a359c0e480b3007a001c41284f7000a086c0668ad70062037c04b82ed0575001605980171ace004441284f70aa60c240e48037003e012c00e8004803f2f0404b80a8800b02cc0088ad500b20e2400b8c790aa62eac1848037009601ac22b84f3003e09742d78041075600141e8848900b9007e01b80b3002e31e40088007009601ac22b84f3104a00f441c86390aca016409985530612010c04b83a3005211642a4868d0092011c0904011816601540344001803e00dc2a980b3002e00f441284f70002052c11a8be3087210ec6b381cb00622b5c1eb83e1002213cc1d581151732009407a806d065603ec6874031816602a402540018072000441284f70166005c01e8d67039600c406681a515ad00e66b380010aa6005c04b80b3007a072c06689ad028a018a000c04501660e2456a800106a202cc6b380370aa6017c07e83e1002202ec025803880230bd4008405f802e00f42a98097003e2bbc02f40018896167406a80008063007c0598017007a072c23280cd07f6291c0a281750895007e00b80b3007a00c42a9803d0302025c00f40558166005c01e882500ae011200bc061010e005a01ecbdf00aa027c5a2803c80a72e54185402b805604ba025c061022501165ef8045168a032c5eb404597be1a3a018c193006100761eb8ad6801b0034228801316c600ea006c00d007630bc00e8607001e2d142bd8088803b059c59c8111176a2b34266400d8046011400e8125001a08a403b401d83260c24645804b00ca2fbc061811518ee117c00e81bf017a0a54029404b991602bc0888b991166245c07480b4801b0114184812500ee2f2c00780710cca01fc22f80a102a60034025825505320ba401b400d876230441b681df0912003460f4071824a039c0b780711a9a02045ac404580260c24216842b0be201dc1148045038602dc6008bcb0af501de5e1800f17320222029cb39006d013607c8101042a0b446828cc0809708a4025400d9612027420840078c6a2eac00381471916076c0b880d900a62ab404289cf14ca069404f400780a601340298309000e0654006808300fa01dc50c407d826a01f40838cdd056a0ae410e8c7913f101f607480ef01d630644ef400d800e0654184842701b601ac003809905fa01f44d289df14a6031c137800c80fb03bc17d810680d7280c0c38a5a809b013404f40538b2a114402985210a4e0384035405f8326024c5c9805e80d70244166405997c200bc00d404f8322275a01fc1350262280201dc0a3007e209401f807d0076016201fc017007e0a8c035403f80fa005c01f830306020b3404f8109005e013a01fc01705e2003c03e85470aba18e42b280ad007e02942ab40b380d6005a052c5350a6e1dca03ec01705e61c44389820b0e0900fe26f803e802f008c3a8807d0e8603042a38545014602943a784df09ee1d3431886330baa159c0598741002e0374301874708be19fc5ba40b39b0603246c6407d8e8614dc1be874e80b302b43cb40478a7e016201dc79b0046150415a866b0cd22f2c5e182a303ce00ec6138b25094612a425586331aa2159c20e816508a211ac234891701a616e201dc55300fa033c68f8d4e802320d409c88370022082c0854011807620b429b8837165218a456186310baa13dc26f80b30f4e2f345608047002102ce29b883708be037413980a4807714dc41b8b290c522d0c5c080b310661e9c01d80610e7d02ce27c84df165218c431485d515862f3456d8ac10022042c023c047014902c64b081a712a100a615d84590a1a00a405889a9034616aa058c1a7034a2872014c459057614340a6802881530ba401b829500e902664ea81871431022e00f848f0119022605485de80c726bc08c89a5191603ca02ecac50aa100860108baa80b302745a9404b84aa05ea01fc4e50f2900d60168131173900c663c80308053297c52c850d14a1008601480350a9607640a4802f00b2012c1848063044600fc010805d09e634646c4825f09aa004c072808b01c60262010c05903b200bc2718029006a152c215854f0096075c0108173091a114426980b1057e00da010c1d9006a052401780590096008401283fd0706038c20d8c0f0752004c228402983b200d40a4802f00b2012c5a28029185e059c32384e300420ff41c1845101c6106c60783a880c700bc168405988b611440da802f0612075c0ec803502922fbc0878059030a191405f8109023e02a40ab8528806b00bc682802f03ae07642a88b2d006a14bc094404b80b2101c017830903ae07640c9801308a6018c22f813705b200a40258213015e117c2fb80dd1796095c682803f0116081c0448151006d012e51d8cc50095018e1f580a1147a2a5c0318a9c8143058401140898166038a017cc8b005e06c4184828103660284044810917960182017c1b103560c24564802f03fe05f45ef8c430102362401b402f861206cc0d580a1036200bc100817d17be018405f8aef02120204294826f13760adc4d9402f840e2f0c03080bf15de0424294826f097226ec0178986814302845dc8060814302845ef80bf15de)) (q (ReplayFast.packedGroup 4 0x13241208003186a179c07c8005000e049c0b5802b168d000e033800280130024017801b00050026569824109922b241558c2f165e15545d58c35009a051c5ea82cb02d635b41b28b46800f313c185400580f22f52001c0450006001c01d8005159200340298bca800f00145f78003800a04ac0014005800e002400280b8800f00043418007001e002405c800b002600f40138bcc801702e400782f90e062cac3844009968a0002003c001168a000405c800f05f214e41be8545002a1c3a002c00f0a72008c134805080072f7c000c0050166000c00b800102f210f41848aff006e001c062848f01fe0b32003c0ab00960cd2002c0030612005c000831f006e001c00282c701ae01d2003c003002e0004696862702f20c7c03980f900b6040c04a8021000d001601b80030612000457f80b3002e00140378bc11756012c03d804d091d001601b824300060c240008aff0166005c01e8009000a01ec54d8a05138228d454a821d018e029c55680351a3601141ee8aa8800b002401b82430166000c184800115fe005c01e8005145628bc4cb89d7009e04ec10e826f018e00b40588b9d1482346c02283dd147d001601e81a7007e261c4dc89bb03220ae407589cf01622bf400c80df09ce171c0a789c50b0e026c4e640038616005c0598001000a) (ReplayFast.packedGroup 0 0xbdf000215545978009168a0aac6178ac915a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16759 : (runProg 6 (evenMask 217) (s16759,get4 s16759 0) p16759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h30 h46 h47 h62 h64 h78 h91 h95 h96 h106 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s16759 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5332,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z952 91),(R (R Z7125 u47 47) u92 92),(R u91 Z952 91),(R u91 Z952 91)⟩,(R u121 Z2126 121),Z3761⟩,⟨⟨(R u65 Z208 65),Z6074,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1176 u95 95),(R Z7542 u46 46),(R Z1176 u95 95),(R Z1176 u95 95)⟩,Z2581,Z4143⟩,⟨⟨(R u65 Z431 65),(R Z6438 u47 47),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1568,(R u53 Z2820 53),(R Z4754 u78 78)⟩,⟨⟨Z654,Z6888,Z654,Z654⟩,(R u117 Z1900 117),Z3385,(R Z4871 u78 78)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5398 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),(R Z7198 u46 46),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2249,Z3854⟩,⟨⟨(R Z279 u78 78),Z6162,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1235,(R (R Z7723 u46 46) u92 92),Z1235,Z1235⟩,(R Z2665 u123 123),(R Z4214 u106 106)⟩,⟨⟨Z523,Z6602,Z523,Z523⟩,Z1736,(R u121 Z2933 121),(R (R Z4777 u78 78) u112 112)⟩,⟨⟨Z716,(R Z6923 u95 95),Z716,Z716⟩,Z1966,Z3460,(R Z4914 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5559 u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z7287 u46 46) u47 47),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2334,Z3911⟩,⟨⟨Z334,(R Z6250 u92 92),Z334,Z334⟩,(R (R Z1336 u92 92) u94 94),(R u117 Z2739 117),(R Z4394 u112 112)⟩,⟨⟨(R u4 Z564 4),(R Z6678 u47 47),(R u4 Z564 4),(R u4 Z564 4)⟩,Z1808,(R u124 (R u121 Z2976 121) 124),(R Z4815 u78 78)⟩,⟨⟨(R Z754 u95 95),(R (R Z7006 u47 47) u95 95),(R Z754 u95 95),(R Z754 u95 95)⟩,Z2011,Z3548,(R Z5081 u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5970,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1125,(R Z7384 u46 46),Z1125,Z1125⟩,(R (R Z2448 u112 112) u127 127),(R Z4015 u78 78)⟩,⟨⟨(R u68 Z372 68),(R Z6334 u46 46),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u30 Z1453 30),(R u53 Z2756 53),(R Z4707 u127 127)⟩,⟨⟨Z622,(R Z6761 u47 47),Z622,Z622⟩,(R u68 Z1848 68),(R (R Z3237 u47 47) u61 61),(R Z4850 u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z7065 u47 47),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2044,Z3651,(R Z5198 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5339 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z961 91),(R Z7159 u46 46),(R u91 Z961 91),(R u91 Z961 91)⟩,Z2198,Z3778⟩,⟨⟨(R u65 Z218 65),(R Z6090 u47 47),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1180 u95 95),(R Z7567 u92 92),(R Z1180 u95 95),(R Z1180 u95 95)⟩,Z2602,Z4166⟩,⟨⟨Z462,Z6470,Z462,Z462⟩,(R u128 (R u96 Z1652 96) 128),(R u117 Z2848 117),(R Z4760 u78 78)⟩,⟨⟨(R u30 Z660 30),Z6901,(R u30 Z660 30),(R u30 Z660 30)⟩,(R u117 Z1911 117),Z3415,(R Z4877 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5411 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),(R Z7229 u95 95),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z2268 u60 60),Z3873⟩,⟨⟨Z302,Z6202,Z302,Z302⟩,⟨(R u121 Z1271 121),(R (R Z7784 u47 47) u95 95),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2678,Z4258⟩,⟨⟨(R u91 Z531 91),(R Z6618 u47 47),(R u91 Z531 91),(R u91 Z531 91)⟩,Z1761,(R u121 Z2941 121),(R Z4785 u78 78)⟩,⟨⟨(R Z727 u47 47),Z6930,(R Z727 u47 47),(R Z727 u47 47)⟩,Z1972,Z3472,(R Z4972 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5572,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1088,(R Z7303 u46 46),Z1088,Z1088⟩,Z2345,(R Z3984 u78 78)⟩,⟨⟨(R u4 Z341 4),(R Z6278 u46 46),(R u4 Z341 4),(R u4 Z341 4)⟩,(R (R Z1340 u92 92) u94 94),(R u117 Z2743 117),(R Z4474 u106 106)⟩,⟨⟨(R u68 Z581 68),(R Z6702 u47 47),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1816,(R u128 (R u124 Z3089 124) 128),(R (R Z4819 u78 78) u112 112)⟩,⟨⟨Z758,(R Z7023 u46 46),Z758,Z758⟩,Z2021,Z3583,Z5103⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5986 u92 92),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1129,(R Z7400 u92 92),Z1129,Z1129⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z4045 u78 78) u127 127)⟩,⟨⟨Z387,Z6354,Z387,Z387⟩,(R (R Z1497 u94 94) u95 95),(R u53 Z2760 53),(R Z4735 u78 78)⟩,⟨⟨Z638,Z6787,Z638,Z638⟩,(R u68 Z1857 68),Z3341,(R (R Z4855 u78 78) u120 120)⟩,⟨⟨Z882,Z7076,Z882,Z882⟩,Z2060,Z3680,Z5226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5369 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),Z7173,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2228,Z3806⟩,⟨⟨Z248,Z6122,Z248,Z248⟩,⟨(R Z1203 u32 32),(R (R Z7602 u47 47) u95 95),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2611,(R Z4175 u120 120)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z6510 u92 92),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,(R u65 Z1694 65),(R Z2881 u64 64),(R (R Z4764 u78 78) u120 120)⟩,⟨⟨(R u30 Z669 30),Z6910,(R u30 Z669 30),(R u30 Z669 30)⟩,Z1924,Z3424,(R (R (R Z4888 u78 78) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5523,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1053 117),(R Z7259 u95 95),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2295,Z3877⟩,⟨⟨Z321,(R Z6218 u46 46),Z321,Z321⟩,⟨(R u121 Z1279 121),(R (R Z7812 u46 46) u47 47),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u124 Z2706 124),Z4278⟩,⟨⟨(R u4 Z548 4),Z6654,(R u4 Z548 4),(R u4 Z548 4)⟩,Z1782,(R (R u121 Z2945 121) u123 123),(R Z4790 u78 78)⟩,⟨⟨Z736,(R Z6943 u47 47),Z736,Z736⟩,Z1976,Z3493,Z5059⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z5583 u120 120) u127 127),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1105,(R Z7334 u95 95),Z1105,Z1105⟩,(R (R (R (R Z2397 u78 78) u106 106) u112 112) u126 126),(R Z3994 u78 78)⟩,⟨⟨(R u4 Z351 4),Z6294,(R u4 Z351 4),(R u4 Z351 4)⟩,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R u117 Z2748 117),(R Z4554 u106 106)⟩,⟨⟨(R Z595 u92 92),(R Z6728 u47 47),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u4 Z1825 4),(R u124 (R (R Z3102 u92 92) u123 123) 124),(R (R Z4825 u78 78) u127 127)⟩,⟨⟨Z773,(R Z7032 u46 46),Z773,Z773⟩,Z2026,Z3610,(R Z5114 u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6006,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1146,(R Z7475 u46 46),Z1146,Z1146⟩,(R u57 (R u53 Z2512 53) 57),Z4058⟩,⟨⟨(R u65 Z415 65),Z6382,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u62 (R u30 Z1507 30) 62),(R u117 Z2786 117),(R Z4742 u78 78)⟩,⟨⟨Z644,(R (R Z6835 u46 46) u92 92),Z644,Z644⟩,(R u68 Z1863 68),Z3357,(R (R (R Z4861 u78 78) u106 106) u112 112)⟩,⟨⟨Z908,(R Z7086 u95 95),Z908,Z908⟩,(R (R Z2081 u112 112) u120 120),Z3686,Z5230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5381 u106 106) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R Z7184 u46 46),(R u4 Z984 4),(R u4 Z984 4)⟩,(R Z2240 u123 123),Z3829⟩,⟨⟨Z264,Z6150,Z264,Z264⟩,⟨(R u96 Z1216 96),(R (R Z7682 u46 46) u47 47),(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2649,Z4197⟩,⟨⟨Z493,(R Z6570 u95 95),Z493,Z493⟩,Z1726,(R u57 Z2921 57),(R Z4772 u78 78)⟩,⟨⟨Z708,Z6915,Z708,Z708⟩,(R Z1948 u46 46),Z3441,(R (R Z4897 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5537,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),(R Z7269 u47 47),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2322,Z3882⟩,⟨⟨Z328,Z6226,Z328,Z328⟩,(R u30 Z1300 30),(R u53 Z2728 53),(R Z4298 u120 120)⟩,⟨⟨(R u4 Z557 4),(R Z6662 u47 47),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1799,(R u62 (R u57 Z2953 57) 62),(R Z4794 u78 78)⟩,⟨⟨Z744,(R Z6979 u47 47),Z744,Z744⟩,(R Z2001 u47 47),Z3503,Z5074⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5846 u112 112) u127 127),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1118,(R Z7364 u95 95),Z1118,Z1118⟩,Z2438,(R (R Z4009 u78 78) u106 106)⟩,⟨⟨(R u68 Z365 68),Z6318,(R u68 Z365 68),(R u68 Z365 68)⟩,(R (R Z1418 u27 27) u60 60),(R u117 Z2752 117),(R Z4679 u120 120)⟩,⟨⟨Z609,Z6740,Z609,Z609⟩,(R u4 Z1834 4),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z4842 u78 78) u112 112)⟩,⟨⟨(R u96 Z792 96),Z7053,(R u96 Z792 96),(R u96 Z792 96)⟩,Z2032,Z3637,(R Z5158 u112 112)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6022,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1161,Z7510,Z1161,Z1161⟩,(R u121 (R u117 Z2550 117) 121),Z4122⟩,⟨⟨(R u65 Z424 65),Z6418,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u62 (R u30 Z1518 30) 62),(R u53 Z2809 53),(R (R Z4747 u78 78) u120 120)⟩,⟨⟨(R Z648 u78 78),(R Z6870 u46 46),(R Z648 u78 78),(R Z648 u78 78)⟩,(R u53 Z1874 53),Z3376,(R (R (R Z4867 u78 78) u106 106) u127 127)⟩,⟨⟨Z915,(R Z7114 u46 46),Z915,Z915⟩,(R u57 Z2095 57),Z3735,Z5328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5333 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z954 91),(R (R Z7141 u46 46) u95 95),(R u91 Z954 91),(R u91 Z954 91)⟩,(R u121 Z2128 121),Z3762⟩,⟨⟨(R u65 Z212 65),Z6078,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1177 u95 95),(R Z7553 u46 46),(R Z1177 u95 95),(R Z1177 u95 95)⟩,Z2582,Z4154⟩,⟨⟨Z440,Z6442,Z440,Z440⟩,Z1569,(R u53 Z2821 53),(R Z4757 u78 78)⟩,⟨⟨(R u30 Z655 30),(R Z6892 u95 95),(R u30 Z655 30),(R u30 Z655 30)⟩,(R u117 Z1903 117),Z3386,(R (R Z4872 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5399 u112 112) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),(R Z7199 u47 47),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2255,Z3861⟩,⟨⟨(R Z280 u78 78),Z6170,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z7727 u46 46) u47 47) u92 92),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2666,Z4218⟩,⟨⟨(R u91 Z525 91),Z6606,(R u91 Z525 91),(R u91 Z525 91)⟩,Z1744,(R u121 Z2934 121),(R Z4779 u78 78)⟩,⟨⟨Z717,Z6926,Z717,Z717⟩,Z1968,Z3469,Z4923⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5561,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,(R Z7290 u47 47),Z1076,Z1076⟩,Z2336,(R Z3971 u127 127)⟩,⟨⟨(R u4 Z335 4),Z6262,(R u4 Z335 4),(R u4 Z335 4)⟩,(R (R Z1337 u92 92) u94 94),(R u117 Z2740 117),(R Z4406 u120 120)⟩,⟨⟨(R u4 Z566 4),(R (R Z6690 u46 46) u47 47),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1813,(R u121 Z2981 121),(R (R Z4816 u78 78) u106 106)⟩,⟨⟨(R Z755 u95 95),(R Z7007 u95 95),(R Z755 u95 95),(R Z755 u95 95)⟩,Z2012,Z3550,Z5082⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5974,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1126 u94 94),(R Z7388 u46 46),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R Z2450 u112 112) u127 127),(R Z4026 u78 78)⟩,⟨⟨(R u68 Z373 68),(R Z6336 u46 46),(R u68 Z373 68),(R u68 Z373 68)⟩,(R Z1473 u61 61),(R u53 Z2757 53),(R (R Z4719 u120 120) u127 127)⟩,⟨⟨Z623,Z6764,Z623,Z623⟩,(R u68 Z1851 68),Z3319,(R Z4851 u78 78)⟩,⟨⟨(R u65 Z845 65),Z7068,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2047,Z3672,Z5199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5352,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z966,(R Z7160 u47 47),Z966,Z966⟩,Z2220,Z3780⟩,⟨⟨(R u65 Z219 65),Z6106,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1181 u95 95),(R Z7575 u47 47),(R Z1181 u95 95),(R Z1181 u95 95)⟩,Z2607,Z4167⟩,⟨⟨Z464,Z6474,Z464,Z464⟩,(R u96 (R (R (R Z1653 u92 92) u94 94) u95 95) 96),(R (R Z2857 u120 120) u127 127),(R (R Z4761 u78 78) u112 112)⟩,⟨⟨Z663,Z6902,Z663,Z663⟩,(R u117 Z1913 117),Z3417,(R (R Z4883 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5414 u120 120) u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),(R Z7235 u47 47),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u124 Z2276 124),Z3874⟩,⟨⟨Z303,Z6206,Z303,Z303⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z7787 u46 46) u95 95),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,Z2679,Z4266⟩,⟨⟨(R u91 Z535 91),Z6622,(R u91 Z535 91),(R u91 Z535 91)⟩,(R Z1762 u106 106),(R u121 Z2942 121),(R Z4787 u78 78)⟩,⟨⟨Z732,(R Z6937 u95 95),Z732,Z732⟩,Z1973,Z3473,Z4974⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5576 u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u30 Z1090 30),(R Z7304 u47 47),(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2346,(R Z3986 u78 78)⟩,⟨⟨(R u4 Z345 4),(R Z6280 u46 46),(R u4 Z345 4),(R u4 Z345 4)⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R u117 Z2744 117),Z4478⟩,⟨⟨(R u68 Z583 68),Z6716,(R u68 Z583 68),(R u68 Z583 68)⟩,Z1817,(R u128 (R u124 Z3090 124) 128),(R Z4820 u78 78)⟩,⟨⟨Z762,(R Z7027 u46 46),Z762,Z762⟩,Z2022,Z3585,Z5106⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5994 u95 95),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1134,(R (R Z7440 u46 46) u92 92),Z1134,Z1134⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z4047 u78 78) u127 127)⟩,⟨⟨(R u1 Z389 1),(R Z6358 u92 92),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1498 u94 94),(R u62 (R u53 Z2761 53) 62),(R Z4737 u78 78)⟩,⟨⟨Z639,(R Z6789 u46 46),Z639,Z639⟩,(R u68 Z1859 68),Z3352,(R (R Z4858 u78 78) u127 127)⟩,⟨⟨Z885,(R Z7078 u46 46),Z885,Z885⟩,(R (R Z2077 u112 112) u120 120),Z3682,Z5227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5372 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),Z7176,(R u4 Z978 4),(R u4 Z978 4)⟩,(R Z2236 u123 123),Z3823⟩,⟨⟨Z249,(R Z6126 u92 92),Z249,Z249⟩,⟨Z1205,(R Z7641 u92 92),Z1205,Z1205⟩,Z2623,(R Z4186 u127 127)⟩,⟨⟨(R Z490 u106 106),(R Z6514 u92 92),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u65 Z1698 65),(R Z2883 u64 64),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨Z705,Z6911,Z705,Z705⟩,Z1937,Z3425,(R Z4889 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5524,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z7261 u46 46) u95 95),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3878⟩,⟨⟨Z322,(R Z6220 u46 46),Z322,Z322⟩,⟨(R u121 Z1280 121),(R Z7833 u46 46),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2715 u120 120),Z4282⟩,⟨⟨(R u4 Z551 4),(R Z6657 u46 46),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1787,Z2946,(R Z4791 u78 78)⟩,⟨⟨Z738,(R Z6956 u47 47),Z738,Z738⟩,Z1977,Z3495,(R Z5063 u106 106)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5718 u112 112),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1108,(R Z7339 u46 46),Z1108,Z1108⟩,(R (R (R Z2398 u78 78) u112 112) u126 126),(R Z4003 u78 78)⟩,⟨⟨(R u4 Z352 4),Z6302,(R u4 Z352 4),(R u4 Z352 4)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R u117 Z2749 117),(R Z4566 u106 106)⟩,⟨⟨Z599,Z6732,Z599,Z599⟩,(R u4 Z1828 4),(R u121 (R u117 Z3148 117) 121),(R Z4838 u78 78)⟩,⟨⟨(R Z779 u32 32),Z7048,(R Z779 u32 32),(R Z779 u32 32)⟩,Z2027,Z3613,Z5129⟩⟩,⟨⟨⟨Z175,Z6010,Z175,Z175⟩,⟨Z1155,(R Z7479 u46 46),Z1155,Z1155⟩,(R u57 (R u53 Z2518 53) 57),Z4074⟩,⟨⟨(R u65 Z418 65),(R Z6386 u46 46),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u62 (R u30 Z1509 30) 62),(R u117 Z2789 117),(R (R Z4744 u78 78) u112 112)⟩,⟨⟨Z645,(R (R Z6852 u46 46) u95 95),Z645,Z645⟩,(R u68 Z1864 68),Z3359,(R (R Z4862 u78 78) u106 106)⟩,⟨⟨Z911,(R Z7091 u46 46),Z911,Z911⟩,(R (R Z2082 u112 112) u120 120),Z3725,(R Z5231 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5389 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),(R Z7185 u47 47),(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z2241 u123 123),Z3830⟩,⟨⟨Z270,(R Z6154 u46 46),Z270,Z270⟩,⟨(R u96 Z1219 96),(R (R (R Z7702 u47 47) u92 92) u95 95),(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2658,Z4199⟩,⟨⟨(R Z514 u27 27),(R Z6578 u95 95),(R Z514 u27 27),(R Z514 u27 27)⟩,Z1729,(R (R u57 Z2929 57) u61 61),(R (R Z4774 u78 78) u106 106)⟩,⟨⟨Z710,Z6917,Z710,Z710⟩,Z1962,Z3443,(R (R (R Z4900 u78 78) u120 120) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z5544 u106 106) u112 112),Z88,Z88⟩,⟨(R u117 Z1064 117),(R Z7275 u47 47),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2323,Z3883⟩,⟨⟨Z329,Z6234,Z329,Z329⟩,Z1302,(R (R u53 Z2736 53) u61 61),(R Z4310 u127 127)⟩,⟨⟨(R u4 Z560 4),Z6666,(R u4 Z560 4),(R u4 Z560 4)⟩,Z1802,(R u57 Z2954 57),(R (R Z4795 u78 78) u120 120)⟩,⟨⟨Z746,(R (R Z6989 u47 47) u92 92),Z746,Z746⟩,(R Z2003 u47 47),Z3540,Z5077⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5954,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1121,(R (R Z7366 u46 46) u95 95),Z1121,Z1121⟩,Z2440,(R (R Z4010 u78 78) u106 106)⟩,⟨⟨(R u68 Z366 68),Z6322,(R u68 Z366 68),(R u68 Z366 68)⟩,(R (R (R Z1419 u27 27) u32 32) u60 60),Z2753,(R Z4695 u120 120)⟩,⟨⟨Z615,(R Z6744 u46 46),Z615,Z615⟩,(R u4 Z1836 4),(R (R Z3233 u61 61) u64 64),(R (R Z4845 u78 78) u120 120)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z7059 u95 95),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,Z2033,Z3641,(R Z5165 u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6042,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1162,(R (R Z7513 u92 92) u95 95),Z1162,Z1162⟩,(R u121 (R u117 Z2551 117) 121),Z4126⟩,⟨⟨(R u65 Z427 65),Z6422,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u62 (R u30 Z1519 30) 62),(R u53 Z2810 53),(R (R Z4750 u78 78) u127 127)⟩,⟨⟨(R Z649 u78 78),(R Z6874 u46 46),(R Z649 u78 78),(R Z649 u78 78)⟩,(R u53 Z1879 53),Z3380,(R Z4868 u78 78)⟩,⟨⟨(R Z938 u27 27),(R (R Z7119 u92 92) u95 95),(R Z938 u27 27),(R Z938 u27 27)⟩,(R u121 Z2121 121),Z3756,Z5329⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5335,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z956,(R (R Z7142 u47 47) u95 95),Z956,Z956⟩,Z2151,Z3763⟩,⟨⟨(R u65 Z213 65),Z6082,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1178,(R Z7554 u47 47),Z1178,Z1178⟩,Z2598,(R Z4162 u112 112)⟩,⟨⟨Z459,(R Z6450 u92 92),Z459,Z459⟩,Z1573,(R u117 Z2844 117),(R (R Z4758 u78 78) u106 106)⟩,⟨⟨Z657,(R Z6897 u46 46),Z657,Z657⟩,(R u117 Z1905 117),Z3412,(R (R Z4875 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5402 u112 112) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),(R Z7212 u47 47),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z2266 u60 60),Z3866⟩,⟨⟨Z281,Z6178,Z281,Z281⟩,⟨(R u121 Z1268 121),(R (R Z7728 u46 46) u92 92),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2667,Z4234⟩,⟨⟨Z526,Z6610,Z526,Z526⟩,Z1750,(R u121 Z2939 121),(R (R Z4780 u78 78) u120 120)⟩,⟨⟨Z719,(R Z6928 u46 46),Z719,Z719⟩,Z1970,Z3470,Z4938⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5567 u112 112),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1079,(R Z7298 u95 95),Z1079,Z1079⟩,Z2342,(R Z3978 u78 78)⟩,⟨⟨(R u4 Z339 4),Z6270,(R u4 Z339 4),(R u4 Z339 4)⟩,(R Z1338 u92 92),(R u117 Z2741 117),(R Z4407 u120 120)⟩,⟨⟨(R u68 Z574 68),(R (R Z6692 u46 46) u47 47),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1814,(R u57 Z3010 57),(R Z4817 u78 78)⟩,⟨⟨(R Z756 u95 95),(R Z7013 u47 47),(R Z756 u95 95),(R Z756 u95 95)⟩,Z2016,Z3581,(R Z5084 u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5978,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1127 u94 94),(R (R Z7392 u46 46) u47 47),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R Z2452 u112 112) u127 127),(R (R Z4034 u78 78) u120 120)⟩,⟨⟨(R u68 Z378 68),(R Z6338 u47 47),(R u68 Z378 68),(R u68 Z378 68)⟩,(R (R Z1495 u94 94) u95 95),(R u62 (R u53 Z2758 53) 62),(R Z4733 u78 78)⟩,⟨⟨Z625,(R Z6775 u46 46),Z625,Z625⟩,(R u68 Z1853 68),Z3331,(R (R Z4852 u78 78) u112 112)⟩,⟨⟨(R u65 Z849 65),(R Z7071 u92 92),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2050,Z3675,Z5224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5353 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R (R Z7167 u46 46) u47 47),Z970,Z970⟩,Z2222,Z3782⟩,⟨⟨Z225,Z6110,Z225,Z225⟩,⟨Z1182,Z7576,Z1182,Z1182⟩,Z2608,Z4171⟩,⟨⟨Z466,(R Z6478 u46 46),Z466,Z466⟩,(R u1 Z1663 1),Z2878,(R Z4762 u78 78)⟩,⟨⟨(R u30 Z664 30),Z6905,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u117 Z1914 117),Z3418,(R (R Z4884 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5521,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z7244 u46 46) u92 92),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u124 Z2278 124),Z3875⟩,⟨⟨Z311,Z6210,Z311,Z311⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u124 Z2694 124),(R Z4274 u106 106)⟩,⟨⟨(R u91 Z538 91),(R Z6638 u46 46),(R u91 Z538 91),(R u91 Z538 91)⟩,Z1765,(R u121 Z2943 121),(R Z4788 u78 78)⟩,⟨⟨Z733,Z6940,Z733,Z733⟩,Z1974,Z3489,(R Z5029 u112 112)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5577 u120 120),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u30 Z1093 30),(R Z7317 u47 47),(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2347,(R Z3987 u78 78)⟩,⟨⟨(R u4 Z346 4),(R Z6282 u47 47),(R u4 Z346 4),(R u4 Z346 4)⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R u117 Z2745 117),(R Z4499 u120 120)⟩,⟨⟨(R u68 Z587 68),Z6725,(R u68 Z587 68),(R u68 Z587 68)⟩,Z1818,(R u124 Z3092 124),(R Z4821 u78 78)⟩,⟨⟨Z767,(R Z7028 u47 47),Z767,Z767⟩,Z2023,Z3586,(R Z5108 u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5998,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1135,(R (R Z7457 u46 46) u95 95),Z1135,Z1135⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z4050⟩,⟨⟨(R u1 Z392 1),Z6370,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1499 u95 95),(R u62 (R u53 Z2762 53) 62),(R Z4740 u78 78)⟩,⟨⟨Z640,(R Z6790 u47 47),Z640,Z640⟩,(R u68 Z1860 68),Z3353,(R (R Z4859 u78 78) u106 106)⟩,⟨⟨Z895,(R Z7079 u47 47),Z895,Z895⟩,(R Z2079 u120 120),Z3683,(R Z5228 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5375 u106 106) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R Z7179 u95 95),(R u4 Z980 4),(R u4 Z980 4)⟩,(R Z2238 u123 123),Z3826⟩,⟨⟨Z250,Z6138,Z250,Z250⟩,⟨(R u96 Z1210 96),(R (R Z7657 u47 47) u95 95),(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2639,(R Z4187 u127 127)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z6518 u46 46) u92 92),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,Z1706,(R u57 Z2914 57),(R Z4768 u78 78)⟩,⟨⟨Z706,(R Z6913 u46 46),Z706,Z706⟩,(R Z1945 u46 46),Z3427,(R (R Z4890 u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5528 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1058 117),(R (R Z7262 u47 47) u95 95),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3880⟩,⟨⟨Z323,(R Z6222 u47 47),Z323,Z323⟩,⟨Z1288,(R (R Z7837 u46 46) u47 47),Z1288,Z1288⟩,(R u53 Z2721 53),(R Z4287 u112 112)⟩,⟨⟨(R u4 Z554 4),(R Z6658 u46 46),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1788,(R u62 (R u57 Z2951 57) 62),(R (R Z4792 u78 78) u112 112)⟩,⟨⟨Z740,(R Z6968 u47 47),Z740,Z740⟩,Z1984,Z3498,Z5064⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5734 u112 112) u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1114,(R (R Z7349 u46 46) u92 92),Z1114,Z1114⟩,(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z4005 u78 78)⟩,⟨⟨(R u4 Z353 4),(R Z6306 u92 92),(R u4 Z353 4),(R u4 Z353 4)⟩,(R (R Z1415 u27 27) u32 32),(R u117 Z2750 117),(R Z4607 u120 120)⟩,⟨⟨Z602,Z6733,Z602,Z602⟩,(R u4 Z1831 4),(R u121 (R u117 Z3149 117) 121),(R (R Z4839 u78 78) u106 106)⟩,⟨⟨(R Z784 u32 32),(R Z7049 u46 46),(R Z784 u32 32),(R Z784 u32 32)⟩,Z2029,Z3633,(R Z5134 u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6014 u46 46),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1156,(R (R Z7483 u46 46) u47 47),Z1156,Z1156⟩,(R u121 (R u117 Z2538 117) 121),(R Z4082 u106 106)⟩,⟨⟨(R u65 Z421 65),(R Z6390 u47 47),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u62 (R u30 Z1510 30) 62),(R u53 Z2807 53),(R Z4745 u78 78)⟩,⟨⟨(R Z646 u78 78),(R (R Z6853 u47 47) u95 95),(R Z646 u78 78),(R Z646 u78 78)⟩,Z1865,Z3373,(R (R Z4863 u78 78) u106 106)⟩,⟨⟨Z913,(R Z7098 u95 95),Z913,Z913⟩,Z2083,Z3729,(R Z5234 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5393 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z7186,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2242,Z3831⟩,⟨⟨(R Z275 u78 78),(R Z6156 u46 46),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1222 96),(R (R Z7719 u46 46) u92 92),(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R Z2660 u123 123),Z4206⟩,⟨⟨Z515,(R Z6582 u95 95),Z515,Z515⟩,Z1734,(R u121 Z2931 121),(R Z4775 u78 78)⟩,⟨⟨Z711,Z6919,Z711,Z711⟩,Z1963,Z3445,Z4905⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5546 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1065 117),(R Z7279 u46 46),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2325,Z3884⟩,⟨⟨Z330,Z6238,Z330,Z330⟩,(R u30 Z1305 30),(R u117 Z2737 117),Z4374⟩,⟨⟨(R u4 Z561 4),(R Z6674 u46 46),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1803,(R u57 Z2955 57),(R (R Z4798 u78 78) u127 127)⟩,⟨⟨Z749,(R Z7003 u95 95),Z749,Z749⟩,Z2008,Z3546,Z5079⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5958,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1123 u94 94),(R (R Z7367 u47 47) u95 95),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2442,(R (R Z4011 u78 78) u106 106)⟩,⟨⟨(R u68 Z367 68),Z6326,(R u68 Z367 68),(R u68 Z367 68)⟩,(R (R Z1420 u32 32) u60 60),(R u53 Z2754 53),(R Z4705 u127 127)⟩,⟨⟨Z619,(R Z6745 u47 47),Z619,Z619⟩,(R u4 Z1837 4),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z4848 u78 78) u127 127)⟩,⟨⟨(R u1 Z814 1),Z7062,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2036,Z3644,(R (R Z5177 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6054,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1167,(R (R Z7518 u46 46) u92 92),Z1167,Z1167⟩,Z2560,Z4128⟩,⟨⟨(R u65 Z428 65),Z6426,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u62 (R u30 Z1520 30) 62),(R u53 Z2817 53),(R Z4751 u78 78)⟩,⟨⟨(R Z650 u78 78),(R (R Z6878 u46 46) u47 47),(R Z650 u78 78),(R Z650 u78 78)⟩,(R u53 Z1885 53),Z3382,(R (R Z4869 u78 78) u112 112)⟩,⟨⟨Z940,(R Z7123 u92 92),Z940,Z940⟩,(R u121 Z2123 121),Z3758,(R Z5330 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5336 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z958 91),(R Z7148 u46 46),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2189,Z3776⟩,⟨⟨(R u65 Z214 65),(R Z6086 u46 46),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1179 u95 95),(R Z7562 u46 46),(R Z1179 u95 95),(R Z1179 u95 95)⟩,Z2599,(R Z4163 u112 112)⟩,⟨⟨Z461,Z6462,Z461,Z461⟩,(R (R Z1578 u27 27) u32 32),(R u117 Z2845 117),(R Z4759 u78 78)⟩,⟨⟨(R u30 Z658 30),(R Z6898 u47 47),(R u30 Z658 30),(R u30 Z658 30)⟩,(R u117 Z1909 117),Z3413,(R (R Z4876 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5407 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),(R Z7224 u47 47),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z2267 u60 60),Z3868⟩,⟨⟨Z301,Z6182,Z301,Z301⟩,⟨(R u121 Z1270 121),(R (R Z7783 u46 46) u95 95),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2669,(R Z4239 u120 120)⟩,⟨⟨(R u91 Z529 91),(R Z6614 u46 46),(R u91 Z529 91),(R u91 Z529 91)⟩,(R Z1760 u106 106),(R u121 Z2940 121),(R (R Z4783 u78 78) u127 127)⟩,⟨⟨Z722,(R Z6929 u47 47),Z722,Z722⟩,Z1971,Z3471,Z4967⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5571 u112 112) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u30 Z1087 30),Z7301,(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2344,(R Z3982 u78 78)⟩,⟨⟨(R u4 Z340 4),Z6274,(R u4 Z340 4),(R u4 Z340 4)⟩,(R Z1339 u94 94),(R u117 Z2742 117),(R Z4418 u127 127)⟩,⟨⟨(R u68 Z577 68),(R Z6694 u46 46),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1815,(R u57 Z3011 57),(R Z4818 u78 78)⟩,⟨⟨(R Z757 u95 95),(R Z7018 u46 46),(R Z757 u95 95),(R Z757 u95 95)⟩,Z2018,Z3582,(R Z5087 u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5982,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1128 u94 94),(R Z7393 u46 46),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2472,(R (R Z4035 u78 78) u120 120)⟩,⟨⟨(R u68 Z379 68),Z6342,(R u68 Z379 68),(R u68 Z379 68)⟩,(R (R Z1496 u94 94) u95 95),(R u53 Z2759 53),(R Z4734 u78 78)⟩,⟨⟨Z637,(R Z6776 u47 47),Z637,Z637⟩,(R u68 Z1854 68),Z3337,(R Z4854 u78 78)⟩,⟨⟨Z864,(R Z7073 u95 95),Z864,Z864⟩,Z2057,Z3677,(R Z5225 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5365,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z7168 u46 46),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2224,Z3787⟩,⟨⟨Z228,Z6114,Z228,Z228⟩,⟨Z1186,(R Z7586 u92 92),Z1186,Z1186⟩,Z2610,(R Z4174 u120 120)⟩,⟨⟨(R Z487 u78 78),(R Z6502 u92 92),(R Z487 u78 78),(R Z487 u78 78)⟩,(R u65 Z1689 65),(R Z2880 u64 64),(R Z4763 u78 78)⟩,⟨⟨(R u30 Z666 30),(R Z6908 u95 95),(R u30 Z666 30),(R u30 Z666 30)⟩,(R u117 Z1917 117),Z3422,(R (R (R Z4885 u78 78) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5522 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z7245 u47 47) u92 92),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R Z2290 u106 106) u112 112),Z3876⟩,⟨⟨Z317,Z6214,Z317,Z317⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z7804 u46 46),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u124 Z2700 124),(R Z4275 u106 106)⟩,⟨⟨Z541,(R Z6642 u47 47),Z541,Z541⟩,Z1770,(R u121 Z2944 121),(R (R Z4789 u78 78) u106 106)⟩,⟨⟨Z735,(R Z6942 u46 46),Z735,Z735⟩,Z1975,Z3491,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5580 u127 127),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1103,(R Z7323 u95 95),Z1103,Z1103⟩,(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z3988 u78 78)⟩,⟨⟨(R u4 Z347 4),Z6286,(R u4 Z347 4),(R u4 Z347 4)⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),(R u117 Z2747 117),(R Z4539 u120 120)⟩,⟨⟨(R u68 Z590 68),(R Z6727 u46 46),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u4 Z1822 4),(R u128 (R u124 Z3095 124) 128),(R (R Z4822 u78 78) u120 120)⟩,⟨⟨Z771,(R (R Z7031 u46 46) u47 47),Z771,Z771⟩,Z2024,Z3591,Z5109⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6002,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1137,(R (R Z7458 u47 47) u95 95),Z1137,Z1137⟩,(R (R Z2480 u46 46) u64 64),Z4054⟩,⟨⟨(R u1 Z398 1),Z6378,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u30 Z1505 30),(R u117 Z2785 117),(R (R Z4741 u78 78) u106 106)⟩,⟨⟨Z641,(R Z6832 u92 92),Z641,Z641⟩,(R u68 Z1862 68),Z3355,(R (R Z4860 u78 78) u106 106)⟩,⟨⟨Z897,Z7083,Z897,Z897⟩,(R (R Z2080 u112 112) u120 120),Z3684,Z5229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5376 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z7182,(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z2239 u123 123),Z3827⟩,⟨⟨Z254,Z6146,Z254,Z254⟩,⟨(R u96 Z1213 96),(R Z7674 u46 46),(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2646,Z4190⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z6520 u46 46) u92 92),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,Z1712,(R u57 Z2917 57),(R Z4770 u78 78)⟩,⟨⟨Z707,(R Z6914 u47 47),Z707,Z707⟩,Z1947,Z3428,(R (R Z4893 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5531 u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1059 117),(R Z7263 u95 95),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3881⟩,⟨⟨Z327,(R Z6224 u47 47),Z327,Z327⟩,⟨(R u30 Z1299 30),(R (R Z7843 u46 46) u47 47),(R u30 Z1299 30),(R u30 Z1299 30)⟩,(R u53 Z2724 53),Z4290⟩,⟨⟨(R u4 Z555 4),(R Z6660 u46 46),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1797,(R u62 (R u57 Z2952 57) 62),(R Z4793 u78 78)⟩,⟨⟨Z742,(R Z6973 u95 95),Z742,Z742⟩,(R Z1998 u47 47),Z3500,(R Z5066 u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5823,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1115,(R (R Z7350 u47 47) u92 92),Z1115,Z1115⟩,(R (R (R (R Z2400 u78 78) u106 106) u112 112) u126 126),(R Z4007 u78 78)⟩,⟨⟨(R u68 Z361 68),(R Z6314 u95 95),(R u68 Z361 68),(R u68 Z361 68)⟩,(R (R (R Z1417 u27 27) u32 32) u60 60),(R u117 Z2751 117),Z4674⟩,⟨⟨Z603,Z6734,Z603,Z603⟩,(R u4 Z1833 4),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z4840 u78 78)⟩,⟨⟨(R u96 Z790 96),(R Z7050 u47 47),(R u96 Z790 96),(R u96 Z790 96)⟩,Z2030,Z3635,(R (R Z5150 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z6018 u47 47),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1158,(R Z7501 u92 92),Z1158,Z1158⟩,(R u121 (R u117 Z2544 117) 121),(R Z4119 u127 127)⟩,⟨⟨(R u65 Z422 65),Z6394,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u30 Z1517 30),(R u53 Z2808 53),(R Z4746 u78 78)⟩,⟨⟨(R Z647 u78 78),(R Z6859 u46 46),(R Z647 u78 78),(R Z647 u78 78)⟩,Z1871,Z3375,(R (R (R Z4864 u78 78) u106 106) u120 120)⟩,⟨⟨Z914,(R Z7107 u92 92),Z914,Z914⟩,(R u57 Z2089 57),Z3733,(R Z5271 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5397 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),(R Z7193 u95 95),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2243,Z3837⟩,⟨⟨(R Z276 u78 78),(R Z6158 u47 47),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1231 u120 120),(R (R Z7720 u47 47) u92 92),(R Z1231 u120 120),(R Z1231 u120 120)⟩,(R Z2661 u123 123),Z4210⟩,⟨⟨(R Z518 u27 27),(R (R Z6588 u46 46) u95 95),(R Z518 u27 27),(R Z518 u27 27)⟩,Z1735,(R u121 Z2932 121),(R Z4776 u78 78)⟩,⟨⟨Z713,Z6920,Z713,Z713⟩,Z1965,Z3446,Z4907⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5554,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1067 117),(R Z7280 u47 47),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2332,Z3885⟩,⟨⟨Z333,Z6246,Z333,Z333⟩,(R (R Z1335 u92 92) u94 94),(R u117 Z2738 117),(R Z4382 u106 106)⟩,⟨⟨(R u4 Z563 4),(R Z6676 u46 46),(R u4 Z563 4),(R u4 Z563 4)⟩,Z1805,(R u124 (R u121 Z2974 121) 124),(R Z4814 u78 78)⟩,⟨⟨(R Z752 u95 95),(R (R Z7005 u46 46) u95 95),(R Z752 u95 95),(R Z752 u95 95)⟩,Z2010,Z3547,Z5080⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5966,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1124 u94 94),(R Z7368 u95 95),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2445,(R Z4013 u78 78)⟩,⟨⟨(R u68 Z371 68),Z6330,(R u68 Z371 68),(R u68 Z371 68)⟩,(R u30 Z1450 30),(R u62 (R u53 Z2755 53) 62),(R Z4706 u127 127)⟩,⟨⟨Z621,(R Z6760 u46 46),Z621,Z621⟩,(R u4 Z1838 4),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z4849 u78 78) u106 106)⟩,⟨⟨(R u65 Z840 65),(R Z7064 u46 46),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2038,Z3647,Z5194⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6070,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1174,(R Z7520 u92 92),Z1174,Z1174⟩,Z2576,Z4134⟩,⟨⟨(R u65 Z430 65),(R Z6434 u46 46),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1567,(R u53 Z2818 53),(R Z4752 u78 78)⟩,⟨⟨Z653,(R Z6879 u46 46),Z653,Z653⟩,(R u53 Z1888 53),Z3384,(R Z4870 u78 78)⟩,⟨⟨(R u91 Z948 91),(R (R Z7124 u46 46) u92 92),(R u91 Z948 91),(R u91 Z948 91)⟩,(R u121 Z2125 121),Z3759,Z5331⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16759 ok16759)
